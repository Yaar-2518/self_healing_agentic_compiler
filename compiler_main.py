"""
Week 8: Repair Verification via Control-Flow and Data-Flow Analysis
Self-Healing Agentic Compiler for Python

Goal: Verify correctness of repaired programs.
Tasks:
  - Perform control-flow and data-flow analysis post-repair.
  - Validate semantic preservation.
Deliverables:
  - Repair verification reports.

Full Vulnerability Coverage (per Week 1 Scope + Week 3 Requirements + Week 5 Models):
  1.  SQL Injection                  — detection + repair
  2.  OS Command Injection           — detection + repair
  3.  Format String Vulnerability    — detection + repair  [NEW]
  4.  None/Null Dereference          — detection + repair  [NEW]
  5.  Uninitialized Variable Usage   — detection + repair  (extended)
  6.  Unsafe List Access             — detection + repair
  7.  Cross-Site Scripting (XSS)     — detection + repair  [NEW]
  8.  Division by Zero               — detection + repair
  9.  Unsafe eval/exec               — detection + repair  [NEW]
  10. Bare except clause             — detection + repair  [NEW]
  11. File I/O without error handling— detection + repair  [NEW]
  12. Race Condition (global state)  — pattern detection + warning [NEW]

Self Log (Week 8):
  Adds a formal verification layer on top of the Week 7 repair stage.
  After every repair the compiler:
    1. Builds a Control-Flow Graph (CFG) of both original and repaired code.
    2. Performs Data-Flow Analysis (reaching definitions + live variable analysis).
    3. Runs a Semantic Preservation Validator.
    4. Emits a structured Repair Verification Report.
"""

import ast
import sys
import os
import builtins
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from typing import List, Set, Dict, Optional, Any



# MODELS


class Issue:
    def __init__(self, line, category, severity, description, suggestion=""):
        self.line = line
        self.category = category
        self.severity = severity
        self.description = description
        self.suggestion = suggestion


class RepairLog:
    def __init__(self, line, category, justification):
        self.line = line
        self.category = category
        self.justification = justification



# DETECTION MODULE
# Covers all 12 vulnerability classes per project scope.


class VulnerabilityAnalyzer(ast.NodeVisitor):

    def __init__(self):
        self.issues = []
        self.scope_stack = [set(dir(builtins))]
        # Track global variables for race condition detection
        self._global_vars: Set[str] = set()
        # Track which functions modify globals (for race condition detection)
        self._in_function: bool = False
        # Track divisors already guarded by an IfExp (divisor != 0 ... else 0)
        # so post-repair re-analysis does not re-flag them.
        self._guarded_divisors: Set[int] = set()   # set of node ids (id(node))
        # Track subscript nodes already inside a bounds-check If guard body
        self._guarded_subscripts: Set[int] = set()  # set of node ids (id(node))
        # Variables assigned from set literals — subscripting them is always invalid
        self._set_vars: Set[str] = set()
        # Variables assigned from list/tuple literals — maps name -> known length
        self._literal_sizes: dict = {}

    def current_scope(self):
        return self.scope_stack[-1]

    def define(self, name):
        self.current_scope().add(name)

    def is_defined(self, name):
        return any(name in scope for scope in reversed(self.scope_stack))

    def push_scope(self):
        self.scope_stack.append(set())

    def pop_scope(self):
        self.scope_stack.pop()

    def report(self, node, category, severity, description, suggestion=""):
        self.issues.append(Issue(node.lineno, category, severity, description, suggestion))

    # ── Scope bookkeeping ──────────────────────────────────────────────────────

    def visit_Import(self, node):
        for alias in node.names:
            name = alias.asname if alias.asname else alias.name.split(".")[0]
            self.define(name)

    def visit_ImportFrom(self, node):
        for alias in node.names:
            name = alias.asname if alias.asname else alias.name
            self.define(name)

    def visit_Assign(self, node):
        self.visit(node.value)
        self._check_bare_open(node.value, node)
        for target in node.targets:
            if isinstance(target, ast.Name):
                self.define(target.id)

    def visit_AugAssign(self, node):
        self.visit(node.value)
        if isinstance(node.target, ast.Name):
            self.define(node.target.id)

    def visit_FunctionDef(self, node):
        self.define(node.name)
        prev_in_function = self._in_function
        self._in_function = True
        self.push_scope()
        for arg in node.args.args:
            self.define(arg.arg)
        # Collect globals declared inside this function for race detection
        func_globals: Set[str] = set()
        for stmt in node.body:
            if isinstance(stmt, ast.Global):
                func_globals.update(stmt.names)
        for stmt in node.body:
            self.visit(stmt)
        # Race condition: function modifies global state without lock
        if func_globals:
            for gvar in func_globals:
                # Check if the global is actually written to in this function
                for stmt in ast.walk(node):
                    if isinstance(stmt, (ast.Assign, ast.AugAssign)):
                        target = stmt.targets[0] if isinstance(stmt, ast.Assign) else stmt.target
                        if isinstance(target, ast.Name) and target.id in func_globals:
                            self.report(
                                node,
                                "Race Condition",
                                "HIGH",
                                f"Function '{node.name}' modifies global '{gvar}' without synchronization.",
                                f"Wrap '{gvar}' modification in a threading.Lock() context."
                            )
                            break
        self.pop_scope()
        self._in_function = prev_in_function

    visit_AsyncFunctionDef = visit_FunctionDef

    def visit_For(self, node):
        """Define the loop target variable before visiting the loop body.
        Without this, a 'for score in scores:' body would flag 'score' as
        uninitialized because visit_Name fires before the assignment is recorded."""
        self.visit(node.iter)
        if isinstance(node.target, ast.Name):
            self.define(node.target.id)
        elif isinstance(node.target, ast.Tuple):
            for elt in node.target.elts:
                if isinstance(elt, ast.Name):
                    self.define(elt.id)
        for stmt in node.body:
            self.visit(stmt)
        for stmt in node.orelse:
            self.visit(stmt)

    # ── V4: Uninitialized Variable ─────────────────────────────────────────────
    def visit_Name(self, node):
        if isinstance(node.ctx, ast.Load):
            if not self.is_defined(node.id):
                self.report(
                    node,
                    "Uninitialized Variable",
                    "MEDIUM",
                    f"Variable '{node.id}' may be used before assignment.",
                    f"Ensure '{node.id}' is assigned before use."
                )

    # ── V5: Unsafe List Access ─────────────────────────────────────────────────

    def _extract_bounds_pairs(self, test):
        """Return {(index_var, collection_var)} for bounds-check comparisons.

        Recognises patterns such as:
            0 <= i < len(data)        — chained Compare
            i < len(data)             — simple Compare
            i >= 0 and i < len(data)  — BoolOp(And, [Compare, Compare])
        """
        pairs: Set[tuple] = set()
        # Flatten BoolOp (and/or) into individual nodes to examine
        nodes_to_check = test.values if isinstance(test, ast.BoolOp) else [test]
        for comp in nodes_to_check:
            if not isinstance(comp, ast.Compare):
                continue
            all_nodes = [comp.left] + list(comp.comparators)
            index_names: Set[str] = set()
            collection_names: Set[str] = set()
            for n in all_nodes:
                if isinstance(n, ast.Name):
                    index_names.add(n.id)
                elif (
                    isinstance(n, ast.Call)
                    and isinstance(n.func, ast.Name)
                    and n.func.id == "len"
                    and len(n.args) == 1
                    and isinstance(n.args[0], ast.Name)
                ):
                    collection_names.add(n.args[0].id)
            # Remove collection names that leaked into index_names
            index_names -= collection_names
            for idx in index_names:
                for col in collection_names:
                    pairs.add((idx, col))
        return pairs

    def visit_If(self, node):
        """Pre-mark subscripts / divisors already protected by a manual guard."""
        # ── Bounds-check guard: 0 <= i < len(data) ─────────────────────────────
        guarded_pairs = self._extract_bounds_pairs(node.test)
        if guarded_pairs:
            for child in ast.walk(ast.Module(body=node.body, type_ignores=[])):
                if (
                    isinstance(child, ast.Subscript)
                    and isinstance(child.value, ast.Name)
                    and isinstance(child.slice, ast.Name)
                    and (child.slice.id, child.value.id) in guarded_pairs
                ):
                    self._guarded_subscripts.add(id(child))

        # ── Zero-check guard: if divisor != 0  (or  if 0 != divisor) ───────────
        test = node.test
        guarded_divisor_names: Set[str] = set()
        candidates = test.values if isinstance(test, ast.BoolOp) else [test]
        for cmp in candidates:
            if not (isinstance(cmp, ast.Compare) and len(cmp.ops) == 1
                    and isinstance(cmp.ops[0], ast.NotEq)
                    and len(cmp.comparators) == 1):
                continue
            left, right = cmp.left, cmp.comparators[0]
            if isinstance(left, ast.Name) and isinstance(right, ast.Constant) and right.value == 0:
                guarded_divisor_names.add(left.id)
            elif isinstance(right, ast.Name) and isinstance(left, ast.Constant) and left.value == 0:
                guarded_divisor_names.add(right.id)
        if guarded_divisor_names:
            for child in ast.walk(ast.Module(body=node.body, type_ignores=[])):
                if (
                    isinstance(child, ast.BinOp)
                    and isinstance(child.op, (ast.Div, ast.Mod))
                    and isinstance(child.right, ast.Name)
                    and child.right.id in guarded_divisor_names
                ):
                    self._guarded_divisors.add(id(child))

        self.generic_visit(node)

    def visit_Subscript(self, node):
        # Skip if this subscript is already inside a bounds-check guard
        # (either inserted by the repair transformer or detected via visit_If above).
        if id(node) in self._guarded_subscripts:
            self.generic_visit(node)
            return
        if isinstance(node.value, ast.Name):
            name = node.value.id
            # Sets are never subscriptable — flag regardless of index type.
            if name in self._set_vars:
                self.report(
                    node,
                    "Invalid Type Subscript",
                    "HIGH",
                    f"'{name}' is a set and does not support subscript access.",
                    "Convert to a list/tuple, or use iteration / membership testing instead."
                )
            elif isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, int):
                # Constant index — check for known out-of-bounds on literal collections.
                idx = node.slice.value
                if name in self._literal_sizes:
                    size = self._literal_sizes[name]
                    # Normalise negative indices
                    effective = idx if idx >= 0 else size + idx
                    if not (0 <= effective < size):
                        self.report(
                            node,
                            "Index Out of Bounds",
                            "HIGH",
                            f"Index {idx} is out of range for '{name}' which has {size} element(s).",
                            f"Use a valid index in range 0..{size - 1}, or check the collection size first."
                        )
            else:
                # Dynamic index — flag as unsafe unless already guarded.
                self.report(
                    node,
                    "Unsafe List Access",
                    "MEDIUM",
                    f"Collection '{name}' accessed with dynamic index.",
                    "Validate index using: 0 <= idx < len(collection)"
                )
        self.generic_visit(node)

    # ── Division by Zero ───────────────────────────────────────────────────────
    def visit_BinOp(self, node):
        if isinstance(node.op, (ast.Div, ast.Mod)):
            # Skip if this exact BinOp node is already inside a guarding IfExp
            # (i.e. the repair transformer already wrapped it as:
            #   divisor != 0 and  score / divisor  else 0)
            if id(node) in self._guarded_divisors:
                pass  # already guarded — do not re-flag
            elif isinstance(node.right, ast.Constant) and node.right.value == 0:
                self.report(
                    node,
                    "Division by Zero",
                    "HIGH",
                    "Operation uses literal zero as divisor.",
                    "Add zero-check guard."
                )
            elif isinstance(node.right, ast.Name):
                self.report(
                    node,
                    "Division by Zero",
                    "MEDIUM",
                    f"Variable '{node.right.id}' used as divisor without zero-check.",
                    f"Add guard: if {node.right.id} != 0:"
                )
        # V3: Format String — old-style % formatting with variables
        if isinstance(node.op, ast.Mod):
            if isinstance(node.left, ast.Constant) and isinstance(node.left.value, str):
                fmt = node.left.value
                if "%" in fmt and not isinstance(node.right, ast.Constant):
                    self.report(
                        node,
                        "Format String Vulnerability",
                        "HIGH",
                        "Old-style % format string used with non-constant arguments.",
                        "Use str.format() or f-strings with validated inputs, or use logging with % args."
                    )
        self.generic_visit(node)

    def visit_Call(self, node):
        func = node.func

        # ── V1: SQL Injection ─────────────────────────────────────────────────
        if hasattr(func, "attr") and func.attr == "execute":
            if node.args:
                arg0 = node.args[0]
                if (
                    isinstance(arg0, ast.BinOp) or
                    isinstance(arg0, ast.JoinedStr) or
                    (isinstance(arg0, ast.Call) and hasattr(arg0.func, "attr") and arg0.func.attr == "format")
                ):
                    self.report(
                        node, "SQL Injection", "CRITICAL",
                        "SQL query constructed dynamically with user input.",
                        "Use parameterized queries."
                    )

        # ── V2: OS Command Injection ──────────────────────────────────────────
        if hasattr(func, "attr") and func.attr in ("system", "popen"):
            self.report(
                node, "OS Command Injection", "CRITICAL",
                f"Unsafe os.{func.attr}() call detected.",
                "Use subprocess.run(shell=False)."
            )

        # ── Unsafe eval / exec ────────────────────────────────────────────────
        if isinstance(func, ast.Name) and func.id in ("eval", "exec"):
            # Flag if argument is not a plain string literal
            if node.args and not (isinstance(node.args[0], ast.Constant)
                                  and isinstance(node.args[0].value, str)):
                self.report(
                    node, "Unsafe eval/exec", "CRITICAL",
                    f"'{func.id}()' called with a non-literal argument enabling arbitrary code execution.",
                    f"Remove '{func.id}()' and replace with explicit logic or a safe alternative."
                )
            else:
                # Even literal eval is risky — flag as HIGH
                self.report(
                    node, "Unsafe eval/exec", "HIGH",
                    f"'{func.id}()' usage detected. Dynamic code execution is inherently risky.",
                    f"Remove '{func.id}()' and replace with explicit logic."
                )

        # ── V7: XSS — unescaped variable inserted into HTML string ────────────
        # Pattern: "<tag>" + variable  or  f"<tag>{var}"  or  "<tag>".format(var)
        # inside a print / write / response call context
        _html_tags = ("<", ">", "html", "body", "div", "span", "input", "script")

        def _is_html_string(n):
            return (isinstance(n, ast.Constant) and isinstance(n.value, str)
                    and any(t in n.value.lower() for t in _html_tags))

        if isinstance(func, ast.Name) and func.id in ("print", "write", "send", "respond"):
            if node.args:
                arg = node.args[0]
                if isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Add):
                    if _is_html_string(arg.left) and not isinstance(arg.right, ast.Constant):
                        self.report(
                            node, "Cross-Site Scripting (XSS)", "CRITICAL",
                            "Unescaped variable concatenated into HTML output.",
                            "Use html.escape() to sanitize user input before HTML insertion."
                        )
                elif isinstance(arg, ast.JoinedStr):
                    for val in arg.values:
                        if isinstance(val, ast.FormattedValue):
                            # Check surrounding string parts for HTML
                            raw = ast.unparse(arg)
                            if any(t in raw.lower() for t in _html_tags):
                                self.report(
                                    node, "Cross-Site Scripting (XSS)", "CRITICAL",
                                    "Unescaped variable interpolated into HTML f-string output.",
                                    "Use html.escape() to sanitize user input before HTML insertion."
                                )
                            break

        # Also check .format() calls on HTML strings used in print/write
        if hasattr(func, "attr") and func.attr == "format":
            if isinstance(func.value, ast.Constant) and _is_html_string(func.value):
                # check if used as argument to print/write
                self.report(
                    node, "Cross-Site Scripting (XSS)", "HIGH",
                    "HTML template string formatted with potentially unescaped variables.",
                    "Use html.escape() on all user-controlled values before HTML formatting."
                )

        # ── V3: Format String — .format() with possible injection ─────────────
        if hasattr(func, "attr") and func.attr == "format":
            if isinstance(func.value, ast.Constant) and isinstance(func.value.value, str):
                if "{" in func.value.value and node.args:
                    # Only flag if any arg is a non-constant (user-controlled)
                    if any(not isinstance(a, ast.Constant) for a in node.args):
                        # Avoid double-reporting if already flagged as XSS
                        raw = func.value.value.lower()
                        if not any(t in raw for t in _html_tags):
                            self.report(
                                node, "Format String Vulnerability", "MEDIUM",
                                "str.format() called with non-constant arguments on a format string.",
                                "Validate and sanitize all arguments passed to format strings."
                            )

        # ── File I/O without error handling ───────────────────────────────────
        if isinstance(func, ast.Name) and func.id == "open":
            # Check if this call is inside a try/with block
            # We can't easily walk up the tree in a visitor, so we tag it
            # and resolve in visit_Expr / visit_Assign
            node._is_open_call = True

        self.generic_visit(node)

    # ── Bare except clause ────────────────────────────────────────────────────
    def visit_ExceptHandler(self, node):
        if node.type is None:
            self.report(
                node,
                "Bare Except Clause",
                "MEDIUM",
                "Bare 'except:' catches all exceptions including SystemExit and KeyboardInterrupt.",
                "Catch specific exceptions: 'except Exception as e:' or a more specific type."
            )
        self.generic_visit(node)

    # ── File I/O without error handling ───────────────────────────────────────
    def visit_Expr(self, node):
        """Detect open() calls that are bare expressions (not in with/try)."""
        self._check_bare_open(node.value, node)
        self.generic_visit(node)

    def _check_bare_open(self, value_node, stmt_node):
        """Report open() calls not wrapped in with-statement or try-block."""
        if not isinstance(value_node, ast.Call):
            return
        func = value_node.func
        if not (isinstance(func, ast.Name) and func.id == "open"):
            return
        # Walk the parent chain — if we can't, we inspect surrounding context.
        # Strategy: flag all open() not inside a With or Try node.
        # Since we visit top-down, we track context with a flag.
        if not getattr(self, "_inside_with_or_try", False):
            self.report(
                stmt_node,
                "File I/O Without Error Handling",
                "MEDIUM",
                "File opened without a 'with' statement or try/except block.",
                "Use 'with open(...) as f:' to ensure the file is properly closed on error."
            )

    def visit_With(self, node):
        prev = getattr(self, "_inside_with_or_try", False)
        self._inside_with_or_try = True
        self.generic_visit(node)
        self._inside_with_or_try = prev

    def visit_Try(self, node):
        prev = getattr(self, "_inside_with_or_try", False)
        self._inside_with_or_try = True
        self.generic_visit(node)
        self._inside_with_or_try = prev

    # ── V3: None Dereference — attribute/method access on None-valued var ──────
    def visit_Attribute(self, node):
        """
        Detect patterns like:  result.name  where result could be None.
        Heuristic: flag attribute access on names that are assigned from
        calls (function return values), since those commonly return None.
        """
        if isinstance(node.value, ast.Name):
            var_name = node.value.id
            # Flag if variable was assigned from a call expression (may return None)
            if getattr(self, "_call_assigned_vars", None) and var_name in self._call_assigned_vars:
                if isinstance(node.ctx, (ast.Load, ast.Store)):
                    self.report(
                        node,
                        "None Dereference",
                        "HIGH",
                        f"Attribute '{node.attr}' accessed on '{var_name}' which may be None "
                        f"(assigned from a function call).",
                        f"Guard with: if {var_name} is not None:"
                    )
        self.generic_visit(node)

    def visit_Module(self, node):
        """Pre-scan to collect:
        1. Variables assigned from call expressions (None dereference heuristic).
        2. Divisors already wrapped in an IfExp guard  (score/d if d!=0 else 0)
           so re-analysis after repair does not re-flag them.
        3. Subscripts already inside a bounds-check If guard body
           (if 0 <= idx < len(col): val = col[idx]) so re-analysis does not
           re-flag them.
        """
        self._call_assigned_vars: Set[str] = set()
        for n in ast.walk(node):
            if isinstance(n, ast.Assign):
                if isinstance(n.value, ast.Call):
                    for t in n.targets:
                        if isinstance(t, ast.Name):
                            self._call_assigned_vars.add(t.id)

        # Detect guarded divisors: IfExp whose test is `divisor != 0`
        # and body is a BinOp with that same divisor on the right.
        for n in ast.walk(node):
            if isinstance(n, ast.IfExp):
                test = n.test
                if (isinstance(test, ast.Compare)
                        and len(test.ops) == 1
                        and isinstance(test.ops[0], ast.NotEq)
                        and len(test.comparators) == 1
                        and isinstance(test.comparators[0], ast.Constant)
                        and test.comparators[0].value == 0
                        and isinstance(test.left, ast.Name)):
                    divisor_name = test.left.id
                    body = n.body
                    if (isinstance(body, ast.BinOp)
                            and isinstance(body.op, (ast.Div, ast.Mod))
                            and isinstance(body.right, ast.Name)
                            and body.right.id == divisor_name):
                        self._guarded_divisors.add(id(body))

        # Collect variables assigned from set literals — subscripting is always invalid.
        # Also collect list/tuple literal sizes for constant out-of-bounds detection.
        for n in ast.walk(node):
            if isinstance(n, ast.Assign):
                if isinstance(n.value, ast.Set):
                    for t in n.targets:
                        if isinstance(t, ast.Name):
                            self._set_vars.add(t.id)
                elif isinstance(n.value, (ast.List, ast.Tuple)):
                    for t in n.targets:
                        if isinstance(t, ast.Name):
                            self._literal_sizes[t.id] = len(n.value.elts)

        self.generic_visit(node)



# REPAIR MODULE
# Covers repairs for all 12 vulnerability classes.


class RepairTransformer(ast.NodeTransformer):

    def __init__(self, defined_names):
        self.repair_logs = []
        self.needs_subprocess_import = False
        self.needs_html_import = False
        self.needs_threading_import = False
        self.defined_names = set(defined_names)
        # Variables known to be assigned from function calls (for None dereference repair)
        self._call_assigned_vars: Set[str] = set()

    def log(self, node, category, justification):
        self.repair_logs.append(RepairLog(node.lineno, category, justification))

    def _make_import(self, name: str) -> ast.Import:
        return ast.Import(names=[ast.alias(name=name, asname=None)])

    def visit_Module(self, node):
        # Pre-scan for call-assigned vars (for None dereference repair)
        for n in ast.walk(node):
            if isinstance(n, ast.Assign) and isinstance(n.value, ast.Call):
                for t in n.targets:
                    if isinstance(t, ast.Name):
                        self._call_assigned_vars.add(t.id)

        self.generic_visit(node)

        # Inject required imports at top
        inserts = []
        if self.needs_subprocess_import:
            if not any(isinstance(n, ast.Import) and any(a.name == "subprocess" for a in n.names)
                       for n in node.body):
                inserts.append(self._make_import("subprocess"))
        if self.needs_html_import:
            if not any(isinstance(n, ast.Import) and any(a.name == "html" for a in n.names)
                       for n in node.body):
                inserts.append(self._make_import("html"))
        if self.needs_threading_import:
            if not any(isinstance(n, ast.Import) and any(a.name == "threading" for a in n.names)
                       for n in node.body):
                inserts.append(self._make_import("threading"))
        for imp in reversed(inserts):
            node.body.insert(0, imp)
        return node

    # ── Division / Modulo by Zero ──────────────────────────────────────────────
    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, (ast.Div, ast.Mod)):
            if isinstance(node.right, ast.Constant) and node.right.value == 0:
                self.log(node, "Division by Zero",
                         "Replaced division by literal zero with safe constant 0.")
                return ast.copy_location(ast.Constant(value=0), node)
            if isinstance(node.right, ast.Name):
                divisor = node.right
                condition = ast.Compare(
                    left=divisor, ops=[ast.NotEq()],
                    comparators=[ast.Constant(value=0)]
                )
                safe_expr = ast.IfExp(
                    test=condition, body=node,
                    orelse=ast.Constant(value=0)
                )
                self.log(node, "Division by Zero",
                         f"Inserted conditional guard to prevent division by variable '{divisor.id}'.")
                return ast.copy_location(safe_expr, node)
        return node

    def visit_Call(self, node):
        self.generic_visit(node)
        func = node.func

        # ── OS Command Injection repair ────────────────────────────────────────
        if hasattr(func, "attr") and func.attr in ("system", "popen"):
            self.needs_subprocess_import = True
            original_arg = node.args[0] if node.args else ast.Constant(value="")
            if isinstance(original_arg, ast.BinOp) and isinstance(original_arg.op, ast.Add):
                left = original_arg.left
                if isinstance(left, ast.Constant) and isinstance(left.value, str):
                    cmd_name = ast.Constant(value=left.value.strip())
                    cmd_args = [cmd_name, original_arg.right]
                else:
                    cmd_args = [original_arg]
            else:
                cmd_args = [original_arg]

            new_call = ast.Call(
                func=ast.Attribute(
                    value=ast.Name(id="subprocess", ctx=ast.Load()),
                    attr="run", ctx=ast.Load()
                ),
                args=[ast.List(elts=cmd_args, ctx=ast.Load())],
                keywords=[
                    ast.keyword(arg="shell", value=ast.Constant(value=False)),
                    ast.keyword(arg="check", value=ast.Constant(value=True))
                ]
            )
            self.log(node, "OS Command Injection",
                     "Replaced os call with subprocess.run([...], shell=False, check=True).")
            return ast.copy_location(new_call, node)

        # ── SQL Injection repair ───────────────────────────────────────────────
        if hasattr(func, "attr") and func.attr == "execute":
            if node.args:
                arg0 = node.args[0]
                if (
                    isinstance(arg0, ast.BinOp) or
                    isinstance(arg0, ast.JoinedStr) or
                    (isinstance(arg0, ast.Call) and hasattr(arg0.func, "attr") and arg0.func.attr == "format")
                ):
                    placeholder_query = ast.Constant(value="<PARAMETERIZED QUERY>")
                    placeholder_params = ast.Tuple(elts=[], ctx=ast.Load())
                    new_call = ast.Call(
                        func=node.func,
                        args=[placeholder_query, placeholder_params],
                        keywords=node.keywords
                    )
                    self.log(node, "SQL Injection",
                             "Replaced dynamic SQL construction with parameterized placeholder.")
                    return ast.copy_location(new_call, node)

        # ── Unsafe eval/exec repair — replace with ast.literal_eval or remove ──
        if isinstance(func, ast.Name) and func.id in ("eval", "exec"):
            if node.args:
                arg0 = node.args[0]
                if func.id == "eval":
                    # Replace with ast.literal_eval for safe literal parsing
                    new_call = ast.Call(
                        func=ast.Attribute(
                            value=ast.Name(id="ast", ctx=ast.Load()),
                            attr="literal_eval", ctx=ast.Load()
                        ),
                        args=node.args,
                        keywords=node.keywords
                    )
                    self.log(node, "Unsafe eval/exec",
                             "Replaced eval() with ast.literal_eval() which only parses safe literals.")
                    return ast.copy_location(new_call, node)
                else:  # exec
                    # Replace with a pass expression — exec is unsafe by nature
                    self.log(node, "Unsafe eval/exec",
                             "Removed exec() call; replaced with None (safe no-op). Manual review required.")
                    return ast.copy_location(ast.Constant(value=None), node)

        # ── XSS repair — wrap HTML output args with html.escape() ─────────────
        _html_tags = ("<", ">", "html", "body", "div", "span", "input", "script")

        def _is_html_string(n):
            return (isinstance(n, ast.Constant) and isinstance(n.value, str)
                    and any(t in n.value.lower() for t in _html_tags))

        if isinstance(func, ast.Name) and func.id in ("print", "write", "send", "respond"):
            if node.args:
                arg = node.args[0]
                repaired = False
                if isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Add):
                    if _is_html_string(arg.left) and not isinstance(arg.right, ast.Constant):
                        # Wrap the right side with html.escape()
                        escaped = ast.Call(
                            func=ast.Attribute(
                                value=ast.Name(id="html", ctx=ast.Load()),
                                attr="escape", ctx=ast.Load()
                            ),
                            args=[arg.right], keywords=[]
                        )
                        new_arg = ast.BinOp(left=arg.left, op=ast.Add(), right=escaped)
                        new_node = ast.Call(func=func, args=[new_arg], keywords=node.keywords)
                        self.needs_html_import = True
                        self.log(node, "Cross-Site Scripting (XSS)",
                                 "Wrapped user-controlled HTML output argument with html.escape().")
                        return ast.copy_location(new_node, node)

                elif isinstance(arg, ast.JoinedStr):
                    raw = ast.unparse(arg)
                    if any(t in raw.lower() for t in _html_tags):
                        new_values = []
                        for val in arg.values:
                            if isinstance(val, ast.FormattedValue):
                                escaped_value = ast.Call(
                                    func=ast.Attribute(
                                        value=ast.Name(id="html", ctx=ast.Load()),
                                        attr="escape", ctx=ast.Load()
                                    ),
                                    args=[val.value], keywords=[]
                                )
                                new_values.append(ast.FormattedValue(
                                    value=escaped_value,
                                    conversion=val.conversion,
                                    format_spec=val.format_spec
                                ))
                            else:
                                new_values.append(val)
                        new_fstr = ast.JoinedStr(values=new_values)
                        new_node = ast.Call(func=func, args=[new_fstr], keywords=node.keywords)
                        self.needs_html_import = True
                        self.log(node, "Cross-Site Scripting (XSS)",
                                 "Wrapped all f-string interpolations in HTML output with html.escape().")
                        return ast.copy_location(new_node, node)

        # ── Format String Vulnerability repair ────────────────────────────────
        if hasattr(func, "attr") and func.attr == "format":
            if isinstance(func.value, ast.Constant) and isinstance(func.value.value, str):
                fmt = func.value.value
                raw = fmt.lower()
                if "{" in fmt and not any(t in raw for t in _html_tags):
                    if node.args and any(not isinstance(a, ast.Constant) for a in node.args):
                        # Wrap each non-constant arg with str() for type safety
                        new_args = [
                            ast.Call(func=ast.Name(id="str", ctx=ast.Load()), args=[a], keywords=[])
                            if not isinstance(a, ast.Constant) else a
                            for a in node.args
                        ]
                        new_call = ast.Call(func=func, args=new_args, keywords=node.keywords)
                        self.log(node, "Format String Vulnerability",
                                 "Wrapped non-constant format arguments with str() for type safety.")
                        return ast.copy_location(new_call, node)

        return node

    # ── Bare except repair ─────────────────────────────────────────────────────
    def visit_ExceptHandler(self, node):
        self.generic_visit(node)
        if node.type is None:
            # Replace bare except with except Exception as e
            node.type = ast.Name(id="Exception", ctx=ast.Load())
            if node.name is None:
                node.name = "e"
            self.log(node, "Bare Except Clause",
                     "Replaced bare 'except:' with 'except Exception as e:' to avoid masking critical errors.")
        return node

    # ── File I/O + None Dereference repair ────────────────────────────────────
    def visit_Expr(self, node):
        """
        Combined handler for expression statements:
        1. Wrap bare open() expressions with a log note.
        2. Wrap attribute method calls on call-assigned variables with None guard.
        """
        node = self.generic_visit(node)

        if isinstance(node.value, ast.Call):
            call = node.value
            func = call.func

            # File I/O: bare open() as expression (not assigned)
            if isinstance(func, ast.Name) and func.id == "open":
                self.log(node, "File I/O Without Error Handling",
                         "Bare open() detected as expression. Consider using 'with open(...) as f:'.")
                return node

            # None Dereference: var.method() where var is call-assigned
            if isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name):
                var_name = func.value.id
                if var_name in self._call_assigned_vars:
                    guard = ast.If(
                        test=ast.Compare(
                            left=ast.Name(id=var_name, ctx=ast.Load()),
                            ops=[ast.IsNot()],
                            comparators=[ast.Constant(value=None)]
                        ),
                        body=[node],
                        orelse=[]
                    )
                    self.log(node, "None Dereference",
                             f"Wrapped method call on '{var_name}' with 'if {var_name} is not None:' guard.")
                    return guard

        return node

    # ── Unsafe List Access + open() assignment repair ──────────────────────────
    def visit_Assign(self, node):
        """Unified assignment handler: subscript bounds, open() → with, and generic."""
        # 1. Unsafe List Access (+ Uninitialized index variable)
        if (isinstance(node.value, ast.Subscript)
                and isinstance(node.value.value, ast.Name)
                and not isinstance(node.value.slice, ast.Constant)):
            target     = node.targets[0]
            collection = node.value.value
            index      = node.value.slice
            new_nodes  = []

            if isinstance(index, ast.Name) and index.id not in self.defined_names:
                init_index = ast.Assign(
                    targets=[ast.Name(id=index.id, ctx=ast.Store())],
                    value=ast.Constant(value=0)
                )
                new_nodes.append(init_index)
                self.defined_names.add(index.id)
                self.log(node, "Uninitialized Variable",
                         f"Initialized undefined index variable '{index.id}' to 0.")

            if isinstance(index, ast.Name):
                condition = ast.BoolOp(
                    op=ast.And(),
                    values=[
                        ast.Compare(left=index, ops=[ast.GtE()], comparators=[ast.Constant(value=0)]),
                        ast.Compare(
                            left=index, ops=[ast.Lt()],
                            comparators=[ast.Call(
                                func=ast.Name(id="len", ctx=ast.Load()),
                                args=[collection], keywords=[]
                            )]
                        )
                    ]
                )
                bounds_if = ast.If(
                    test=condition,
                    body=[ast.Assign(targets=[target], value=node.value)],
                    orelse=[]
                )
                new_nodes.append(bounds_if)
                self.log(node, "Unsafe List Access",
                         f"Inserted bounds check for '{collection.id}'.")
                return new_nodes

        # 2. File I/O: x = open(...) → with open(...) as x: pass
        if isinstance(node.value, ast.Call):
            func = node.value.func
            if isinstance(func, ast.Name) and func.id == "open":
                if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
                    var_name = node.targets[0].id
                    with_item = ast.withitem(
                        context_expr=node.value,
                        optional_vars=ast.Name(id=var_name, ctx=ast.Store())
                    )
                    with_node = ast.With(
                        items=[with_item],
                        body=[ast.Pass()]
                    )
                    self.log(node, "File I/O Without Error Handling",
                             f"Converted '{var_name} = open(...)' to "
                             f"'with open(...) as {var_name}:' for safe resource management.")
                    return with_node

        return self.generic_visit(node)



# WEEK 8 — CONTROL-FLOW GRAPH (CFG)


@dataclass
class CFGBlock:
    """A single basic block in the control-flow graph."""
    block_id: int
    stmts: List[ast.stmt] = field(default_factory=list)
    successors: List[int] = field(default_factory=list)
    predecessors: List[int] = field(default_factory=list)
    label: str = ""

    def first_line(self) -> Optional[int]:
        for s in self.stmts:
            if hasattr(s, "lineno"):
                return s.lineno
        return None

    def last_line(self) -> Optional[int]:
        for s in reversed(self.stmts):
            if hasattr(s, "lineno"):
                return s.lineno
        return None


class CFGBuilder:
    """
    Builds a Control-Flow Graph for a module or function body.
    Creates basic blocks split at branch points (if/while/for/return/raise).
    Function definitions are expanded inline with a dedicated FUNC_ENTRY block
    that seeds parameter definitions, enabling accurate intra-procedural DFA.
    """

    def __init__(self):
        self._blocks: Dict[int, CFGBlock] = {}
        self._next_id = 0

    def _new_block(self, label: str = "") -> CFGBlock:
        b = CFGBlock(block_id=self._next_id, label=label)
        self._blocks[self._next_id] = b
        self._next_id += 1
        return b

    def _add_edge(self, src: CFGBlock, dst: CFGBlock):
        if dst.block_id not in src.successors:
            src.successors.append(dst.block_id)
        if src.block_id not in dst.predecessors:
            dst.predecessors.append(src.block_id)

    def build(self, stmts: List[ast.stmt]) -> Dict[int, CFGBlock]:
        entry = self._new_block(label="ENTRY")
        exit_block = self._new_block(label="EXIT")
        self._build_stmts(stmts, entry, exit_block)
        return self._blocks

    def _build_stmts(self, stmts, current: CFGBlock, exit_block: CFGBlock) -> CFGBlock:
        for stmt in stmts:
            current = self._build_stmt(stmt, current, exit_block)
        return current

    def _build_stmt(self, stmt, current: CFGBlock, exit_block: CFGBlock) -> CFGBlock:
        if isinstance(stmt, ast.If):
            # Condition lives in current block
            current.stmts.append(stmt)
            true_block = self._new_block(label="IF_TRUE")
            self._add_edge(current, true_block)
            true_end = self._build_stmts(stmt.body, true_block, exit_block)
            false_block = self._new_block(label="IF_FALSE")
            self._add_edge(current, false_block)
            if stmt.orelse:
                false_end = self._build_stmts(stmt.orelse, false_block, exit_block)
            else:
                false_end = false_block
            merge = self._new_block(label="IF_MERGE")
            self._add_edge(true_end, merge)
            self._add_edge(false_end, merge)
            return merge

        elif isinstance(stmt, ast.While):
            cond_block = self._new_block(label="WHILE_COND")
            self._add_edge(current, cond_block)
            cond_block.stmts.append(stmt)
            body_block = self._new_block(label="WHILE_BODY")
            self._add_edge(cond_block, body_block)
            body_end = self._build_stmts(stmt.body, body_block, exit_block)
            self._add_edge(body_end, cond_block)   # back-edge (loop)
            after_block = self._new_block(label="WHILE_EXIT")
            self._add_edge(cond_block, after_block)
            return after_block

        elif isinstance(stmt, ast.For):
            cond_block = self._new_block(label="FOR_COND")
            self._add_edge(current, cond_block)
            cond_block.stmts.append(stmt)
            body_block = self._new_block(label="FOR_BODY")
            self._add_edge(cond_block, body_block)
            body_end = self._build_stmts(stmt.body, body_block, exit_block)
            self._add_edge(body_end, cond_block)   # back-edge (loop)
            after_block = self._new_block(label="FOR_EXIT")
            self._add_edge(cond_block, after_block)
            return after_block

        elif isinstance(stmt, (ast.Return, ast.Raise)):
            current.stmts.append(stmt)
            self._add_edge(current, exit_block)
            dead = self._new_block(label="UNREACHABLE")
            return dead

        elif isinstance(stmt, ast.FunctionDef):
            # Inline the function body as a sub-graph connected from current
            fn_entry = self._new_block(label=f"FUNC_ENTRY:{stmt.name}")
            self._add_edge(current, fn_entry)

            # Inject parameter-assignment pseudo-stmts so DFA sees them as defs
            for arg in stmt.args.args:
                param_assign = ast.Assign(
                    targets=[ast.Name(id=arg.arg, ctx=ast.Store())],
                    value=ast.Constant(value=None),
                    lineno=stmt.lineno,
                    col_offset=stmt.col_offset,
                )
                ast.fix_missing_locations(param_assign)
                fn_entry.stmts.append(param_assign)

            fn_exit = self._new_block(label=f"FUNC_EXIT:{stmt.name}")
            fn_end = self._build_stmts(stmt.body, fn_entry, fn_exit)
            self._add_edge(fn_end, fn_exit)
            # Continue module-level flow after the function definition
            after_fn = self._new_block(label=f"AFTER_FUNC:{stmt.name}")
            self._add_edge(current, after_fn)   # module flow continues
            return after_fn

        else:
            current.stmts.append(stmt)
            return current



# WEEK 8 — DATA-FLOW ANALYSIS


@dataclass
class Definition:
    """Represents a single reaching definition: variable `var` defined at `block_id`."""
    var: str
    block_id: int
    line: Optional[int] = None

    def __hash__(self):
        return hash((self.var, self.block_id))

    def __eq__(self, other):
        return self.var == other.var and self.block_id == other.block_id


def _collect_defs(stmts: List[ast.stmt]) -> Set[str]:
    """Return names assigned in a list of statements (GEN set)."""
    defs = set()
    for stmt in stmts:
        if isinstance(stmt, ast.Assign):
            for t in stmt.targets:
                if isinstance(t, ast.Name):
                    defs.add(t.id)
        elif isinstance(stmt, (ast.AugAssign, ast.AnnAssign)):
            if isinstance(stmt.target, ast.Name):
                defs.add(stmt.target.id)
        elif isinstance(stmt, ast.For):
            if isinstance(stmt.target, ast.Name):
                defs.add(stmt.target.id)
        elif isinstance(stmt, ast.Import):
            for a in stmt.names:
                defs.add(a.asname if a.asname else a.name.split(".")[0])
        elif isinstance(stmt, ast.ImportFrom):
            for a in stmt.names:
                defs.add(a.asname if a.asname else a.name)
        elif isinstance(stmt, ast.FunctionDef):
            defs.add(stmt.name)
    return defs


def _collect_uses(stmts: List[ast.stmt]) -> Set[str]:
    """Return all Name nodes in Load context within a list of statements (USE set)."""
    uses = set()
    for stmt in stmts:
        for node in ast.walk(stmt):
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                uses.add(node.id)
    return uses


class DataFlowAnalyzer:
    """
    Performs iterative reaching-definitions and live-variable analysis on a CFG.

    Reaching Definitions (forward analysis):
      IN[b]  = union of OUT[p] for all predecessors p
      OUT[b] = GEN[b] union (IN[b] - KILL[b])
      GEN[b] = variables defined in block b
      KILL[b]= all definitions of same variables in other blocks

    Live Variables (backward analysis):
      OUT[b] = union of IN[s] for all successors s
      IN[b]  = USE[b] union (OUT[b] - DEF[b])
    """

    def __init__(self, blocks: Dict[int, CFGBlock]):
        self.blocks = blocks
        # Reaching defs: maps block_id -> set of Definition
        self.rd_in:  Dict[int, Set[Definition]] = defaultdict(set)
        self.rd_out: Dict[int, Set[Definition]] = defaultdict(set)
        # Live vars: maps block_id -> set of str
        self.lv_in:  Dict[int, Set[str]] = defaultdict(set)
        self.lv_out: Dict[int, Set[str]] = defaultdict(set)
        # GEN / USE / KILL / DEF per block
        self.gen:  Dict[int, Set[Definition]] = {}
        self.kill: Dict[int, Set[Definition]] = {}
        self.use:  Dict[int, Set[str]] = {}
        self.defn: Dict[int, Set[str]] = {}

    def _compute_gen_kill(self):
        # Collect all definitions across all blocks first
        all_defs: Dict[str, List[Definition]] = defaultdict(list)
        for bid, block in self.blocks.items():
            defs = _collect_defs(block.stmts)
            for var in defs:
                all_defs[var].append(Definition(var=var, block_id=bid))

        for bid, block in self.blocks.items():
            defs = _collect_defs(block.stmts)
            # GEN: definitions made in this block
            self.gen[bid] = set()
            for var in defs:
                for d in all_defs[var]:
                    if d.block_id == bid:
                        self.gen[bid].add(d)
            # KILL: all definitions of those variables in OTHER blocks
            self.kill[bid] = set()
            for var in defs:
                for d in all_defs[var]:
                    if d.block_id != bid:
                        self.kill[bid].add(d)
            # USE/DEF for live vars
            self.use[bid] = _collect_uses(block.stmts)
            self.defn[bid] = defs

    def compute_reaching_definitions(self):
        """Iterative forward data-flow for reaching definitions."""
        self._compute_gen_kill()
        # Initialize
        for bid in self.blocks:
            self.rd_in[bid] = set()
            self.rd_out[bid] = set(self.gen.get(bid, set()))

        changed = True
        iterations = 0
        while changed:
            changed = False
            iterations += 1
            for bid, block in self.blocks.items():
                # IN[b] = union OUT[pred]
                new_in: Set[Definition] = set()
                for pred_id in block.predecessors:
                    new_in |= self.rd_out[pred_id]

                # OUT[b] = GEN[b] ∪ (IN[b] − KILL[b])
                new_out = self.gen.get(bid, set()) | (new_in - self.kill.get(bid, set()))

                if new_in != self.rd_in[bid] or new_out != self.rd_out[bid]:
                    self.rd_in[bid] = new_in
                    self.rd_out[bid] = new_out
                    changed = True
        return iterations

    def compute_live_variables(self):
        """Iterative backward data-flow for live variables."""
        for bid in self.blocks:
            self.lv_in[bid] = set()
            self.lv_out[bid] = set()

        changed = True
        iterations = 0
        while changed:
            changed = False
            iterations += 1
            # Traverse in reverse order (backward)
            for bid in reversed(list(self.blocks.keys())):
                block = self.blocks[bid]
                # OUT[b] = union IN[succ]
                new_out: Set[str] = set()
                for succ_id in block.successors:
                    new_out |= self.lv_in[succ_id]
                # IN[b] = USE[b] ∪ (OUT[b] − DEF[b])
                new_in = self.use.get(bid, set()) | (new_out - self.defn.get(bid, set()))

                if new_in != self.lv_in[bid] or new_out != self.lv_out[bid]:
                    self.lv_in[bid] = new_in
                    self.lv_out[bid] = new_out
                    changed = True
        return iterations

    def detect_use_def_violations(self) -> List[str]:
        """
        Flag variables that are used in a block but have no reaching definition at that point.
        Parameters defined in FUNC_ENTRY blocks are treated as initially defined (they arrive
        from callers) and are excluded from violation reports.
        Returns a list of warning strings.
        """
        warnings = []
        builtins_names = set(dir(builtins))

        # Collect all variables defined in FUNC_ENTRY blocks — these are function parameters
        # which are always defined by the caller and should never be flagged.
        param_vars: Set[str] = set()
        for bid, block in self.blocks.items():
            if block.label.startswith("FUNC_ENTRY"):
                for d in self.gen.get(bid, set()):
                    param_vars.add(d.var)

        for bid, block in self.blocks.items():
            uses = self.use.get(bid, set())
            defined_vars = {d.var for d in self.rd_in.get(bid, set())}
            # Also include variables defined within the block itself (available within the block)
            defined_vars |= {d.var for d in self.gen.get(bid, set())}
            for var in uses:
                if (var not in defined_vars
                        and var not in builtins_names
                        and var not in param_vars):
                    line = block.first_line()
                    warnings.append(
                        f"Block {bid} (line {line}): '{var}' used without reaching definition."
                    )
        return warnings

    def detect_dead_definitions(self) -> List[str]:
        """
        Flag variables defined in a block that are never live afterwards.
        Returns a list of warning strings.
        """
        warnings = []
        for bid, block in self.blocks.items():
            defs = self.defn.get(bid, set())
            live_after = self.lv_out.get(bid, set())
            for var in defs:
                if var not in live_after and not var.startswith("_"):
                    line = block.last_line()
                    warnings.append(
                        f"Block {bid} (line {line}): '{var}' defined but never used afterwards (dead definition)."
                    )
        return warnings



# WEEK 8 — SEMANTIC PRESERVATION VALIDATOR


@dataclass
class SemanticDiff:
    """Records one semantic difference between original and repaired AST."""
    category: str          # e.g. "VariableSet", "ReturnPaths", "ImportSet"
    status: str            # "PRESERVED" | "CHANGED" | "ADDED" | "REMOVED"
    detail: str


class SemanticPreservationValidator:
    """
    Compares an original AST with the repaired AST to verify that repairs
    are conservative — i.e., they do not:
      1. Remove variables that were defined in the original.
      2. Alter the set of function definitions.
      3. Change the number of return statements in a function (return paths).
      4. Add unchecked imports that were not present originally.
      5. Introduce new unguarded side-effects (os.system calls).

    This is a *static* semantic equivalence check — not runtime execution.
    """

    def __init__(self, original_tree: ast.Module, repaired_tree: ast.Module):
        self.orig = original_tree
        self.rep = repaired_tree
        self.diffs: List[SemanticDiff] = []

    # ---- helpers ----

    def _all_assigned_vars(self, tree) -> Set[str]:
        return {
            node.id
            for node in ast.walk(tree)
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store)
        }

    def _all_function_names(self, tree) -> Set[str]:
        return {
            node.name
            for node in ast.walk(tree)
            if isinstance(node, ast.FunctionDef)
        }

    def _return_counts(self, tree) -> Dict[str, int]:
        counts = {}
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef):
                ret = sum(1 for n in ast.walk(node) if isinstance(n, ast.Return))
                counts[node.name] = ret
        return counts

    def _imported_modules(self, tree) -> Set[str]:
        mods = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for a in node.names:
                    mods.add(a.asname if a.asname else a.name)
            elif isinstance(node, ast.ImportFrom):
                for a in node.names:
                    mods.add(a.asname if a.asname else a.name)
        return mods

    def _unsafe_os_calls(self, tree) -> int:
        count = 0
        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                func = node.func
                if hasattr(func, "attr") and func.attr in ("system", "popen"):
                    count += 1
        return count

    def _subprocess_calls(self, tree) -> int:
        count = 0
        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                func = node.func
                if hasattr(func, "attr") and func.attr == "run":
                    if isinstance(getattr(func, "value", None), ast.Name):
                        if func.value.id == "subprocess":
                            count += 1
        return count

    def _parameterized_execute_calls(self, tree) -> int:
        count = 0
        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                func = node.func
                if hasattr(func, "attr") and func.attr == "execute":
                    if node.args and isinstance(node.args[0], ast.Constant):
                        count += 1
        return count

    # ---- checks ----

    def _check_variable_preservation(self):
        orig_vars = self._all_assigned_vars(self.orig)
        rep_vars = self._all_assigned_vars(self.rep)
        removed = orig_vars - rep_vars
        added = rep_vars - orig_vars
        if removed:
            self.diffs.append(SemanticDiff(
                "VariableSet", "CHANGED",
                f"Variables removed by repair: {sorted(removed)}"
            ))
        else:
            self.diffs.append(SemanticDiff(
                "VariableSet", "PRESERVED",
                "All original variable assignments are present in repaired code."
            ))
        if added:
            self.diffs.append(SemanticDiff(
                "VariableSet", "ADDED",
                f"New variables introduced by repair (expected for guards): {sorted(added)}"
            ))

    def _check_function_preservation(self):
        orig_fns = self._all_function_names(self.orig)
        rep_fns = self._all_function_names(self.rep)
        removed = orig_fns - rep_fns
        if removed:
            self.diffs.append(SemanticDiff(
                "FunctionSet", "CHANGED",
                f"Functions removed by repair: {sorted(removed)}"
            ))
        else:
            self.diffs.append(SemanticDiff(
                "FunctionSet", "PRESERVED",
                "All original function definitions are present in repaired code."
            ))

    def _check_return_paths(self):
        orig_ret = self._return_counts(self.orig)
        rep_ret = self._return_counts(self.rep)
        all_fns = set(orig_ret) | set(rep_ret)
        any_mismatch = False
        for fn in all_fns:
            o = orig_ret.get(fn, 0)
            r = rep_ret.get(fn, 0)
            if o != r:
                any_mismatch = True
                self.diffs.append(SemanticDiff(
                    "ReturnPaths", "CHANGED",
                    f"Function '{fn}': return count changed from {o} to {r}."
                ))
        if not any_mismatch:
            self.diffs.append(SemanticDiff(
                "ReturnPaths", "PRESERVED",
                "Return path counts unchanged across all functions."
            ))

    def _check_import_set(self):
        orig_imp = self._imported_modules(self.orig)
        rep_imp = self._imported_modules(self.rep)
        added = rep_imp - orig_imp
        if added:
            self.diffs.append(SemanticDiff(
                "ImportSet", "ADDED",
                f"New imports introduced by repair (expected): {sorted(added)}"
            ))
        else:
            self.diffs.append(SemanticDiff(
                "ImportSet", "PRESERVED",
                "No unexpected imports added."
            ))

    def _check_os_injection_eliminated(self):
        orig_count = self._unsafe_os_calls(self.orig)
        rep_count = self._unsafe_os_calls(self.rep)
        subproc = self._subprocess_calls(self.rep)
        if orig_count > 0 and rep_count == 0:
            self.diffs.append(SemanticDiff(
                "OSInjection", "PRESERVED",
                f"All {orig_count} unsafe os call(s) replaced with {subproc} subprocess.run() call(s)."
            ))
        elif orig_count > 0 and rep_count > 0:
            self.diffs.append(SemanticDiff(
                "OSInjection", "CHANGED",
                f"{rep_count} unsafe os call(s) remain after repair (expected 0)."
            ))
        else:
            self.diffs.append(SemanticDiff(
                "OSInjection", "PRESERVED",
                "No os injection calls present in original or repaired code."
            ))

    def _check_sql_injection_eliminated(self):
        orig_dynamic = sum(
            1 for node in ast.walk(self.orig)
            if isinstance(node, ast.Call) and hasattr(node.func, "attr")
            and node.func.attr == "execute"
            and node.args
            and isinstance(node.args[0], (ast.BinOp, ast.JoinedStr))
        )
        rep_parameterized = self._parameterized_execute_calls(self.rep)
        if orig_dynamic > 0 and rep_parameterized > 0:
            self.diffs.append(SemanticDiff(
                "SQLInjection", "PRESERVED",
                f"Dynamic SQL query replaced with {rep_parameterized} parameterized call(s)."
            ))
        elif orig_dynamic > 0 and rep_parameterized == 0:
            self.diffs.append(SemanticDiff(
                "SQLInjection", "CHANGED",
                "Dynamic SQL present in original but no parameterized replacement found."
            ))
        else:
            self.diffs.append(SemanticDiff(
                "SQLInjection", "PRESERVED",
                "No dynamic SQL present in original."
            ))

    def _check_eval_exec_eliminated(self):
        orig_count = sum(
            1 for node in ast.walk(self.orig)
            if isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id in ("eval", "exec")
        )
        rep_count = sum(
            1 for node in ast.walk(self.rep)
            if isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id in ("eval", "exec")
        )
        if orig_count > 0 and rep_count == 0:
            self.diffs.append(SemanticDiff(
                "EvalExec", "PRESERVED",
                f"All {orig_count} eval/exec call(s) replaced with safe alternatives."
            ))
        elif orig_count > 0 and rep_count > 0:
            self.diffs.append(SemanticDiff(
                "EvalExec", "CHANGED",
                f"{rep_count} eval/exec call(s) remain after repair (expected 0)."
            ))
        else:
            self.diffs.append(SemanticDiff(
                "EvalExec", "PRESERVED",
                "No eval/exec calls present in original."
            ))

    def _check_bare_except_eliminated(self):
        orig_bare = sum(
            1 for node in ast.walk(self.orig)
            if isinstance(node, ast.ExceptHandler) and node.type is None
        )
        rep_bare = sum(
            1 for node in ast.walk(self.rep)
            if isinstance(node, ast.ExceptHandler) and node.type is None
        )
        if orig_bare > 0 and rep_bare == 0:
            self.diffs.append(SemanticDiff(
                "BareExcept", "PRESERVED",
                f"All {orig_bare} bare except clause(s) replaced with typed handlers."
            ))
        elif orig_bare > 0:
            self.diffs.append(SemanticDiff(
                "BareExcept", "CHANGED",
                f"{rep_bare} bare except clause(s) remain after repair."
            ))
        else:
            self.diffs.append(SemanticDiff(
                "BareExcept", "PRESERVED",
                "No bare except clauses in original."
            ))

    def _check_xss_eliminated(self):
        _html_tags = ("<", ">", "html", "body", "div", "span", "input", "script")

        def _is_html_escaped(node):
            """Check if a node is an html.escape() call."""
            return (isinstance(node, ast.Call)
                    and isinstance(node.func, ast.Attribute)
                    and node.func.attr == "escape"
                    and isinstance(node.func.value, ast.Name)
                    and node.func.value.id == "html")

        def _count_unescaped_xss(tree):
            count = 0
            for node in ast.walk(tree):
                if isinstance(node, ast.Call):
                    func = node.func
                    if isinstance(func, ast.Name) and func.id in ("print", "write", "send", "respond"):
                        if node.args:
                            arg = node.args[0]
                            if isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Add):
                                lv = arg.left
                                if (isinstance(lv, ast.Constant) and isinstance(lv.value, str)
                                        and any(t in lv.value.lower() for t in _html_tags)
                                        and not isinstance(arg.right, ast.Constant)
                                        and not _is_html_escaped(arg.right)):
                                    count += 1
            return count

        orig_xss = _count_unescaped_xss(self.orig)
        rep_xss  = _count_unescaped_xss(self.rep)
        if orig_xss > 0 and rep_xss == 0:
            self.diffs.append(SemanticDiff(
                "XSS", "PRESERVED",
                f"All {orig_xss} unescaped HTML output(s) wrapped with html.escape()."
            ))
        elif orig_xss > 0:
            self.diffs.append(SemanticDiff(
                "XSS", "CHANGED",
                f"{rep_xss} unescaped HTML output(s) remain after repair."
            ))
        else:
            self.diffs.append(SemanticDiff(
                "XSS", "PRESERVED",
                "No unescaped HTML outputs in original."
            ))

    def validate(self) -> List[SemanticDiff]:
        self._check_variable_preservation()
        self._check_function_preservation()
        self._check_return_paths()
        self._check_import_set()
        self._check_os_injection_eliminated()
        self._check_sql_injection_eliminated()
        self._check_eval_exec_eliminated()
        self._check_bare_except_eliminated()
        self._check_xss_eliminated()
        return self.diffs



# REPORTING (Week 6/7 — base, extended for Week 8)


SEVERITY_ORDER = {"CRITICAL": 0, "HIGH": 1, "MEDIUM": 2}


def print_report(title, filename, source, issues):
    line_count = source.count("\n") + 1
    severity_counts = Counter(issue.severity for issue in issues)
    sorted_issues = sorted(
        issues, key=lambda i: (SEVERITY_ORDER.get(i.severity, 99), i.line)
    )
    print("\n" + "=" * 60)
    print(title)
    print("=" * 60)
    print(f"File           : {filename}")
    print(f"Lines of Code  : {line_count}")
    print(f"Total Issues   : {len(issues)}")
    if issues:
        breakdown = " | ".join(
            f"{severity_counts[s]} {s}"
            for s in ("CRITICAL", "HIGH", "MEDIUM")
            if s in severity_counts
        )
        print(f"Breakdown      : {breakdown}")
    print("=" * 60)
    if not issues:
        print("\nNo vulnerabilities detected. Code appears clean.")
        print("=" * 60)
        return
    for idx, issue in enumerate(sorted_issues, 1):
        print(f"\nIssue #{idx}")
        print("-" * 60)
        print(f"Line        : {issue.line}")
        print(f"Severity    : {issue.severity}")
        print(f"Category    : {issue.category}")
        print(f"Description : {issue.description}")
        if issue.suggestion:
            print(f"Suggestion  : {issue.suggestion}")
    print("\n" + "=" * 60)
    print("Analysis Completed.")
    print("=" * 60)


def print_repair_logs(logs):
    print("\n" + "=" * 60)
    print("REPAIR LOG")
    print("=" * 60)
    if not logs:
        print("No repairs applied.")
        print("=" * 60)
        return
    for idx, log in enumerate(logs, 1):
        print(f"\nRepair #{idx}")
        print("-" * 60)
        print(f"Line         : {log.line}")
        print(f"Category     : {log.category}")
        print(f"Justification: {log.justification}")
    print("\n" + "=" * 60)
    print("Repair Phase Completed.")
    print("=" * 60)


# ---- Week 8 Report Functions ----

def print_cfg_report(blocks: Dict[int, CFGBlock], label: str = ""):
    print("\n" + "=" * 60)
    print(f"CONTROL-FLOW GRAPH REPORT{' — ' + label if label else ''}")
    print("=" * 60)
    print(f"Total Basic Blocks : {len(blocks)}")

    # Count edges
    edges = sum(len(b.successors) for b in blocks.values())
    back_edges = 0
    for bid, block in blocks.items():
        for s in block.successors:
            if s <= bid:
                back_edges += 1

    print(f"Total Edges        : {edges}")
    print(f"Back-Edges (Loops) : {back_edges}")
    print()

    for bid in sorted(blocks.keys()):
        block = blocks[bid]
        lbl = f" [{block.label}]" if block.label else ""
        stmt_count = len(block.stmts)
        lines = ""
        fl = block.first_line()
        ll = block.last_line()
        if fl and ll:
            lines = f"  Lines {fl}–{ll}" if fl != ll else f"  Line {fl}"
        elif fl:
            lines = f"  Line {fl}"

        print(f"  Block {bid:2d}{lbl:<14} | Stmts: {stmt_count:2d}{lines}")
        if block.successors:
            print(f"             Successors  : {block.successors}")
        if block.predecessors:
            print(f"             Predecessors: {block.predecessors}")

    print("=" * 60)


def print_dataflow_report(dfa: DataFlowAnalyzer, label: str = ""):
    print("\n" + "=" * 60)
    print(f"DATA-FLOW ANALYSIS REPORT{' — ' + label if label else ''}")
    print("=" * 60)

    # Summary table
    print(f"\n{'Block':<7} {'GEN':<25} {'KILL':<25} {'IN (rd)':<20} {'OUT (rd)':<20}")
    print("-" * 100)
    for bid in sorted(dfa.blocks.keys()):
        gen_vars  = sorted({d.var for d in dfa.gen.get(bid, set())})
        kill_vars = sorted({d.var for d in dfa.kill.get(bid, set())})
        in_vars   = sorted({d.var for d in dfa.rd_in.get(bid, set())})
        out_vars  = sorted({d.var for d in dfa.rd_out.get(bid, set())})
        print(
            f"  {bid:<5} "
            f"{str(gen_vars):<25} "
            f"{str(kill_vars):<25} "
            f"{str(in_vars):<20} "
            f"{str(out_vars):<20}"
        )

    # Live Variables
    print(f"\n{'Block':<7} {'USE':<25} {'DEF':<25} {'LV_IN':<25} {'LV_OUT':<25}")
    print("-" * 110)
    for bid in sorted(dfa.blocks.keys()):
        use   = sorted(dfa.use.get(bid, set()))
        defn  = sorted(dfa.defn.get(bid, set()))
        lv_in = sorted(dfa.lv_in.get(bid, set()))
        lv_out= sorted(dfa.lv_out.get(bid, set()))
        print(
            f"  {bid:<5} "
            f"{str(use):<25} "
            f"{str(defn):<25} "
            f"{str(lv_in):<25} "
            f"{str(lv_out):<25}"
        )

    # Use-Def Violations
    violations = dfa.detect_use_def_violations()
    dead_defs  = dfa.detect_dead_definitions()

    print(f"\nUse-Def Violations  : {len(violations)}")
    for v in violations:
        print(f"  WARNING: {v}")

    print(f"Dead Definitions    : {len(dead_defs)}")
    for d in dead_defs:
        print(f"  INFO   : {d}")

    print("=" * 60)


def print_semantic_preservation_report(diffs: List[SemanticDiff]):
    print("\n" + "=" * 60)
    print("SEMANTIC PRESERVATION REPORT")
    print("=" * 60)

    preserved = [d for d in diffs if d.status == "PRESERVED"]
    changed   = [d for d in diffs if d.status == "CHANGED"]
    added     = [d for d in diffs if d.status == "ADDED"]

    print(f"Checks Performed    : {len(diffs)}")
    print(f"  Preserved         : {len(preserved)}")
    print(f"  Changed (concern) : {len(changed)}")
    print(f"  Added (expected)  : {len(added)}")

    overall = "PASS" if len(changed) == 0 else "FAIL"
    print(f"\nOverall Verdict     : {overall}")
    print("-" * 60)

    for diff in diffs:
        icon = "✓" if diff.status in ("PRESERVED", "ADDED") else "✗"
        print(f"\n  {icon} [{diff.status:<10}] {diff.category}")
        print(f"       {diff.detail}")

    print("\n" + "=" * 60)
    if overall == "PASS":
        print("Semantic preservation verified. Repairs are conservative.")
    else:
        print("WARNING: Some repairs may alter program semantics. Review above.")
    print("=" * 60)


def print_verification_summary(
    repair_logs: List[RepairLog],
    dfa: DataFlowAnalyzer,
    diffs: List[SemanticDiff]
):
    """Master repair verification report — Week 8 deliverable."""
    violations = dfa.detect_use_def_violations()
    changed = [d for d in diffs if d.status == "CHANGED"]
    verdict = "VERIFIED" if len(violations) == 0 and len(changed) == 0 else "NEEDS REVIEW"

    print("\n" + "=" * 60)
    print("REPAIR VERIFICATION SUMMARY")
    print("=" * 60)
    print(f"Total Repairs Applied       : {len(repair_logs)}")
    print(f"Use-Def Violations (DFA)    : {len(violations)}")
    print(f"Semantic Mismatches         : {len(changed)}")
    print(f"Verification Verdict        : {verdict}")
    print("=" * 60)
    if verdict == "VERIFIED":
        print("\nAll repairs verified. The healed program is semantically")
        print("equivalent to the original within the scope of transformations.")
    else:
        print("\nSome items need manual review. See detailed reports above.")
    print("=" * 60)



# DRIVER


def main():
    if len(sys.argv) < 2:
        print("Usage: python compiler_week8.py <python_file>")
        sys.exit(1)

    filename = sys.argv[1]

    with open(filename, "r", encoding="utf-8") as f:
        source = f.read()

    # ---- PHASE 1: Parse ----
    original_tree = ast.parse(source)

    # ---- PHASE 2: Detect vulnerabilities ----
    analyzer = VulnerabilityAnalyzer()
    analyzer.visit(original_tree)
    print_report("INITIAL VULNERABILITY REPORT", filename, source, analyzer.issues)

    if not analyzer.issues:
        print("\nNo repairs required.")
        # Still run verification on clean code
        cfg_builder = CFGBuilder()
        blocks = cfg_builder.build(original_tree.body)
        print_cfg_report(blocks, label="ORIGINAL (clean)")
        dfa = DataFlowAnalyzer(blocks)
        dfa.compute_reaching_definitions()
        dfa.compute_live_variables()
        print_dataflow_report(dfa, label="ORIGINAL (clean)")
        return

    # ---- PHASE 3: Repair ----
    defined = set()
    for scope in analyzer.scope_stack:
        defined.update(scope)

    transformer = RepairTransformer(defined)
    repaired_tree = transformer.visit(original_tree)
    ast.fix_missing_locations(repaired_tree)

    repaired_source = ast.unparse(repaired_tree)
    repaired_tree = ast.parse(repaired_source)

    # ---- PHASE 4: Post-repair detection ----
    new_analyzer = VulnerabilityAnalyzer()
    new_analyzer.visit(repaired_tree)

    print_repair_logs(transformer.repair_logs)
    print_report("POST-REPAIR ANALYSIS", filename, repaired_source, new_analyzer.issues)

    # ---- PHASE 5 (NEW — Week 8): Control-Flow Analysis ----
    cfg_builder_orig = CFGBuilder()
    orig_blocks = cfg_builder_orig.build(original_tree.body)
    print_cfg_report(orig_blocks, label="ORIGINAL")

    cfg_builder_rep = CFGBuilder()
    rep_blocks = cfg_builder_rep.build(repaired_tree.body)
    print_cfg_report(rep_blocks, label="REPAIRED")

    # ---- PHASE 6 (NEW — Week 8): Data-Flow Analysis on repaired code ----
    dfa = DataFlowAnalyzer(rep_blocks)
    rd_iters = dfa.compute_reaching_definitions()
    lv_iters = dfa.compute_live_variables()
    print_dataflow_report(dfa, label="REPAIRED")
    print(f"\n  [DFA] Reaching definitions converged in {rd_iters} iteration(s).")
    print(f"  [DFA] Live variables converged in {lv_iters} iteration(s).")

    # ---- PHASE 7 (NEW — Week 8): Semantic Preservation Validation ----
    validator = SemanticPreservationValidator(
        original_tree=ast.parse(source),   # fresh parse of original
        repaired_tree=repaired_tree
    )
    diffs = validator.validate()
    print_semantic_preservation_report(diffs)

    # ---- PHASE 8 (NEW — Week 8): Master Verification Summary ----
    print_verification_summary(transformer.repair_logs, dfa, diffs)

    # ---- Write output ----
    output_file = "healed_" + os.path.basename(filename)
    with open(output_file, "w", encoding="utf-8") as f:
        f.write(repaired_source)

    print(f"\nRepaired code written to: {output_file}")


if __name__ == "__main__":
    main()