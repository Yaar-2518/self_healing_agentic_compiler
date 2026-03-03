"""
Test Sample 3: Mixed Vulnerabilities — Full System Showcase
Showcases ALL detectable vulnerability types in a realistic application context:
  - Division by Zero (literal + variable)
  - SQL Injection (concat + f-string)
  - OS Command Injection (system + popen)
  - Unsafe List Access (dynamic index)
  - Uninitialized Variable
"""

import os

# ── User authentication module ──────────────────────────────────────
def authenticate(cursor, username, password):
    # SQL Injection: f-string query construction
    cursor.execute(f"SELECT * FROM users WHERE username='{username}' AND password='{password}'")
    rows = cursor.fetchall()
    return len(rows) > 0

# ── Report generation module ────────────────────────────────────────
def generate_report(data, report_type):
    # OS Command Injection: user-controlled argument in os.system
    os.system("generate_report " + report_type)

    # Division by Zero: variable divisor
    total   = sum(data)
    average = total / len(data)

    # Unsafe List Access: dynamic index without bounds check
    first_entry = data[idx]

    return average, first_entry

# ── Scoring module ───────────────────────────────────────────────────
def compute_scores(scores, max_score):
    results = []
    for score in scores:
        # Division by Zero: max_score could be zero
        normalized = score / max_score
        results.append(normalized)

    # Division by Zero: literal zero
    penalty = 100 / 0
    return results, penalty

# ── Admin command runner ─────────────────────────────────────────────
def run_admin_command(cursor, admin_id, shell_cmd):
    # SQL Injection: string concatenation
    cursor.execute("SELECT role FROM admins WHERE id = '" + admin_id + "'")

    # OS Command Injection: os.popen
    output = os.popen("sudo " + shell_cmd)
    return output.read()
