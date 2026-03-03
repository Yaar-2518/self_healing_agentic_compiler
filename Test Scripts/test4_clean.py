"""
Test Sample 4: Clean Code — No Vulnerabilities
Showcases: The compiler correctly identifies safe programs and runs
CFG + DFA verification even when no repairs are needed.
"""

import subprocess

# ── Safe division ────────────────────────────────────────────────────
def calculate_average(total, count):
    if count != 0:
        return total / count
    return 0

# ── Safe list access ─────────────────────────────────────────────────
def get_element(items, index):
    if 0 <= index < len(items):
        return items[index]
    return None

# ── Safe SQL via parameterized query ─────────────────────────────────
def get_user(cursor, username):
    cursor.execute("SELECT * FROM users WHERE name = ?", (username,))
    return cursor.fetchall()

# ── Safe shell command via subprocess ────────────────────────────────
def list_directory(path):
    subprocess.run(["ls", path], shell=False, check=True)

# ── Normal computation ───────────────────────────────────────────────
def compute_stats(data):
    n = len(data)
    if n == 0:
        return 0, 0
    total = sum(data)
    mean  = total / n
    return total, mean
