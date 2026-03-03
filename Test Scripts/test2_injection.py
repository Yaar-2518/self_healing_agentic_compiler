"""
Test Sample 2: Injection Vulnerabilities
Showcases: SQL injection (string concat + f-string + .format()) + OS command injection
"""

import os

# ── SQL Injection via string concatenation ──────────────────────────
def get_user(cursor, username):
    query = "SELECT * FROM users WHERE name = '" + username + "'"
    cursor.execute(query)
    return cursor.fetchall()

# ── SQL Injection via f-string ──────────────────────────────────────
def delete_record(cursor, record_id):
    cursor.execute(f"DELETE FROM records WHERE id = {record_id}")

# ── SQL Injection via .format() ─────────────────────────────────────
def update_email(cursor, user_id, new_email):
    cursor.execute("UPDATE users SET email='{}' WHERE id={}".format(new_email, user_id))

# ── OS Command Injection via os.system ──────────────────────────────
def list_directory(path):
    os.system("ls " + path)

# ── OS Command Injection via os.popen ───────────────────────────────
def read_file(filename):
    result = os.popen("cat " + filename)
    return result.read()
