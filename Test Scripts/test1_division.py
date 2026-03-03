"""
Test Sample 1: Division by Zero Vulnerabilities
Showcases: literal zero division + variable divisor guarding
"""

def calculate_average(total, count):
    # VULNERABILITY: 'count' could be zero — no guard
    return total / count

def get_percentage(part, whole):
    # VULNERABILITY: 'whole' could be zero
    percent = (part / whole) * 100
    return percent

def safe_divide(a, b):
    # VULNERABILITY: literal zero divisor
    result = a / 0
    return result

def compute_ratio(numerator, denominator):
    # VULNERABILITY: variable divisor with modulo
    remainder = numerator % denominator
    quotient  = numerator / denominator
    return quotient, remainder
