#!/usr/bin/env python3
"""Exact calculations for the Artin--Hasse paper. Python 3.9+, standard library.

Run without arguments for the tables. Use --json for all digits, modular
coefficients, minimizing vectors, and reduced bases. No file is modified.
"""
import argparse
import json
from fractions import Fraction
from math import factorial

PRIMES = (2, 3, 5, 7)
N = 256
PRECISIONS = (32, 64, 128, 256)
HEIGHTS = (10, 100, 1000, 10000)


def coefficients(p, count):
    """Compute [x^n]E by x E' = E sum x^(p^j), over the rationals."""
    powers, power = [], 1
    while power < count:
        powers.append(power)
        power *= p
    coeff = [Fraction(1)]
    for n in range(1, count):
        coeff.append(sum(coeff[n - q] for q in powers if q <= n) / n)
    assert all(c.denominator % p for c in coeff)
    return coeff


def residue(c, modulus):
    return (c.numerator * pow(c.denominator, -1, modulus)) % modulus


def evaluate(coeff, x, modulus):
    y = 0
    for c in reversed(coeff):
        y = (x * y + c) % modulus
    return y


def digits(x, p, count):
    out = []
    for _ in range(count):
        x, digit = divmod(x, p)
        out.append(str(digit))
    assert x == 0
    return ''.join(out)


def inverse_value(coeff, p):
    """Lift E(lambda) = 1+p, using E'(z) = 1 mod p on p Z_p."""
    x, modulus = 0, p
    for k in range(1, len(coeff)):
        new_modulus = modulus * p
        delta = (1 + p - evaluate(coeff[:k+1], x, new_modulus)) % new_modulus
        assert delta % modulus == 0
        x += delta
        modulus = new_modulus
    assert evaluate(coeff, x, modulus) == 1 + p
    return x


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def height(u):
    return max(abs(u[0]), abs(u[1]))


def minimum(r, m):
    """Minimize max(|a|, |b|) for (a,b) != (0,0), a+b*r = 0 mod m."""
    u, v = (m, 0), (-(r % m), 1)
    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        norm, cross = dot(u, u), dot(u, v)
        if 2 * abs(cross) <= norm:
            break
        q = (2 * cross + norm) // (2 * norm)
        v = (v[0] - q * u[0], v[1] - q * u[1])
    assert abs(u[0] * v[1] - u[1] * v[0]) == m
    assert all((a + b*r) % m == 0 for a, b in (u, v))
    assert 2 * abs(dot(u, v)) <= dot(u, u) <= dot(v, v)
    w = min((u, v, (u[0]+v[0], u[1]+v[1]), (u[0]-v[0], u[1]-v[1])),
            key=height)
    return dict(h=height(w), witness=w, basis=(u, v))


def first_recurrence(seq, p):
    """Least order d fitting every n=d,...,N-1, by modular row reduction."""
    # At fixed length n, existence is monotone in d (append a zero).
    def fits(d):
        pivots = {}
        for n in range(d, len(seq)):
            row = seq[n-d:n][::-1] + [seq[n]]
            for j in range(d):
                if row[j] == 0:
                    continue
                if j not in pivots:
                    inv = pow(row[j], -1, p)
                    pivots[j] = [(inv * x) % p for x in row[j:]]
                    break
                scale = row[j]
                row[j:] = [(x - scale*y) % p for x, y in zip(row[j:], pivots[j])]
            else:
                if row[-1]:
                    return False
        return True
    lo, hi = -1, len(seq)
    while hi - lo > 1:
        d = (lo + hi) // 2
        if fits(d):
            hi = d
        else:
            lo = d
    return hi


def check_functional_identity(p, coeff):
    """Check E(t^p) = E(t)^p exp(-pt) using independent factorial sums."""
    # v_p((-pt)^j/j!) >= j for t in p Z_p, so N terms suffice.
    modulus = p ** len(coeff)
    for t in (p, 2*p, -p):
        ordinary = sum(residue(Fraction((-p*t)**j, factorial(j)), modulus)
                       for j in range(len(coeff))) % modulus
        assert evaluate(coeff, t**p, modulus) == (
            pow(evaluate(coeff, t, modulus), p, modulus) * ordinary) % modulus


def experiment(p):
    modulus = p**N
    coeff = [residue(c, modulus) for c in coefficients(p, N)]
    check_functional_identity(p, coeff)
    y = evaluate(coeff, p, modulus)
    values = {'E(p)': y, 'E(p)^2': y*y % modulus, 'E(2p)': evaluate(coeff, 2*p, modulus)}
    stats = {}
    for name, r in values.items():
        s = digits(r, p, N)
        periods = [d for d in range(1, 65) if s[64+d:] == s[64:-d]]
        stats[name] = dict(residue=r, digits_low_first=s, periods_from_64=periods,
                           bounds={k: minimum(r, p**k) for k in PRECISIONS})
    seq = [a % p for a in coeff]
    lam = inverse_value(coeff, p)
    minima = {k: minimum(lam, p**k) for k in range(N+1)}
    assert all(minima[k]['h'] <= minima[k+1]['h'] for k in range(N))
    assert minima[N]['h'] > max(HEIGHTS)
    constant = max((p**k + data['h']**2 - 1) // data['h']**2
                   for k, data in minima.items() if k < N)
    maxima = {H: max(k for k, data in minima.items() if data['h'] <= H)
              for H in HEIGHTS}
    return dict(values=stats, coefficients_mod_p=seq,
                recurrence_orders={k: first_recurrence(seq[:k], p) for k in PRECISIONS},
                inverse=dict(residue=lam, digits_low_first=digits(lam, p, N),
                             minima=minima, constant=constant, maxima=maxima))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true', help='print all certificates and digits')
    args = parser.parse_args()
    data = {p: experiment(p) for p in PRIMES}
    if args.json:
        print(json.dumps(data, indent=2))
        return
    for p, item in data.items():
        print(f'p = {p}, precisions {PRECISIONS}')
        for name, entry in item['values'].items():
            exponents = [len(str(b['h']))-1 for b in entry['bounds'].values()]
            print(name, entry['digits_low_first'][:24], 'periods', entry['periods_from_64'],
                  'height exponents', exponents)
        print('recurrence orders', item['recurrence_orders'])
        inv = item['inverse']
        print('lambda', inv['digits_low_first'][:24], 'maxima', inv['maxima'],
              'constant', inv['constant'], 'h_N', inv['minima'][N]['h'])


if __name__ == '__main__':
    main()
