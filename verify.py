#!/usr/bin/env python3
"""Independently check certificates.json with the Python 3.9+ standard library."""
import json
from fractions import Fraction
from math import factorial
from pathlib import Path

N = 256
PRECISIONS = (32, 64, 128, 256)


def by_product(p):
    """Truncate the product of exp(x^q/q) for q = 1, p, p^2, ..."""
    a = [Fraction(1, factorial(i)) for i in range(N)]
    q = p
    while q < N:
        term = Fraction(1)
        updated = a.copy()
        for k in range(1, (N - 1) // q + 1):
            term /= q * k
            for i in range(N - q*k):
                updated[i+q*k] += a[i] * term
        a = updated
        q *= p
    modulus = p**N
    return [t.numerator * pow(t.denominator, -1, modulus) % modulus for t in a]


def recurrence_orders(seq, p):
    """Berlekamp--Massey, independently of elimination in experiments.py."""
    c = [1] + [0]*N
    backup = c.copy()
    order, shift, scale = 0, 1, 1
    out = {}
    for n in range(N):
        discrepancy = sum(c[j]*seq[n-j] for j in range(order+1)) % p
        if discrepancy:
            old = c.copy()
            factor = discrepancy * pow(scale, -1, p) % p
            for j in range(shift, len(c)):
                c[j] = (c[j] - factor * backup[j-shift]) % p
            if 2*order <= n:
                order, backup = n+1-order, old
                scale, shift = discrepancy, 0
        shift += 1
        if n+1 in PRECISIONS:
            out[str(n+1)] = order
            assert all(sum(c[j]*seq[t-j] for j in range(order+1)) % p == 0
                       for t in range(order, n+1))
            r = (n+1) // p
            assert order >= r - (r-1)//p
    return out


def check_basis(r, m, cert):
    (a, b), (c, d) = cert['basis']
    assert abs(a*d-b*c) == m
    assert 2*abs(a*c+b*d) <= a*a+b*b <= c*c+d*d
    for x, y in cert['basis'] + [cert['witness']]:
        assert (x+y*r) % m == 0
    assert cert['h'] == max(map(abs, cert['witness']))
    assert cert['h'] == min(max(abs(i*a+j*c), abs(i*b+j*d))
                            for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j)


def exists_pair(h, r, m):
    # For fixed 1 <= b <= h, choose the closest representative of -b*r.
    # Negating the pair covers negative b. The b=0 case needs m <= h.
    return m <= h or any(min(b*r % m, -b*r % m) <= h for b in range(1, h+1))


def verify(p, data):
    a = by_product(p)
    modulus = p**N

    def value(t):
        return sum(c * pow(t, i, modulus) for i, c in enumerate(a)) % modulus

    seq = [c % p for c in a]
    assert seq == data['coefficients_mod_p']
    assert recurrence_orders(seq, p) == data['recurrence_orders']
    expected = {'E(p)': value(p), 'E(p)^2': value(p)**2 % modulus, 'E(2p)': value(2*p)}
    for name, r in expected.items():
        entry = data['values'][name]
        s = entry['digits_low_first']
        assert len(s) == N and entry['residue'] == r == int(s[::-1], p)
        assert all(any(s[i] != s[i+d] for i in range(64, N-d)) for d in range(1, 65))
        assert entry['periods_from_64'] == []
        for k in PRECISIONS:
            check_basis(r, p**k, entry['bounds'][str(k)])
        assert entry['bounds'][str(N)]['h'] >= 10**38
    inv = data['inverse']
    r = inv['residue']
    assert len(inv['digits_low_first']) == N and r == int(inv['digits_low_first'][::-1], p)
    assert 0 <= r < modulus and r % p == 0 and value(r) == 1+p
    for k in range(N+1):
        check_basis(r, p**k, inv['minima'][str(k)])
    assert inv['minima'][str(N)]['h'] >= 10**38
    best = max(Fraction(p**k, inv['minima'][str(k)]['h']**2) for k in range(N))
    assert inv['constant'] - 1 < best <= inv['constant']
    for bound in (10, 100, 1000, 10000):
        k = inv['maxima'][str(bound)]
        assert exists_pair(bound, r, p**k)
        assert not exists_pair(bound, r, p**(k+1))
    if p == 2:
        assert (8926 + 9111*r) % 2**28 == 2**27
        assert expected['E(p)'] % 2**32 == 358614967


def check_lean_inputs(data):
    """Match the actual numbers in the Lean declarations to the checked JSON."""
    src = Path(__file__).with_name("Lean") / "ArtinHasse" / "Certificates.lean"
    text = " ".join(src.read_text(encoding="utf-8").split())
    names = {"ep": "E(p)", "square": "E(p)^2", "double": "E(2p)"}
    for prime, row in data.items():
        records = {label: row["values"][key] for label, key in names.items()}
        records["inverse"] = row["inverse"]
        for label, record in records.items():
            kind = "minima" if label == "inverse" else "bounds"
            (a, b), (c, d) = record[kind]["256"]["basis"]
            r = record["residue"]
            declaration = (f"theorem {label}_{prime} : Excludes ({prime}^256) {r} "
                           f"(10^38) := certify ({a}) ({b}) ({c}) ({d}) (by decide +kernel)")
            assert text.count(declaration) == 1, (label, prime)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use Python without -O so that checks are enabled.')
    data = json.loads(Path(__file__).with_name('certificates.json').read_text())
    for prime in (2, 3, 5, 7):
        verify(prime, data[str(prime)])
        print(f'Passed for p = {prime}')
    check_lean_inputs(data)
    print("Matched all 16 integer certificates to the Lean declarations.")
