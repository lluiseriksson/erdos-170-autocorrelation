#!/usr/bin/env python3
"""Exact arbitrary-precision integer verification of the ν = 2000, Q = 10^8
asymmetric single-atom autocorrelation certificate for Erdős Problem #170.

Verifies:
1. All 4,000 exact integer inequalities:
     ν * (∑_{a=0}^{ν-1} B[a] * B[a + i + e] + L_INT * B[i]) >= Q^2
   for every i ∈ {0, ..., 1999} and e ∈ {0, 1}.
2. Exact rational mass |b| = 156122248 / 10^8 and
     |b|^2 = 24374156320573504 / 10^16 = 2.4374156320573504 < 39 / 16 = 2.4375.
"""
import json
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

CERT_PATH = Path(__file__).resolve().parent.parent / "data" / "cert_autocorr_nu2000.json"


def main() -> None:
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    nu = int(data["nu"])
    q = int(data["Q"])
    z0 = int(data["z0"])
    l_int = int(data["L_int"])
    b_all = [int(x) for x in data["B_int"]]
    assert nu == 2000 and q == 10**8 and z0 == 320 and len(b_all) == nu
    assert all(x == 0 for x in b_all[:z0])
    b_nz = b_all[z0:]
    assert all(x >= 0 for x in b_all)

    target = q * q
    min_lhs = None
    for i in range(nu):
        for e in (0, 1):
            k = i + e
            conv = sum(b_all[a] * b_all[a + k] for a in range(nu - k))
            lhs = nu * (conv + l_int * b_all[i])
            if lhs < target:
                raise AssertionError(f"Certificate failed at i={i}, e={e}: {lhs} < {target}")
            if min_lhs is None or lhs < min_lhs:
                min_lhs = lhs

    total_mass = l_int + sum(b_all)
    mass_frac = Fraction(total_mass, q)
    mass_sq = mass_frac * mass_frac
    assert total_mass == 156_122_248
    assert mass_sq == Fraction(24_374_156_320_573_504, 10**16)
    assert mass_sq < Fraction(39, 16)

    print(f"Verified all {2 * nu} exact integer autocorrelation inequalities!")
    print(f"  nu         = {nu}, Q = {q}, z0 = {z0}, L_INT = {l_int}")
    print(f"  sum(B_nz)  = {sum(b_nz)}, total_mass = {total_mass}")
    print(f"  min(LHS)   = {min_lhs} >= Q^2 = {target} (margin = +{min_lhs - target})")
    exact_dec = Decimal(total_mass * total_mass) / Decimal(q * q)
    print(f"  |b|^2      = {total_mass * total_mass}/{q * q} = {mass_sq.numerator}/{mass_sq.denominator} = {exact_dec:.16f} < 39/16 = 2.4375")


if __name__ == "__main__":
    main()
