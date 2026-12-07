#!/usr/bin/env python3
# SPDX-License-Identifier: CC-BY-SA-4.0
"""Finite audit of the PARI/GP row generator in MathOverflow question 504279.

Uses integer arithmetic only; does not prove the unbounded algorithm.
The original algorithm is by MathOverflow user140242:
https://mathoverflow.net/questions/504279 (CC BY-SA 4.0).
This Python adaptation separates generation from direct-orbit checks.
"""
import argparse


def valuation_two(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def rows(max_m):
    residuals, e = [1], 2
    for m in range(1, max_m + 1):
        if m > 1:
            previous_m = m - 1
            increment = 1 if 3**m < 2 ** (e + 1) else 2
            updated = []
            for residual in residuals:
                tail, work = e, residual
                for j in range(1, previous_m):
                    work -= 3 ** (previous_m - j)
                    gap = valuation_two(work)
                    work //= 2**gap
                    tail -= gap
                updated.extend(
                    3 * residual + 2 ** (e - tail + j)
                    for j in range(1, tail)
                )
            residuals, e = updated, e + increment
        modulus = 2**e
        classes = sorted((-r * pow(3**m, -1, modulus)) % modulus for r in residuals)
        assert len(classes) == len(set(classes)), (m, "duplicate class")
        assert e == (3**m).bit_length(), (m, "wrong exponent")
        yield m, e, classes


def first_drop(n, limit):
    """Standard Collatz map, counting odd transitions separately."""
    value, odds = n, 0
    for step in range(1, limit + 1):
        if value % 2:
            odds += 1
            value = 3 * value + 1
        else:
            value //= 2
        if value < n:
            return step, odds
    return None


def check(max_m, exhaustive_m):
    for m, e, classes in rows(max_m):
        expected = e + m, m
        # Check each least eligible seed and its next two translates.
        for residue in classes:
            seeds = [residue + t * 2**e for t in range(3)]
            if residue <= 1:
                seeds.append(residue + 3 * 2**e)
            for n in seeds:
                if n >= 2:
                    assert first_drop(n, e + m) == expected, (m, n, "wrong drop")
        if m <= exhaustive_m:
            # Independent enumeration of every class, including the class of 1:
            # use its next positive representative to exclude the trivial cycle.
            oracle = {
                residue for residue in range(2**e)
                if first_drop(residue if residue >= 2 else residue + 2**e, e + m)
                == expected
            }
            assert set(classes) == oracle, (m, "incomplete or spurious row")
        print(f"m={m:2} e={e:2} classes={len(classes):5} "
              f"seed_checks=passed exhaustive={'passed' if m <= exhaustive_m else 'not run'}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m", type=int, default=13)
    parser.add_argument("--exhaustive-m", type=int, default=9)
    args = parser.parse_args()
    if not 1 <= args.exhaustive_m <= args.max_m:
        parser.error("require 1 <= exhaustive-m <= max-m")
    check(args.max_m, args.exhaustive_m)
