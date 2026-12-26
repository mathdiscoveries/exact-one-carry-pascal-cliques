#!/usr/bin/env python3
"""Independent exact computation for exact-1 prime-power divisibility cliques."""

# Standard Library
from itertools import combinations
import math
import sys

# First Party
from ouropen_emit import Emitter


def is_exact_one_dvd(p: int, m: int) -> bool:
    return m % p == 0 and m % (p * p) != 0


def is_clique(p: int, k: int, subset: list[int]) -> bool:
    limit = p ** k
    if any(a < 0 or a >= limit for a in subset):
        return False
    return all(
        is_exact_one_dvd(p, math.comb(a + b, a))
        for a, b in combinations(subset, 2)
    )


def top_digit_family(p: int, k: int) -> list[int]:
    h = (p - 1) // 2
    hi_base = p ** (k - 1)
    low_tails = [0]
    for _ in range(k - 1):
        low_tails = [r * p + d for r in low_tails for d in range(h + 1)]
    out = [h * hi_base]
    for d in range(h + 1, p):
        for r in low_tails:
            out.append(d * hi_base + r)
    return sorted(out)


def formula_bound(p: int, k: int) -> int:
    return ((p - 1) // 2) * (((p + 1) // 2) ** (k - 1)) + 1


def max_clique_size_exact(p: int, k: int) -> int:
    n = p ** k
    adj = [0] * n
    for a in range(n):
        for b in range(a + 1, n):
            if is_exact_one_dvd(p, math.comb(a + b, a)):
                adj[a] |= 1 << b
                adj[b] |= 1 << a
    best = 0

    def bk(r_size: int, p_mask: int, x_mask: int) -> None:
        nonlocal best
        if p_mask == 0 and x_mask == 0:
            if r_size > best:
                best = r_size
            return
        if r_size + p_mask.bit_count() <= best:
            return
        ux = p_mask | x_mask
        pivot = (ux & -ux).bit_length() - 1
        cand = p_mask & ~adj[pivot]
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            bk(r_size + 1, p_mask & adj[v], x_mask & adj[v])
            p_mask &= ~lsb
            x_mask |= lsb
            cand &= ~lsb

    bk(0, (1 << n) - 1, 0)
    return best


def main(argv: list[str] | None = None) -> None:
    args = sys.argv[1:] if argv is None else argv
    out_path = None
    i = 0
    while i < len(args):
        tok = args[i]
        if tok in ('-h', '--help'):
            print('usage: compute.py [-h] [-o OUT]')
            return
        if tok in ('-o', '--out') and i + 1 < len(args):
            out_path = args[i + 1]
            i += 2
            continue
        if tok.startswith('--out='):
            out_path = tok.split('=', 1)[1]
            i += 1
            continue
        raise SystemExit(f'unrecognized argument: {tok}')
    e = Emitter(out_path=out_path)

    sharp_pairs = [
        (3, 1),
        (3, 2),
        (3, 3),
        (3, 4),
        (3, 5),
        (5, 1),
        (5, 2),
        (5, 3),
        (7, 1),
        (7, 2),
        (11, 1),
        (11, 2),
    ]
    all_sharp_ok = True
    for p, k in sharp_pairs:
        fam = top_digit_family(p, k)
        if len(fam) != formula_bound(p, k) or not is_clique(p, k, fam):
            all_sharp_ok = False
    e.check('top_digit_family_sharpness', all_sharp_ok)

    exact_3_1 = max_clique_size_exact(3, 1)
    exact_3_2 = max_clique_size_exact(3, 2)
    exact_3_3 = max_clique_size_exact(3, 3)
    exact_3_4 = max_clique_size_exact(3, 4)
    exact_3_5 = max_clique_size_exact(3, 5)
    exact_5_1 = max_clique_size_exact(5, 1)
    exact_5_2 = max_clique_size_exact(5, 2)
    exact_5_3 = max_clique_size_exact(5, 3)
    exact_7_1 = max_clique_size_exact(7, 1)
    exact_7_2 = max_clique_size_exact(7, 2)
    exact_11_1 = max_clique_size_exact(11, 1)
    exact_11_2 = max_clique_size_exact(11, 2)
    e.check(
        'exact_bk_maxima_p3',
        (exact_3_1, exact_3_2, exact_3_3, exact_3_4, exact_3_5) == (2, 3, 5, 9, 17),
    )
    e.check(
        'exact_bk_maxima_higher_primes',
        (exact_5_1, exact_5_2, exact_5_3, exact_7_1, exact_7_2, exact_11_1, exact_11_2)
        == (3, 7, 19, 4, 13, 6, 31),
    )

    mixed_3_3 = [10, 11, 14, 18, 21]
    mixed_below_18 = sum(1 for x in mixed_3_3 if x < 18)
    e.check(
        'mixed_extremizer_p3_k3',
        len(mixed_3_3) == 5 and is_clique(3, 3, mixed_3_3) and mixed_below_18 == 3,
    )

    even_p2 = [4, 5, 6]
    e.check(
        'even_prime_p2_k3_exceeds',
        is_clique(2, 3, even_p2) and formula_bound(2, 3) == 1 and len(even_p2) == 3,
    )

    comp_m9 = [4, 5, 6, 7, 8]
    e.check(
        'composite_m9_k1_fails',
        (not is_clique(9, 1, comp_m9)) and math.comb(4 + 6, 4) == 210 and (210 % 9 == 3),
    )

    e.emit('compared_theorems', 5, note='Compared pure-kernel Lean 4 theorems in ExactOneCarryPascalClique')
    e.emit('sharpness_instances_checked', len(sharp_pairs), note='Explicit (p, k) sharpness pairs verified')
    e.emit('exact_max_3_1', exact_3_1, note='Exact max exact-1 Pascal clique size for (p, k) = (3, 1)')
    e.emit('exact_max_3_2', exact_3_2, note='Exact max exact-1 Pascal clique size for (p, k) = (3, 2)')
    e.emit('exact_max_3_3', exact_3_3, note='Exact max exact-1 Pascal clique size for (p, k) = (3, 3)')
    e.emit('exact_max_3_4', exact_3_4, note='Exact max exact-1 Pascal clique size for (p, k) = (3, 4)')
    e.emit('exact_max_5_2', exact_5_2, note='Exact max exact-1 Pascal clique size for (p, k) = (5, 2)')
    e.emit('exact_max_5_3', exact_5_3, note='Exact max exact-1 Pascal clique size for (p, k) = (5, 3)')
    e.emit('exact_max_7_2', exact_7_2, note='Exact max exact-1 Pascal clique size for (p, k) = (7, 2)')
    e.emit('exact_max_11_2', exact_11_2, note='Exact max exact-1 Pascal clique size for (p, k) = (11, 2)')
    e.emit('mixed_extremizer_size', len(mixed_3_3), note='Cardinality of non-top-carry mixed extremizer at (3, 3)')
    e.emit('mixed_extremizer_below_18', mixed_below_18, note='Count of elements < 18 in {10, 11, 14, 18, 21}')
    e.emit('even_prime_witness_size', len(even_p2), note='Cardinality of even-prime counterexample {4, 5, 6} at (2, 3)')
    even_real_val = ((2 - 1) / 2) * (((2 + 1) / 2) ** (3 - 1)) + 1
    e.emit('even_prime_nat_formula', formula_bound(2, 3), note='Nat evaluation of odd-prime formula at (2, 3)')
    e.emit('even_prime_real_formula', even_real_val, note='Real-valued formula evaluation at (2, 3): (1/2)*(3/2)^2 + 1')
    e.emit('composite_m9_witness_size', len(comp_m9), note='Cardinality of failing composite-modulus set {4, 5, 6, 7, 8}')
    e.save()


if __name__ == '__main__':
    main()
