#!/usr/bin/env python3
"""
Standalone Zero-Float Exact Rational Verifier for the Two-Sided Quantum Sandwich
of the I_3322 Bell Inequality.

Uses ONLY the Python 3 standard library (json, hashlib, fractions, collections,
pathlib, sys). Performs:
  1. SHA-256 checksum verification against data/SHA256SUMS.
  2. Independent full-Hilbert-space exact rational verification of the lower bound:
     - Builds explicit d x d matrices A_0, A_1, A_2 (with B_x = A_x) over Q,
     - Checks symmetry A_x^T = A_x and involution A_x^2 = I_d identically in Q,
     - Computes exact Rayleigh quotient beta_lo = <psi | I_3322(A, B) | psi> / <psi | psi>.
  3. Independent zero-float non-commutative *-algebra verification of the upper bound:
     - Checks strict positivity of every NC-SOS weight,
     - Expands sum_k d_k S_k^dag S_k from scratch modulo A_i^2 = B_j^2 = 1, [A_i, B_j] = 0,
     - Checks exact integer equality on EVERY reduced word against beta_hi * 1 - I_3322.
"""

from collections import defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys


# Exact symmetric correlation form of the Collins-Gisin I_3322 Bell inequality:
#   I_3322^sym = -1 + (1/4) * (-A0 - A1 - B0 - B1
#                              - A0*B0 - A0*B1 - A0*B2
#                              - A1*B0 - A1*B1 + A1*B2
#                              - A2*B0 + A2*B1)
I3322_SYM_TERMS = [
    ((), Fraction(-1, 1)),
    (((0, 0),), Fraction(-1, 4)),
    (((0, 1),), Fraction(-1, 4)),
    (((1, 0),), Fraction(-1, 4)),
    (((1, 1),), Fraction(-1, 4)),
    (((0, 0), (1, 0)), Fraction(-1, 4)),
    (((0, 0), (1, 1)), Fraction(-1, 4)),
    (((0, 0), (1, 2)), Fraction(-1, 4)),
    (((0, 1), (1, 0)), Fraction(-1, 4)),
    (((0, 1), (1, 1)), Fraction(-1, 4)),
    (((0, 1), (1, 2)), Fraction(1, 4)),
    (((0, 2), (1, 0)), Fraction(-1, 4)),
    (((0, 2), (1, 1)), Fraction(1, 4)),
]


def verify_sha256sums(data_dir: Path) -> None:
    sums_path = data_dir / "SHA256SUMS"
    if not sums_path.exists():
        raise RuntimeError(f"Missing checksum file: {sums_path}")
    checked = 0
    for line in sums_path.read_text(encoding="ascii").splitlines():
        line = line.strip()
        if not line:
            continue
        expected_hash, rel_name = line.split(None, 1)
        target = data_dir / rel_name.strip()
        actual_hash = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual_hash != expected_hash:
            raise RuntimeError(
                f"SHA-256 mismatch for {target.name}: expected {expected_hash}, got {actual_hash}"
            )
        checked += 1
    if checked < 2:
        raise RuntimeError("Expected at least 2 entries in SHA256SUMS")
    print(f"[PASS] SHA-256 verified for {checked} certificate files.")


def parse_word(text: str) -> tuple:
    if text == "1":
        return ()
    out = []
    for tok in text.split("*"):
        if tok.startswith("A"):
            out.append((0, int(tok[1:])))
        elif tok.startswith("B"):
            out.append((1, int(tok[1:])))
        else:
            raise ValueError(f"Unexpected operator token: {tok}")
    return tuple(out)


def reduce_party(seq: list) -> list:
    stack = []
    for x in seq:
        if stack and stack[-1] == x:
            stack.pop()
        else:
            stack.append(x)
    return stack


def mul_word(w1: tuple, w2: tuple) -> tuple:
    a = reduce_party([l for l in w1 if l[0] == 0] + [l for l in w2 if l[0] == 0])
    b = reduce_party([l for l in w1 if l[0] == 1] + [l for l in w2 if l[0] == 1])
    return tuple(a + b)


def adj_word(w: tuple) -> tuple:
    a = list(reversed([l for l in w if l[0] == 0]))
    b = list(reversed([l for l in w if l[0] == 1]))
    return tuple(a + b)


def verify_lower_bound(path: Path) -> Fraction:
    data = json.loads(path.read_text(encoding="ascii"))
    m = int(data["m"])
    d = int(data["hilbert_dim_local"])
    if d != 2 * m + 1:
        raise RuntimeError(f"Dimension mismatch: d={d}, expected {2 * m + 1}")
    blocks = data["pythagorean_blocks"]
    psi_int = [int(x) for x in data["psi_int"]]
    s_end = int(data["s_end"])
    if len(blocks) != m or len(psi_int) != d:
        raise RuntimeError("Invalid block or state length in lower bound witness")

    # Build sparse exact Fraction matrices A_0, A_1, A_2 (and B_x = A_x identically!)
    ops = [[{} for _ in range(d)] for _ in range(3)]
    for j, (p, q, flip) in enumerate(blocks):
        p = int(p)
        q = int(q)
        den = q * q + p * p
        if den <= 0:
            raise RuntimeError(f"Non-positive Pythagorean denominator at block {j}")
        c_num = (p * p - q * q) if flip else (q * q - p * p)
        s_num = (-2 * p * q) if flip else (2 * p * q)
        c = Fraction(c_num, den)
        s = Fraction(s_num, den)
        if c * c + s * s != 1:
            raise RuntimeError(f"Pythagorean identity failed at block {j}")
        i0, i1 = 2 * j, 2 * j + 1
        ops[0][i0][i0] = c
        ops[0][i0][i1] = s
        ops[0][i1][i0] = s
        ops[0][i1][i1] = -c

        ops[1][i0][i0] = c
        ops[1][i0][i1] = -s
        ops[1][i1][i0] = -s
        ops[1][i1][i1] = -c

    ops[0][2 * m][2 * m] = Fraction(s_end, 1)
    ops[1][2 * m][2 * m] = Fraction(s_end, 1)
    ops[2][0][0] = Fraction(1, 1)
    for j in range(m):
        i0, i1 = 2 * j + 1, 2 * j + 2
        ops[2][i0][i1] = Fraction(1, 1)
        ops[2][i1][i0] = Fraction(1, 1)

    # 1. Independently verify A_x^T = A_x and A_x^2 = I_d on EVERY entry in exact Q!
    for x in range(3):
        mat = ops[x]
        for i in range(d):
            for j, vij in mat[i].items():
                if mat[j].get(i, Fraction(0)) != vij:
                    raise RuntimeError(f"Symmetry failed for A_{x}[{i},{j}]")
            row_sq = defaultdict(Fraction)
            for k, vik in mat[i].items():
                for j, vkj in mat[k].items():
                    row_sq[j] += vik * vkj
            for j, val in row_sq.items():
                expected = Fraction(1) if j == i else Fraction(0)
                if val != expected:
                    raise RuntimeError(f"Involution failed for A_{x}^2[{i},{j}] = {val}")

    # 2. Independently evaluate full tensor-product Rayleigh quotient in exact Q:
    #    |psi> = sum_{k=0}^{d-1} psi_int[k] |k, d-1-k>
    denom = sum(v * v for v in psi_int)
    if denom <= 0:
        raise RuntimeError("Zero quantum state vector")
    denom_q = Fraction(denom, 1)

    numer_q = Fraction(0, 1)
    for word, coeff in I3322_SYM_TERMS:
        if len(word) == 0:
            exp_val = denom_q
        elif len(word) == 1 and word[0][0] == 0:
            ax = ops[word[0][1]]
            exp_val = sum(
                Fraction(psi_int[k] * psi_int[k]) * ax[k].get(k, Fraction(0))
                for k in range(d)
            )
        elif len(word) == 1 and word[0][0] == 1:
            by = ops[word[0][1]]
            exp_val = sum(
                Fraction(psi_int[k] * psi_int[k]) * by[d - 1 - k].get(d - 1 - k, Fraction(0))
                for k in range(d)
            )
        elif len(word) == 2:
            ax = ops[word[0][1]]
            by = ops[word[1][1]]
            exp_val = Fraction(0, 1)
            for k in range(d):
                rk = d - 1 - k
                pk = psi_int[k]
                for l, av in ax[k].items():
                    bv = by[rk].get(d - 1 - l, Fraction(0))
                    if bv != 0:
                        exp_val += Fraction(pk * psi_int[l]) * av * bv
        else:
            raise RuntimeError(f"Unexpected word in I_3322: {word}")
        numer_q += coeff * exp_val

    beta_lo = numer_q / denom_q
    claimed = Fraction(int(data["exact_beta_lo_num"]), int(data["exact_beta_lo_den"]))
    if beta_lo != claimed:
        raise RuntimeError(f"Lower bound mismatch: computed {beta_lo}, claimed {claimed}")

    print(
        f"[PASS] Lower bound verified in exact Q (d={d}, B_x=A_x, A_x^T=A_x, A_x^2=I_{d}): "
        f"beta_lo = {format_exact_decimal(beta_lo)}..."
    )
    return beta_lo


def verify_upper_bound(path: Path) -> Fraction:
    data = json.loads(path.read_text(encoding="ascii"))
    words = [parse_word(w) for w in data["basis_words"]]
    adjs = [adj_word(w) for w in words]
    n = len(words)
    shift_bits = int(data["shift_bits"])
    global_pow2 = int(data["global_scale_pow2"])
    if global_pow2 != 3 * shift_bits + 1:
        raise RuntimeError("Unexpected global power-of-2 scale")
    scale = 1 << global_pow2

    # Precompute exact non-commutative word products w_i^dag * w_j
    prod_table = [[mul_word(adjs[i], words[j]) for j in range(n)] for i in range(n)]

    # Accumulate exact integer coefficients at common scale G = 2^(3*shift_bits + 1)
    # Primary square (w_int / D) * (sum (c_i / D) w_i)^dag (...) has scale factor 2 at G = 2 * D^3!
    poly_int = defaultdict(int)

    prim = data["primary_squares"]
    for idx, sq in enumerate(prim):
        w_int = int(sq["w_int"])
        if w_int <= 0:
            raise RuntimeError(f"Non-positive primary weight at index {idx}")
        two_w = 2 * w_int
        terms = sq["terms"]
        m_t = len(terms)
        for a in range(m_t):
            i, ci = terms[a]
            ci = int(ci)
            w_ii = prod_table[i][i]
            poly_int[w_ii] += two_w * ci * ci
            for b in range(a + 1, m_t):
                j, cj = terms[b]
                cj = int(cj)
                coeff = two_w * ci * cj
                poly_int[prod_table[i][j]] += coeff
                poly_int[prod_table[j][i]] += coeff

    dd_squares = data["dd_squares"]
    for idx, (w_str, i, j, sgn) in enumerate(dd_squares):
        w_dd = int(w_str)
        if w_dd <= 0:
            raise RuntimeError(f"Non-positive DD weight at index {idx}")
        i = int(i)
        j = int(j)
        sgn = int(sgn)
        if sgn not in (-1, 1):
            raise RuntimeError(f"Invalid DD sign {sgn} at index {idx}")
        poly_int[prod_table[i][i]] += w_dd
        poly_int[prod_table[j][j]] += w_dd
        poly_int[prod_table[i][j]] += sgn * w_dd
        poly_int[prod_table[j][i]] += sgn * w_dd

    # Build exact expected polynomial G * (beta_hi * 1 - I_3322^sym)
    beta_hi = Fraction(int(data["exact_beta_hi_num"]), int(data["exact_beta_hi_den"]))
    beta_scaled = beta_hi * scale
    if beta_scaled.denominator != 1:
        raise RuntimeError("beta_hi does not scale to an integer at G")

    expected = defaultdict(int)
    expected[()] += beta_scaled.numerator
    for word, coeff in I3322_SYM_TERMS:
        c_scaled = coeff * scale
        if c_scaled.denominator != 1:
            raise RuntimeError("Bell coefficient does not scale to an integer at G")
        expected[word] -= c_scaled.numerator

    # Compare EVERY SINGLE REDUCED WORD identically!
    all_words = set(poly_int.keys()) | set(expected.keys())
    mismatches = 0
    for w in all_words:
        if poly_int.get(w, 0) != expected.get(w, 0):
            mismatches += 1
            if mismatches <= 5:
                print(
                    f"[FAIL] Word {w}: got {poly_int.get(w, 0)}, expected {expected.get(w, 0)}",
                    file=sys.stderr,
                )
    if mismatches > 0:
        raise RuntimeError(f"Exact NC-SOS identity failed on {mismatches} reduced words!")

    print(
        f"[PASS] Upper bound NC-SOS identity verified with ZERO residual across {len(all_words)} reduced words "
        f"({len(prim)} primary + {len(dd_squares)} DD squares, scale=2^{global_pow2}): "
        f"beta_hi = {format_exact_decimal(beta_hi)}..."
    )
    return beta_hi


def format_exact_decimal(q: Fraction, digits: int = 16) -> str:
    scaled = (q.numerator * (10 ** digits)) // q.denominator
    whole, frac = divmod(scaled, 10 ** digits)
    return f"{whole}.{frac:0{digits}d}"


def check_published_interval(strategy: Fraction, upper: Fraction) -> Fraction:
    # Lean uses a decimal lower bound slightly below the witness expectation.
    lower = Fraction(2508753845139523, 10**16)
    if not lower <= strategy < upper < Fraction(2508753845157764, 10**16):
        raise ValueError("Witnesses do not support the published interval")
    if upper - lower >= Fraction(1825, 10**15):
        raise ValueError("Published width bound failed")
    if (int(lower * 10**12), int(upper * 10**12)) != (250875384513, 250875384515):
        raise ValueError("Expected eleven shared decimals and distinct twelfth digits")
    return upper - lower


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    data_dir = repo_root / "data"
    verify_sha256sums(data_dir)
    beta_lo = verify_lower_bound(data_dir / "i3322_lower_strategy.json")
    beta_hi = verify_upper_bound(data_dir / "i3322_upper_nc_sos.json")
    if not (beta_lo < beta_hi):
        raise RuntimeError(f"Invalid sandwich: beta_lo={beta_lo} >= beta_hi={beta_hi}")
    width = check_published_interval(beta_lo, beta_hi)
    print()
    print("=== CERTIFIED EXACT RATIONAL TWO-SIDED QUANTUM SANDWICH FOR I_3322 ===")
    print(f"  beta_lo = {format_exact_decimal(beta_lo, 16)}...  ({beta_lo.numerator.bit_length()}-bit / {beta_lo.denominator.bit_length()}-bit)")
    print(f"  beta_hi = {format_exact_decimal(beta_hi, 16)}...  ({beta_hi.numerator.bit_length()}-bit / {beta_hi.denominator.bit_length()}-bit)")
    print(f"  published width = {format_exact_decimal(width, 24)}... < 1.825e-12")
    print("  common prefix = 0.25087538451 (11 decimal places under truncation)")
    print("ALL ZERO-FLOAT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
