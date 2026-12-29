#!/usr/bin/env python3
"""Independent check of 27 book Ramsey lower bounds R(B_{n-d}, B_n) >= 4n-2d+1 with d = 3 and d = 4. No dependencies.

Reads witness_gapD_nN.txt next to this script. For each one it builds the red/blue coloring of the complete graph on
4n-2d vertices and counts the pages at every edge with bit masks of the full neighborhoods. Exit code 0 if no coloring
has a red B_{n-d} or a blue B_n, 1 otherwise."""
import pathlib
import sys

CASES = [(3, n) for n in (25, 31, 32, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45)] + [(4, n) for n in range(18, 45, 2)]


def read(d, n):
    path = pathlib.Path(__file__).with_name(f"witness_gap{d}_n{n}.txt")
    rows = {}
    for line in path.read_text().splitlines():
        key, *values = line.split()
        if key in rows:
            raise SystemExit(f"INVALID: repeated line {key} in {path.name}")
        rows[key] = [int(v) for v in values]
    m = 2 * n - d
    if list(rows) != ["n", "m", "d", "A", "B"] or (rows["n"], rows["m"], rows["d"]) != ([n], [m], [d]):
        raise SystemExit(f"INVALID: unexpected header in {path.name}")
    a, b = set(rows["A"]), set(rows["B"])
    if not all(0 <= x < m for x in a | b) or len(a) != len(rows["A"]) or len(b) != len(rows["B"]):
        raise SystemExit(f"INVALID: residues out of range or repeated in {path.name}")
    if 0 in a or any((-x) % m not in a for x in a):
        raise SystemExit(f"INVALID: A must omit 0 and satisfy A = -A in {path.name}")
    return m, a, b


def check(d, n):
    m, a, b = read(d, n)
    size = 2 * m  # vertex i of block 1 is i, vertex i of block 2 is m + i

    def red(p, q):
        if p < m and q < m:
            return (q - p) % m in a
        if p >= m and q >= m:
            return (q - p) % m not in a
        return ((q - m - p) if p < m else (p - m - q)) % m in b

    mask = {True: [0] * size, False: [0] * size}
    for p in range(size):
        for q in range(size):
            if p != q:
                mask[red(p, q)][p] |= 1 << q
    count, largest = {True: 0, False: 0}, {True: 0, False: 0}
    for p in range(size):
        for q in range(p + 1, size):
            color = bool(mask[True][p] >> q & 1)
            if color != bool(mask[True][q] >> p & 1):
                raise SystemExit("INVALID: the coloring is not symmetric")
            pages = (mask[color][p] & mask[color][q]).bit_count()
            count[color] += 1
            largest[color] = max(largest[color], pages)
    ok = largest[True] <= n - d - 1 and largest[False] <= n - 1 and sum(count.values()) == size * (size - 1) // 2
    print(f"d={d} n={n} vertices={size} red={count[True]} largest_red_book={largest[True]} "
          f"blue={count[False]} largest_blue_book={largest[False]} "
          + (f"VALID: R(B_{n-d}, B_{n}) >= {size + 1}" if ok else "INVALID"))
    return ok


if __name__ == "__main__":
    sys.exit(0 if all([check(d, n) for d, n in CASES]) else 1)
