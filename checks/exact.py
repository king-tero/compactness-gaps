"""Direct small incidence counts, chart derivatives, and exact exponent checks."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from random import Random


def check(ok):
    if not ok:
        raise ValueError("unexpected control result")


def chart(q):
    check(q in (2, 3, 4, 5, 7))
    rows = list(product(range(q), repeat=3))
    index = {r: i for i, r in enumerate(rows)}
    lines = [set() for _ in rows]
    points = [set() for _ in rows]

    def affine(a, b, t):
        if q != 4:
            return (a + b*t) % q
        val = a ^ (b if t & 1 else 0) ^ (b << 1 if t & 2 else 0)
        return val ^ 7 if val & 4 else val

    for i, (a, b, c) in enumerate(rows):
        for t in range(q):
            j = index[t, affine(a, b, t), affine(b, c, t)]
            lines[i].add(j)
            points[j].add(i)
    check(all(len(row) == q for row in points + lines))
    return lines, points


def count_petals(blocks, dual):
    m = len(dual)
    adj = [set() for _ in dual]
    edge = {}
    for t, row in enumerate(blocks):
        for x, y in combinations(row, 2):
            check((x, y) not in edge)
            adj[x].add(y)
            adj[y].add(x)
            edge[x, y] = edge[y, x] = t
    for x in range(m):
        for y in adj[x]:
            check(adj[x] & adj[y] == blocks[edge[x, y]] - {x, y})

    hist = Counter()
    for y, z in combinations(range(m), 2):
        if z in adj[y]:
            continue
        centres = adj[y] & adj[z]
        for u in centres:
            for link in dual[u] - {edge[u, y], edge[u, z]}:
                core = {u, y, z, m+link, m+edge[u, y], m+edge[u, z]}
                check(len(core) == 6)
                occupied = set(core)
                used_x = set()
                eligible = 0
                for v in centres - {u}:
                    xs = blocks[link] & adj[v]
                    check(len(xs) <= 1)
                    for x in xs:
                        cell = {x, v, m+edge[v, x], m+edge[v, y], m+edge[v, z]}
                        check(len(cell) == 5 and cell.isdisjoint(core))
                        eligible += 1
                        if x not in used_x:
                            check(cell.isdisjoint(occupied))
                            occupied.update(cell)
                            used_x.add(x)
                hist[len(used_x), eligible] += 1
    return hist


def form(x, y):
    return x[0]*y[2] + x[1]*y[3] - x[2]*y[0] - x[3]*y[1]


def basis(rng, p):
    # Products of symplectic transvections in the fixed chart.
    out = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    for _ in range(12):
        z = [rng.randrange(p) for _ in range(4)]
        out = [tuple((a+form(row, z)*b) % p for a, b in zip(row, z)) for row in out]
    for i, r in enumerate(out):
        for j, s in enumerate(out):
            check((form(r, s) - (int(i+2 == j)-int(j+2 == i))) % p == 0)
    return out


def derivatives(p):
    rng = Random(383)
    accepted = full = 0

    def add(x, t, y):
        return tuple((a+t*b) % p for a, b in zip(x, y))

    def wedge(x, y):
        return tuple((x[i]*y[j]-x[j]*y[i]) % p for i, j in combinations(range(4), 2))

    def varies(x, dx):
        return any((b*x[0]-a*dx[0]) % p for a, b in zip(x, dx))

    for _ in range(2500):
        e1, e2, f1, f2 = basis(rng, p)
        t, k = rng.randrange(p), rng.randrange(1, p)
        a, b = add(e1, t, e2), add(f2, -t, f1)
        l, c = add(e2, k, f1), add(a, k, b)
        da, db = e2, tuple(-x % p for x in f1)
        dc = add(da, k, db)
        x, v = wedge(l, c), wedge(a, b)
        dx = wedge(l, dc)
        dv = add(wedge(da, b), 1, wedge(a, db))
        check(form(a, b) % p == 0 and form(l, c) % p == 0)
        fixed = (e2, f1, wedge(e1, e2), wedge(f1, f2), wedge(e2, f1))
        full += int(all(r[0] for r in (*fixed, a, b, l, c, x, v)))
        if p == 2:
            if x[0]:
                check(not varies(x, dx))
                accepted += 1
            continue
        if not all(r[0] for r in [a, b, l, c, x, v]):
            continue
        check(varies(a, da) and varies(b, db) and varies(c, dc))
        check(varies(x, dx) and varies(v, dv))
        accepted += 1
    check(accepted > 0 and ((p in (2, 3) and full == 0) or (p >= 5 and full > 0)))
    return dict(local_tests=accepted, full_chart_trials=full,
                full_chart_edge_maps=7*full, zero_last=accepted if p == 2 else 0)


def main():
    profiles = {}
    for q in [2, 3, 4, 5, 7]:
        lines, points = chart(q)
        lh = count_petals(points, lines)
        ph = count_petals(lines, points)
        check(all(x <= 1 for x, v in ph))
        if q % 2:
            check(all(x == v for x, v in lh))
        else:
            check(all(x <= 1 for x, v in lh))
        profiles[q] = {label: sorted([x, v, count] for (x, v), count in hist.items())
                       for label, hist in (("line_bases", lh), ("point_bases", ph))}
    petals, edges = 25, 5+7*25
    degree = 2*edges-1
    check(degree == 359)
    limit = (21*degree+1)**7 + petals
    loss = 7*(8+petals) - edges - petals
    joint = Fraction(7*4-1, 7*3)
    check(loss == 26 and joint == Fraction(9, 7) and Fraction(4, 3)-joint == Fraction(1, 21))
    print(json.dumps(dict(profiles=profiles, derivatives={p: derivatives(p) for p in (2, 3, 5, 7, 11, 13)},
                          m0=limit, loss_exponent=loss, joint=str(joint)), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
