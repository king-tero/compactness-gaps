"""Finite controls for the templates, the two quadrangle orientations and the powers."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
import json


def check(condition):
    if not condition:
        raise ValueError("unexpected control result")


def templates():
    def block(name, bases, centres, swap=None):
        for i, x in enumerate(bases):
            for j, y in enumerate(centres):
                t = swap if (i, j) == (0, 0) and swap else name + str(i) + str(j)
                yield x, t
                yield y, t

    j = [*block("L", "xyz", "ab"), *block("R", "wyz", "cd"),
         ("x", "join"), ("w", "join")]
    k = [*block("P", "abc", "def", "g"), *block("Q", "hij", "gkl", "d")]
    return {"J": j, "K": k}


def profile(edges):
    graph = {}
    for x, y in edges:
        check(x != y)
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)
    girth = len(graph) + 1
    for start in graph:
        dist = {start: 0}
        parent = {start: None}
        queue = deque([start])
        while queue:
            x = queue.popleft()
            for y in graph[x]:
                if y not in dist:
                    parent[y] = x
                    dist[y] = dist[x] + 1
                    queue.append(y)
                elif y != parent[x]:
                    check((dist[x] - dist[y]) % 2 == 1)
                    girth = min(girth, 1 + dist[x] + dist[y])
        check(len(dist) == len(graph))

        seen = {start}
        queue = [next(v for v in graph if v != start)]
        while queue:
            x = queue.pop()
            if x not in seen:
                seen.add(x)
                queue.extend(graph[x] - seen)
        check(len(seen) == len(graph))

    return dict(order=len(graph), size=sum(map(len, graph.values())) // 2,
                girth=girth, max_degree=max(map(len, graph.values())),
                bipartite=True, two_connected=True)


def quadrangle(q):
    def mul(a, b):
        if q != 4:
            return a*b % q
        c = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return c ^ 7 if c & 4 else c  # x^2+x+1

    def orthogonal(x, y):
        a, b, c, d = (mul(x[i], y[i ^ 1]) for i in range(4))
        return (a ^ b ^ c ^ d) == 0 if q == 4 else (a-b+c-d) % q == 0

    pts = [x for x in product(range(q), repeat=4) if next((i for i in x if i), 0) == 1]
    perp = [{j for j, y in enumerate(pts) if orthogonal(x, y)} for x in pts]
    lines = sorted({tuple(sorted(perp[i] & perp[j]))
                    for i, j in combinations(range(len(pts)), 2) if j in perp[i]})
    m = len(pts)
    check(len(lines) == m == (q+1)*(q*q+1))
    blocks = [set(row) for row in lines] + [set() for _ in pts]
    for i, row in enumerate(lines):
        for j in row:
            blocks[m+j].add(i)
    check(all(len(b) == q+1 for b in blocks))
    return [set(row) for row in lines], [b for b in blocks[m:]]


def analyse(blocks, offset, retain_petals):
    m = len(blocks)
    adj = [set() for _ in blocks]
    colour = {}
    for t, row in enumerate(blocks):
        for a, b in combinations(row, 2):
            check((a, b) not in colour)
            colour[a, b] = colour[b, a] = t
            adj[a].add(b)
            adj[b].add(a)
    for v, row in enumerate(adj):
        for w in row:
            check(adj[v] & adj[w] == blocks[colour[v, w]] - {v, w})

    def copy(trip, centres):
        originals = set(trip) | set(centres)
        sub = {colour[a, c] for a in trip for c in centres}
        check(len(originals) == 3 + len(centres) and len(sub) == 3*len(centres))
        return {a + offset for a in originals} | {t + m - offset for t in sub}

    petals = {}
    census = Counter()
    joins = clean = 0
    for y, z in combinations(range(m), 2):
        if z in adj[y]:
            continue
        extensions = {}
        yz = adj[y] & adj[z]
        for x in range(m):
            if x in (y, z) or x in adj[y] or x in adj[z]:
                continue
            common = yz & adj[x]
            if x < y:
                census[len(common)] += 1
                if retain_petals:
                    for centres in combinations(sorted(common), 3):
                        nodes = copy((x, y, z), centres)
                        for u in centres:
                            for a in (x, y, z):
                                e = (offset+u, m-offset+colour[u, a])
                                petals.setdefault(e, []).append(nodes)
            if len(common) >= 2:
                extensions[x] = common

        masks = {}
        for a in extensions:
            masks[a] = [sum(1 << i for i in copy((a, y, z), centres))
                        for centres in combinations(extensions[a], 2)]
        for a, b in combinations(extensions, 2):
            if b not in adj[a]:
                continue
            joins += 1
            link = colour[a, b] + m - offset
            if any((left | right | 1 << link).bit_count() == 21
                   for left in masks[a] for right in masks[b]):
                clean += 1
    return dict(triad_centres=dict(census), joins=joins, clean_joins=clean), petals


def controls(q):
    lines, points = quadrangle(q)
    p, petals_p = analyse(lines, 0, q == 4)
    l, petals_l = analyse(points, len(lines), q == 4)
    if q % 2 == 0:
        check(p["joins"] == l["joins"] == 0)
    else:
        check(max(l["triad_centres"]) == 2)
        check((l["joins"], l["clean_joins"]) ==
              {3: (12960, 0), 5: (3510000, 1170000)}[q])
    if q == 4:
        check(any(len(c | d) == 28
                  for (x, y), row in petals_p.items() for c in row
                  for d in petals_l.get((y, x), ())))
    return dict(points=p, lines=l, edge_amalgam_control="found" if q == 4 else "not run")


def powers():
    a, h, p, k = (F(i, 23) for i in (8, 18, 11, 15))
    check(3*h == 2+a)
    check(1+a+5-h == 1+3+2*h)
    loss = min(a/2, 2-2*h, 2*p-h)
    check(loss == F(4, 23))
    check((2+p)*F(2, 3)-k == 1 and (2+p-k)/2 < 1)
    joint = max(F(2)/(6+loss), F(4)/(12+1-k))
    check(joint == F(23, 71) and 4-1/joint > F(2, 3))

    gap = F(1, 3)-joint
    check(gap == F(2, 213))
    return dict(joint=str(1+joint), individual="4/3", gap=str(gap))


if __name__ == "__main__":
    stats = {name: profile(edges) for name, edges in templates().items()}
    for name, n, e in (("J", 21, 26), ("K", 28, 35)):
        check(stats[name] == dict(order=n, size=e, girth=8, max_degree=4,
                                  bipartite=True, two_connected=True))
    print(json.dumps(dict(graphs=stats, powers=powers(),
                          controls={q: controls(q) for q in (2, 3, 4, 5)}),
                     indent=2, sort_keys=True))
