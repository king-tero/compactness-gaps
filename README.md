# Polynomial compactness gaps for two and three bipartite graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25580551.svg)](https://doi.org/10.5281/zenodo.25580551)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25580551`](https://doi.org/10.5281/zenodo.25580551) · **certXiv:** [certxiv:2612.00178](https://certxiv.org/abs/certxiv:2612.00178) · **Hexagon:** [hexagon:2612.06824](https://hexagonmath.org/abs/hexagon:2612.06824) · 23 December 2026

[Read the paper](compactness.pdf) · [LaTeX source](compactness.tex) · [Cite this work](CITATION.cff) · [Repository](https://github.com/king-tero/compactness-gaps)

The graphs $J$ and $K$ have 21 and 28 vertices. Each has extremal number of order $n^{4/3}$. Forbidding both gives an upper bound of $O(n^{94/71})$. Figure 1 shows how they fit together. The sharp exponent for this pair is open.

For the different family $\{C_6,K,H_m\}$ the joint order is $\Theta_m(n^{9/7})$ for every fixed $m\ge 7540^7+25$. The smallest individual order is $\Theta(n^{4/3})$. The gap in exponents is exactly $1/21$. The joint upper bound holds already for fixed $m\ge 2$. The argument leaves open the individual upper exponent of $H_m$ and whether the family still has joint exponent $9/7$ after dropping $C_6$.

## Reproduce the finite checks

Run these commands in the repository root on Linux with Python 3.10 or newer. The checks use only the standard library.

```sh
sha256sum --strict -c SHA256SUMS
python3 -B verify.py
```

The driver compares each program's output with the corresponding JSON file in [checks](checks/). The expected summary is in [verify.log](verify.log). Running `python3 -BO verify.py` repeats the tests with Python optimizations enabled.

- `pair.py` constructs the small graphs, checks their graph parameters, tests both orientations of small quadrangles and verifies the exponent arithmetic.
- `exact.py` counts petals in small affine charts and checks selected derivative computations and exponent identities. The full seven-edge calculation on prime fields starts at order five.

The written proofs of the asymptotic results are in [compactness.pdf](compactness.pdf) (unchanged from v1). The Python programs check finite instances and arithmetic; in addition, the [lean](lean/) directory contains a complete, self-contained Lean 4 (`v4.34.1`) / Mathlib formalization (`TCB-0`).

## Verify the Lean 4 formalization (`TCB-0`)

The [lean](lean/) project (15,420 lines across `Compactness.lean`, `Checks.lean`, and `Compactness/{Defs,Graphs,PairUpper,Geom,Poly,Thinning,Main}.lean`) is checked with `Lean 4 (v4.34.1)` and Mathlib `v4.34.1` (`autoImplicit = false`, `warningAsError = true`, no `sorry`, no custom axioms beyond `[propext, Classical.choice, Quot.sound]`, no `native_decide`, no `MeasureTheory`, and zero unformalized external theorems).

- **Theorem 1 (`Compactness.theorem_pair`):** `ex(n, J) = Θ(n^{4/3})`, `ex(n, K) = Θ(n^{4/3})`, `ex(n, {J, K}) = O(n^{94/71})`, plus exact vertex/edge counts (`21/26` and `28/35`), bipartiteness, vertex 2-connectivity, exact girth 8, and exact maximum degree 4 (with inline Jiang–Seiver/CJL almost-regularization, Ramsey `R(8, 3)`, max-cut, and even/odd symplectic quadrangles `W(2^k)`, `W(3^k)`).
- **Lemma 3 (`Compactness.lemma_interpolation`):** multivariate jet interpolation of values and first partial derivatives at `s` distinct points in `k^r` by a polynomial of total degree at most `2s - 1`, over any field `k`.
- **Lemma 4 (`Compactness.lemma_nonsingular`):** at most `(D + 1)^r` nonsingular common zeros for `r` polynomials of degree at most `D` in `r` variables over any field `k` of arbitrary characteristic (via recursive formal power-series lifting and `FractionRing`).
- **Theorem 2 (`Compactness.theorem_triple`):** `ex(n, {C_6, K, H_m}) = O_m(n^{9/7})` for all `m ≥ 2`, `ex(n, {C_6, K, H_m}) = Θ_m(n^{9/7})` for all `m ≥ m_0 = 7540^7 + 25`, and `min(ex(n, C_6), ex(n, K), ex(n, H_m)) = Θ(n^{4/3})`, including an inline self-contained bipartite girth-8 extraction retaining at least `1/4` of edges in `C_6`-free graphs (`Compactness.girth8_of_C6_free`), exact Plücker edge encoding in `k^{70}`, Cramer-rule degree bounds, and polynomial thinning of the affine chart of `W(p^7)` over `ZMod p` (via Bertrand's postulate). Structural properties of `H_m` (`6 + 5m` vertices, `5 + 7m` edges, bipartite, 2-connected, exact girth 8) are proved in `Compactness.graphH_props`.
- **Definitional, signature, and axiom guards:** [lean/Checks.lean](lean/Checks.lean) is listed in `defaultTargets` and verifies 11 definitional unfolding identities (`rfl`), exact top-level signatures, and `#print axioms` for 16 exported theorems.

```sh
cd lean
lake exe cache get
lake build
lake env leanchecker --fresh Compactness
```

## Build the paper

Use pdfLaTeX with the standard TeX Live packages for English, Latin Modern, AMS mathematics, microtype and hyperref. The diagram is drawn with TikZ. A separate output directory keeps the original PDF available for comparison.

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build compactness.tex || exit 1
done
```

The bibliography is included in the source. A different TeX distribution can change the PDF bytes.

## Authorship and license

AI assisted with mathematical exploration, literature checks, programming and exposition. The author is responsible for the results and presentation.

The repository is distributed under the [Apache License 2.0](LICENSE).
