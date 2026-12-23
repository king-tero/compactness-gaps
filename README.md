# Polynomial compactness gaps for two and three bipartite graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25580551.svg)](https://doi.org/10.5281/zenodo.25580551)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25580551`](https://doi.org/10.5281/zenodo.25580551) · **certXiv:** [certxiv:2612.00178](https://certxiv.org/abs/certxiv:2612.00178) · 23 December 2026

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

The proofs of the asymptotic results are in the paper. The programs check finite instances and arithmetic. There is no proof-assistant formalization.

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
