# Infinite-Family Refutation and Cubic Divergence for the Distance Laplacian Analog of Brouwer's Conjecture

[![CI](https://github.com/ivan-fr/distance-laplacian-brouwer-refutation/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/distance-laplacian-brouwer-refutation/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24984395.svg)](https://doi.org/10.5281/zenodo.24984395)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Archive & Preprint:** Zenodo [`10.5281/zenodo.24984395`](https://zenodo.org/records/24984395) (Concept DOI [`10.5281/zenodo.24984394`](https://doi.org/10.5281/zenodo.24984394)) | [paper/main.pdf](paper/main.pdf)  
**Acknowledgments:** Google Gemini Neon

## Overview

Zhou, Wang, and Chai (*Computational and Applied Mathematics*, 44, Art. 138, 2025) proposed the **distance Laplacian analog of Brouwer's conjecture**, asserting that for every connected simple graph $G$ of order $n$ with Wiener index $W(G)$ and distance Laplacian eigenvalues $\partial_1^L(G) \ge \partial_2^L(G) \ge \dots \ge \partial_n^L(G) = 0$ of $D^L(G) = \operatorname{diag}(\mathrm{Tr}_G) - D(G)$:

$$\sum_{i=1}^{r} \partial_i^L(G) \le W(G) + \binom{r+2}{3}, \qquad 1 \le r \le n - 1.$$

Prior partial results established this inequality for diameter-2 graphs outside the two small stars $K_{1,3}$ ($r=2$) and $K_{1,4}$ ($r=3$), for bounded-diameter graphs with $n \ge \lceil \frac{4}{9}(D+1)^3 \rceil$ (Huang, *AIMS Mathematics*, 2026), and for diameter-3 graphs with $n \ge 95$ (Mushtaq, Pirzada, and Khan, 2026).

This repository provides a **complete, pure-kernel Lean 4.36.0 refutation** proving that the conjecture fails across every order $n \ge 4$ with **cubic divergence $\Omega(n^3)$** across multiple infinite graph families — and simultaneously refutes the identical upper bound for the **distance signless Laplacian** $D^Q(G) = \operatorname{diag}(\mathrm{Tr}_G) + D(G)$ on non-path trees and unicyclic non-trees:

1. **All Path Graphs $P_n$ ($n \ge 4$):** strictly violated for every $n \ge 4$, with $\sum_{i=1}^{2\lfloor n/3 \rfloor} \lambda_i(M(P_n)) - W(P_n) - \binom{2\lfloor n/3 \rfloor + 2}{3} \ge \frac{5 n^3 - 72 n^2}{162}$ for all $n \ge 9$ ($M \in \{D^L, D^Q\}$).
2. **All Non-Path Broom Trees $B_n$ ($n \ge 5$):** connected trees containing a degree-3 vertex, strictly violating the conjecture for every $n \ge 5$, with excess $\ge \frac{5 n^3 - 96 n^2}{162}$ for all $n \ge 10$ ($M \in \{D^L, D^Q\}$).
3. **All Unicyclic Lollipop Graphs $L_n = L(K_3, P_{n-3})$ ($n \ge 6$):** connected graphs containing a triangle $K_3$ (neither paths nor trees), strictly violating the conjecture for every $n \ge 6$, with excess $\ge \frac{5 n^3 - 108 n^2}{162}$ for all $n \ge 12$ ($M \in \{D^L, D^Q\}$).
4. **Diameter-3 Non-Path Tree $DS(2,2)$ ($n = 6, r = 3$):** explicit integer orthogonal Rayleigh witness showing $\sum_{i=1}^3 \partial_i^L(DS(2,2)) \ge 41 > 39 = W(DS(2,2)) + \binom{5}{3}$.

## Why the Proof Works in Three Lines

By the **Ky Fan / Schur–Horn trace inequality**, for **any** real symmetric matrix $M \in \mathbb{R}^{n \times n}$ with diagonal equal to the vertex transmissions $\mathrm{Tr}_G(v)$ (hence simultaneously for both $D^L(G)$ and $D^Q(G)$!) and any $r$-element subset $S \subseteq V(G)$:

$$\sum_{i=1}^{r} \lambda_i(M) \ge \sum_{v \in S} \mathrm{Tr}_G(v).$$

On $P_n$, $B_n$, and $L_n$, picking the $r = 2\lfloor n/3 \rfloor$ outermost vertices yields a diagonal sum growing like $\frac{20}{81} n^3$, whereas $W(G) + \binom{r+2}{3}$ grows only like $\frac{35}{162} n^3$, producing a universal cubic gap of $+\frac{5}{162} n^3 - O(n^2)$. All remaining small orders ($P_4$--$P_8$, $DS(2,2)$, $B_5$--$B_9$, $L_6$--$L_9$, plus $B_6$ and $L_6$ for $D^Q$) are closed by exact pairwise-orthogonal integer vectors via Ky Fan's Rayleigh-sum bound (zero floating point, zero square roots).

## Repository Layout

- `lean/DistLapBrouwer/KyFan.lean`: Pure-kernel proof of Ky Fan's orthonormal, orthogonal Rayleigh-quotient, and Schur–Horn diagonal trace lower bounds from Mathlib's Hermitian spectral theorem, plus `SimpleGraph.dist`-based definitions of $\mathrm{Tr}_G$, $W(G)$, $D^L(G)$, and $D^Q(G)$.
- `lean/DistLapBrouwer/GraphDistances.lean`: Exact shortest-path distance proofs (`dist_eq_of_lipschitz_and_step`), connectivity, non-path/triangle witnesses, transmissions, and Wiener indices for $P_n$, $B_n$, $L_n$, and $DS(2,2)$.
- `lean/DistLapBrouwer/AsymptoticRefutation.lean`: Universal infinite-family cubic refutations for $P_n$ ($n \ge 9$), $B_n$ ($n \ge 10$), and $L_n$ ($n \ge 10$) covering both $D^L$ and $D^Q$.
- `lean/DistLapBrouwer/SmallCases.lean`: Exact integer/rational Ky Fan certificates for all 17 small boundary cases.
- `lean/DistLapBrouwer/MainTheorems.lean`: Six packaged master theorems.
- `lean/CheckAxioms.lean`: Strict `#print axioms` audit (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`).
- `verifier/verify_refutation.py`: Standalone read-only Python verifier checking exact `Fraction` Rayleigh sums, Schur–Horn diagonal bounds up to $n = 200$, and 100-digit `mpmath` eigenvalues.
- `paper/main.tex` / `paper/main.pdf`: Self-contained preprint (pure 7-bit ASCII LaTeX, compiled with Tectonic).
