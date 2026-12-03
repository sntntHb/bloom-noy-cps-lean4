# Complete NOY–CPS Reduction and Separation Map for Bloom Filters (`ARXC-30061`)

[![Verify Lean 4](https://github.com/sntntHb/bloom-noy-cps-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/bloom-noy-cps-lean4/actions/workflows/verify.yml)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770661.svg)](https://doi.org/10.5281/zenodo.24770661)
[![Version DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770662.svg)](https://doi.org/10.5281/zenodo.24770662)
[![unsolved-science PR #4129](https://img.shields.io/badge/unsolved--science-PR%20%234129-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4129)

This repository resolves Open Problem `prob:cps-naor-unification` from Hayder Tirmazi (*Adversarially Robust Bloom Filters: Privacy, Reductions, and Open Problems*, [arXiv:2501.15751v4](https://arxiv.org/abs/2501.15751v4), TCC 2025) on static Bloom filters by establishing the complete directional map of reductions and separations between the **Naor–Oved–Yogev (NOY)** model (AB-test and BP-test) and the **Clayton–Patton–Shrimpton (CPS)** model (`CPSTest`), formalized in pure Lean 4 (`v4.36.0`) core and verified over exact rationals in Python.

> **Relation to prior work:** Naor–Oved TCC 2022 Thm. 4.8 separated AB-test from count thresholds, Lotan–Naor 2025 separated monotone-test from BP-test, and PR `#1325` by `unbowedgod` on `unsolved-science` separated exact binomial-tail CPS from AB-test via a one-probe $\varepsilon + \varepsilon^2$ gap. Here we prove the full 4-theorem map including the positive reduction `BP-test => Exact Binomial-Tail CPS` and the joint separation `Exact Binomial-Tail CPS + AB-test !=> BP-test`.

---

## Summary of Main Results

| Relationship | Result | Quantitative Bound / Construction |
|---|---|---|
| **NOY BP-test $\implies$ Exact Binomial-Tail CPS** | **PROVABLE** (Theorem 1) | $(n, q-1, \varepsilon, \gamma)$-BP-test resilience implies $\Pr[\mathrm{CPSTest}(q,\tau)=1] \le \Pr[\mathrm{Bin}(q,\varepsilon)\ge\tau] + q\varepsilon(1-\varepsilon)\gamma$ for all $q, \tau \ge 1$. |
| **NOY AB-test $\implies$ CPS Expectation** | **PROVABLE** (Prop. 2a) | $(n, q-1, \delta)$-AB-test resilience implies $\mathbb{E}[F] \le q\delta$ and $\Pr[F \ge \tau] \le q\delta/\tau$. |
| **NOY AB-test $\not\implies$ CPS** | **SEPARATED** (Theorem 2) | Saturation filter `B_sat` is $\varepsilon$-sound and $(n, t, \varepsilon)$-AB-test resilient for all $t$, yet fails $\mathrm{CPSTest}(q,\tau)$ with probability at least $\varepsilon/2$ for all $q \ge \tau \ge 2$. |
| **Exact Binomial-Tail CPS + AB-test $\not\implies$ BP-test** | **SEPARATED** (Theorem 3) | Correlated-pair filter `B_pair` has $\varepsilon$-soundness, $(n, t, \varepsilon)$-AB-test resilience, and exact adaptive dominance $F \preceq \mathrm{Bin}(q, \varepsilon)$ for all $q, \tau \ge 1$, yet breaks $(n, 1, \varepsilon)$-BP-test with normalized profit $> 0$. |
| **Threshold CPS $\not\implies$ AB-test** | **SEPARATED** (Theorem 4) | Secret-leakage filter `B_leak` has $\varepsilon$-soundness and excess false positives bounded by $k+1$ above a base CPS filter, yet fails AB-test with win probability $1$ in $kB$ queries. |

Thus on static Bloom filters:
$$\text{NOY BP-test} \;\Longrightarrow\; \text{Exact Binomial-Tail CPS} \;\Longrightarrow\; \text{Threshold CPS},$$
while Exact Binomial-Tail CPS together with AB-test does **not** imply BP-test, and Threshold CPS and AB-test are mutually incomparable.

---

## Proof Highlights

1. **Theorem 1 (`bp_implies_cps`):** Using the backward dynamic-programming potential $\Phi(i, s) = \Pr[s + \mathrm{Bin}(q - i, \varepsilon) \ge \tau]$ and step gradient $\Delta(i, s) = \Phi(i, s + 1) - \Phi(i, s) \in [0, 1]$, any adaptive execution trace with $m \le q$ distinct non-member queries satisfies stopping-time telescoping (`stopping_time_telescoping`) with zero early-stopping overshoot:
   $$\mathbf{1}[S_m \ge \tau] - \Phi(0, 0) \le \sum_{i=1}^m \Delta(i, S_{i-1})(Y_i - \varepsilon).$$
   Sampling a random step $i^* \in \{1, \dots, q\}$ and betting with probability $\Delta(i^*, S_{i^*-1})$ yields a valid $(q-1)$-query BP-test adversary (`cpsToBP`).
2. **Theorem 3 (`bpair_exact_cps_dominance`, `bpair_ab_resilient`, `bpair_bp_break`):** Embedding a pair $(x_0, x_1)$ outside $S$ with $\Pr[(1,1)] = \varepsilon^2$, $\Pr[(1,0)] = 0$, $\Pr[(0,1)] = \varepsilon - \varepsilon^2$, $\Pr[(0,0)] = 1-\varepsilon$ yields profit $\varepsilon > 0$ after querying $x_0$ and betting on $x_1$, while five exact backward-DP bounds prove adaptive dominance $F \preceq \mathrm{Bin}(q, \varepsilon)$ across all query trees.

---

## Repository Contents

* [BloomFilters.lean](BloomFilters.lean) — Pure Lean 4 (`v4.36.0`) core formalization (3,859 lines, 161 top-level declarations, 660 exported kernel declarations, zero external imports, standard axioms `[propext, Classical.choice, Quot.sound]` only).
* [verify_all.py](verify_all.py) — Independent pure-stdlib exact-rational verifier (`Fraction`) testing Theorem 1 DP tightness and Theorems 2–4 across explicit constructions (exit code `0`).
* [paper/bloom_noy_cps.tex](paper/bloom_noy_cps.tex) — Standalone LaTeX manuscript with full proofs and 2015–2026 literature positioning.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean BloomFilters.lean
python verify_all.py
```
