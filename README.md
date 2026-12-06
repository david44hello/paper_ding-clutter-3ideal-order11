# Ding's (1993) 3-Ideal Clutter Conjecture Holds Through Order 11 Without 2-Edges

**Author:** Dave Goel  
**Version:** 1.00 (December 6, 2026)

## Contents

- `ding_clutter_3ideal_order11_v1.00_26110e3a.pdf` — Focused paper (35 pages, 4 figures).
- `ding_clutter_3ideal_order11_v1.00.tex` — Complete standalone LaTeX source (reproduces the PDF identically).

## Summary

A clutter is a finite family of pairwise incomparable subsets (edges) of a ground set. For an integer $r \ge 1$ and nonnegative integer weights $w$, write $\tau_r^{(w)}$ for the minimum $w$-weight of a vertex multiset hitting every edge at least $r$ times, with $\tau^{(w)} := \tau_1^{(w)}$. A clutter is $r$-ideal if $\tau_r^{(w)} = r\tau^{(w)}$ for all such $w$, and ideal if it is $r$-ideal for every $r \ge 1$. In 1993, Guoli Ding proved that every minor-minimal clutter with $\tau_2 < 2\tau$ either has a degenerate projective plane $J_k$ ($k \ge 2$) as a minor or obeys Alfred Lehman's square-matrix core identity, and conjectured this for all $r \ge 2$; in the weighted setting, this asks whether every minor-minimal non-$r$-ideal clutter is $J_k$ or has a Lehman core.

This paper proves by hand that Ding's weighted conjecture holds at $r = 3$ for all clutters without $2$-edges (width at least $3$) on up to $11$ vertices (width $2$ remains open):
1. Every nondegenerate minimally non-ideal clutter of minimum edge size $r$ is $t$-ideal iff $t < r$, no minor-minimal non-$3$-ideal clutter has minimum edge size $\ge 4$ at any order, and every width-$3$ example is automatically $2$-ideal.
2. Every minor-minimal non-$3$-ideal clutter of width $3$ on $n \le 11$ vertices is minimally non-ideal—with no examples for $n \in \{3, 4, 6, 9\}$, unique clutters $b(C_5)$ ($n = 5$) and $F_7$ ($n = 7$), an $(8, 3, 3, 1)$ core with repeated-pair degree $\le 2$ ($n = 8$), the unique Petersen-complement core ($n = 10$), and a cubic $(11, 3, 4, 1)$ core ($n = 11$).
3. At $n = 11$, an exact three-rule local characterization classifies all completions of any cubic core by edges of sizes $4, 5, 6$—including an explicit nonsquare $4$-edge example $b(C_{11}^4)$ on the cyclic core—alongside the four published cubic cores and their $4$-edge-colored multigraph decomposition.

## Rights

Copyright (C) Dave Goel. All rights reserved.
