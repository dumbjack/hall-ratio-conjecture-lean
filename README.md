# Disproof of Harris's Hall Ratio Conjecture in Lean 4

Formalization in Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the disproof of David G. Harris's (2019) Hall ratio conjecture and its unbounded-ratio strengthening (Blumenthal–Lidický–Martin–Norin–Pfender–Volec 2022; Dvořák–Ossona de Mendez–Wu 2020), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/HallRatioConjecture.lean).

## Theorems

```lean
theorem HallRatioConjecture.hall_ratio_conjecture :
    ¬ ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.fractionalChromaticNumber ≤ C * hallRatio G

theorem HallRatioConjecture.hall_ratio_conjecture.variants.unbounded (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * hallRatio G < G.fractionalChromaticNumber
```

## Proof Overview

Following Blumenthal, Lidický, Martin, Norin, Pfender, and Volec (2022), we construct for any real constant $C$ a finite simple graph $J$ satisfying $C \cdot \rho(J) < \chi_f(J)$:

1. **Finite uniform probability model for $G(n, d/n)$**: Rather than importing measure theory, we model $G(n, d/n)$ on the finite sample space `EdgeIdx n → Fin n` (where an unordered pair is present iff its coordinate is $< d$), using exact cylinder-set cardinality formulas.
2. **Probabilistic building blocks**: For given parameters $M \ge 1$ and $t \in \mathbb{N}$, setting $d = 16 M^2$ and $n$ sufficiently large, we combine:
   - a union bound showing $\alpha(G) \le \lfloor n / (2M) \rfloor$ with probability $> 3/4$,
   - a Chebyshev + Markov bound showing at most $n / 4$ vertices have degree $> 2d$ with probability $> 3/4$, and
   - an expectation + Markov bound showing the number of short cycles of length $3 \le L \le t$ is at most $n / 4$ with probability $> 3/4$.
   Deleting all high-degree vertices and one vertex from each short cycle produces an induced subgraph $G'$ with at least $n/2$ vertices, maximum degree $\le 2d$ (hence greedily $(2d+1)$-colorable), independence number $\le n/(2M)$ (hence $\chi_f(G') \ge M$), and every subset of size $\le t$ acyclic (hence $2$-colorable, giving independence number $\ge |S|/2$).
3. **Iterated complete join**: Setting $M = \max(1, \lceil 4C \rceil_+ + 1)$ and $R = 2(16 M^2) + 1$, we recursively construct $R$ building blocks $G_0, \dots, G_{R-1}$ where each $G_i$ has girth parameter $t_i = \sum_{j < i} |V(G_j)|$, and form their complete join $J = G_0 \oplus \cdots \oplus G_{R-1}$.
   - **Fractional chromatic number**: Every independent set of $J$ lies inside a single $G_i$, yielding superadditivity $\chi_f(J) \ge \sum_{i=0}^{R-1} \chi_f(G_i) \ge R M$.
   - **Hall ratio**: For any nonempty induced subgraph $H \subseteq J$, let $k$ be the largest index with $H_k = H \cap V(G_k) \neq \emptyset$. Either $|H_k| \le t_k$ (so $H_k$ is acyclic and $2$-colorable, giving $|H| \le 2 t_k$ and $\alpha(H) \ge |H| / (4R)$ via the greedy $R$-coloring on the lower blocks) or $|H_k| > t_k$ (so $|H| < 2 |H_k|$ and the greedy $R$-coloring of $G_k$ yields $\alpha(H) \ge |H_k|/R > |H|/(2R)$). In all cases $\rho(J) \le 4R$, whence $C \cdot \rho(J) \le 4 C R < M R \le \chi_f(J)$.

## References

- Alexandr Blumenthal, Bernard Lidický, Ryan R. Martin, Sergey Norin, Florian Pfender, and Jan Volec, *Counterexamples to a conjecture of Harris on Hall ratio*, SIAM J. Discrete Math. **36** (2022), 1678–1686, [arXiv:1811.11116](https://arxiv.org/abs/1811.11116).
- Zdeněk Dvořák, Patrice Ossona de Mendez, and He Hui Wu, *1-subdivisions, the fractional chromatic number and the Hall ratio*, Combinatorica **40** (2020), 759–774, [arXiv:1812.07327](https://arxiv.org/abs/1812.07327).
- David G. Harris, *Some results on chromatic number as a function of triangle count*, SIAM J. Discrete Math. **33** (2019), 546–563.
- Edward R. Scheinerman and Daniel H. Ullman, *Fractional Graph Theory*, Wiley (1997).
- `google-deepmind/formal-conjectures`, `FormalConjectures/Paper/HallRatioConjecture.lean`.

## Verification

```bash
lake build
```

- `Solution.lean`: 0 errors, 0 warnings, 0 `sorry`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `pp.all` signature and shared-definition comparison between `Challenge` and `Solution`: 0 diff.

## Author

洪浩淼 (Hong Haomiao)
