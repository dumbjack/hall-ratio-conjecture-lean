# Disproof of Harris's Hall Ratio Conjecture in Lean 4

Formalization in Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the disproof of David G. Harris's (2019) Hall ratio conjecture and its equivalent unbounded-ratio formulation (Blumenthal–Lidický–Martin–Norin–Pfender–Volec 2022; Dvořák–Ossona de Mendez–Wu 2020), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/HallRatioConjecture.lean).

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
   - **Hall ratio.** For a nonempty induced subgraph on $X$, write $X_i$ for its part in block $i$. Call a part large when $|X_i|>t_i$. If no part is large, each part is 2-colorable and a largest part gives an independent set of size at least $|X|/(2R)$. Otherwise take the last large part $X_k$. If $|X_k|\ge |X|/4$, an $R$-coloring of that block gives an independent set of size at least $|X|/(4R)$. In the remaining case the earlier parts together have size at most $t_k<|X_k|$, so the later parts contain more than half of $X$. Each later part is 2-colorable, so one of them gives an independent set of size at least $|X|/(4R)$. This proves $\rho(J)\le 4R$.

For $C>0$, we have $C\rho(J)\le 4CR<MR\le\chi_f(J)$. For $C\le0$, use $\rho(J)\ge0$ and $\chi_f(J)\ge MR>0$.

## References

- Adam Blumenthal, Bernard Lidický, Ryan R. Martin, Sergey Norin, Florian Pfender, and Jan Volec, *Counterexamples to a conjecture of Harris on Hall ratio*, SIAM J. Discrete Math. **36** (2022), 1678–1686, [arXiv:1811.11116](https://arxiv.org/abs/1811.11116).
- Zdeněk Dvořák, Patrice Ossona de Mendez, and Hehui Wu, *1-subdivisions, the fractional chromatic number and the Hall ratio*, Combinatorica **40** (2020), 759–774, [arXiv:1812.07327](https://arxiv.org/abs/1812.07327).
- David G. Harris, [*Some results on chromatic number as a function of triangle count*](https://doi.org/10.1137/17M115918X), SIAM J. Discrete Math. **33** (2019), 546–563.
- Edward R. Scheinerman and Daniel H. Ullman, *Fractional Graph Theory*, Wiley (1997).
- `google-deepmind/formal-conjectures`, `FormalConjectures/Paper/HallRatioConjecture.lean`.

## Verification

```bash
lake build
```

- `Solution.lean`: 0 errors, 0 warnings, 0 `sorry`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `pp.all` signature and shared-definition comparison between `Challenge` and `Solution`: 0 diff.

## Contributions

洪浩淼 (Hong Haomiao)

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
