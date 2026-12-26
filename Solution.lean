/-
Copyright 2026 Hong Haomiao.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- `w` is a **fractional colouring** of `G`: nonnegative weights supported on independent sets,
covering every vertex with total weight at least `1`. -/
structure IsFractionalColoring (w : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  indep : ∀ S, w S ≠ 0 → G.IsIndepSet (S : Set V)
  cover : ∀ v, 1 ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S), w S

/-- The set of total weights of fractional colourings of `G`. -/
def fractionalColoringWeights : Set ℝ :=
  {t | ∃ w : Finset V → ℝ, G.IsFractionalColoring w ∧ ∑ S, w S = t}

/-- The **fractional chromatic number** `χ_f(G)`. -/
noncomputable def fractionalChromaticNumber : ℝ :=
  sInf (fractionalColoringWeights G)

end SimpleGraph

open SimpleGraph

namespace HallRatioConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Hall ratio** `ρ(G)`: the maximum of `|V(H)| / α(H)` over nonempty induced subgraphs
`H` of `G` (`α` the independence number). -/
noncomputable def hallRatio (G : SimpleGraph V) : ℝ :=
  sSup {r | ∃ S : Finset V, S.Nonempty ∧
    r = (S.card : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)}

/-! ## Section 1: Basic API for fractional chromatic number, Hall ratio, and colorings -/

private def singletonWeights {V : Type*} [DecidableEq V] : Finset V → ℝ :=
  fun S => if S.card = 1 then 1 else 0

private lemma isFractionalColoring_singletonWeights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : G.IsFractionalColoring singletonWeights where
  nonneg S := by unfold singletonWeights; split_ifs <;> norm_num
  indep S hS := by
    unfold singletonWeights at hS
    split_ifs at hS with h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · exact absurd rfl hS
  cover v := by
    have hmem : {v} ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S) := by simp
    calc (1 : ℝ) = singletonWeights {v} := by simp [singletonWeights]
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S), singletonWeights S :=
          Finset.single_le_sum (fun S _ => by unfold singletonWeights; split_ifs <;> norm_num) hmem

private lemma fractionalColoringWeights_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (G.fractionalColoringWeights).Nonempty :=
  ⟨_, singletonWeights, isFractionalColoring_singletonWeights G, rfl⟩

private lemma fractionalColoringWeights_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℝ} (ht : t ∈ G.fractionalColoringWeights) : 0 ≤ t := by
  obtain ⟨w, hw, rfl⟩ := ht
  exact Finset.sum_nonneg fun S _ => hw.nonneg S

private lemma hallRatio_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    0 ≤ hallRatio G := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨S, -, rfl⟩
  positivity

private lemma card_le_indepNum_mul_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : Finset V → ℝ} (hw : G.IsFractionalColoring w) :
    (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) * ∑ T, w T := by
  calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v : V, ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => v ∈ T), w T :=
        Finset.sum_le_sum fun v _ => hw.cover v
    _ = ∑ T : Finset V, ∑ v : V, if v ∈ T then w T else 0 := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
    _ = ∑ T : Finset V, (T.card : ℝ) * w T := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ T : Finset V, (G.indepNum : ℝ) * w T := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases h : w T = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (hw.indep T h).card_le_indepNum) (hw.nonneg T)
    _ = (G.indepNum : ℝ) * ∑ T : Finset V, w T := by rw [Finset.mul_sum]

private lemma card_div_indepNum_le_fractionalChromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hpos : 0 < G.indepNum) :
    (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ G.fractionalChromaticNumber := by
  refine le_csInf (fractionalColoringWeights_nonempty G) ?_
  rintro t ⟨w, hw, rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast hpos), mul_comm]
  exact card_le_indepNum_mul_sum hw

/-- A proper `K`-coloring of `G` yields `|V| ≤ K * α(G)`. -/
private lemma card_le_mul_indepNum_of_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} (c : V → Fin K)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    Fintype.card V ≤ K * G.indepNum := by
  have hsum : ∑ a : Fin K, (Finset.univ.filter (fun v : V => c v = a)).card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hab (h1.symm.trans h2)
  have hle : ∀ a : Fin K, (Finset.univ.filter (fun v : V => c v = a)).card ≤ G.indepNum := by
    intro a
    have hind : G.IsIndepSet ((Finset.univ.filter (fun v : V => c v = a) : Finset V) : Set V) := by
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hc u v hadj (hu.trans hv.symm)
    exact hind.card_le_indepNum
  calc Fintype.card V
      = ∑ a : Fin K, (Finset.univ.filter (fun v : V => c v = a)).card := hsum.symm
    _ ≤ ∑ _a : Fin K, G.indepNum := Finset.sum_le_sum fun a _ => hle a
    _ = K * G.indepNum := by simp

/-- Greedy `(D + 1)`-coloring of a graph with maximum degree at most `D`. -/
private lemma exists_coloring_of_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (hD : ∀ v : V, (G.neighborFinset v).card ≤ D) :
    ∃ c : V → Fin (D + 1), ∀ u v, G.Adj u v → c u ≠ c v := by
  suffices h : ∀ S : Finset V, ∃ c : V → Fin (D + 1),
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v by
    obtain ⟨c, hc⟩ := h Finset.univ
    exact ⟨c, fun u v huv => hc u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => ⟨0, Nat.succ_pos D⟩, fun _ hu => by simp at hu⟩
  | @insert x s hx ih =>
    obtain ⟨c, hc⟩ := ih
    let used : Finset (Fin (D + 1)) := (G.neighborFinset x ∩ s).image c
    have hcard : used.card < Fintype.card (Fin (D + 1)) := by
      calc used.card
          ≤ (G.neighborFinset x ∩ s).card := Finset.card_image_le
        _ ≤ (G.neighborFinset x).card := Finset.card_le_card Finset.inter_subset_left
        _ ≤ D := hD x
        _ < D + 1 := Nat.lt_succ_self D
        _ = Fintype.card (Fin (D + 1)) := (Fintype.card_fin (D + 1)).symm
    have hne : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      omega
    obtain ⟨col, hcol⟩ := hne
    have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
    refine ⟨Function.update c x col, ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hus <;>
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact absurd huv (G.loopless.irrefl _)
    · have hne_vx : v ≠ u := fun h => hx (h ▸ hvs)
      rw [Function.update_self, Function.update_of_ne hne_vx]
      intro heq
      apply hcol_not
      refine Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨?_, hvs⟩, heq.symm⟩
      exact (G.mem_neighborFinset u v).mpr huv
    · have hne_ux : u ≠ v := fun h => hx (h ▸ hus)
      rw [Function.update_self, Function.update_of_ne hne_ux]
      intro heq
      apply hcol_not
      refine Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨?_, hus⟩, heq⟩
      exact (G.mem_neighborFinset v u).mpr huv.symm
    · have hne_ux : u ≠ x := fun h => hx (h ▸ hus)
      have hne_vx : v ≠ x := fun h => hx (h ▸ hvs)
      rw [Function.update_of_ne hne_ux, Function.update_of_ne hne_vx]
      exact hc u hus v hvs huv

/-- A simple cycle of length `L ≥ 3` in a graph `G`. -/
private def HasSimpleCycleOfLength {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → V, Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (by have := i.2; omega)⟩)

/-- Every finite nonempty graph with minimum degree at least 2 contains a simple cycle
of length between `3` and `|V|`. -/
private lemma exists_cycle_of_minDegree_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hmin : ∀ v : V, 2 ≤ (G.neighborFinset v).card) :
    ∃ L, 3 ≤ L ∧ L ≤ Fintype.card V ∧ HasSimpleCycleOfLength G L := by
  let P (k : ℕ) : Prop :=
    ∃ p : Fin (k + 1) → V, Function.Injective p ∧
      ∀ (i : ℕ) (hi : i + 1 < k + 1), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)
  have hP0 : P 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨fun _ => v₀, fun a b _ => Fin.ext (by omega), fun i hi => by omega⟩
  have hPbdd : ∀ k, P k → k < Fintype.card V := by
    rintro k ⟨p, hp, -⟩
    have := Fintype.card_le_of_injective p hp
    rw [Fintype.card_fin] at this
    omega
  classical
  let k := Nat.findGreatest P (Fintype.card V)
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hk_lt : k < Fintype.card V := hPbdd k hk
  have hk_max : ¬ P (k + 1) := by
    intro hsucc
    have hlt := hPbdd (k + 1) hsucc
    have hle := Nat.le_findGreatest (le_of_lt hlt) hsucc
    omega
  obtain ⟨p, hp_inj, hp_adj⟩ := hk
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hdeg := hmin (p ⟨0, by omega⟩)
    have hne : (G.neighborFinset (p ⟨0, by omega⟩)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hne
    rw [SimpleGraph.mem_neighborFinset] at hw
    apply hk_max
    rw [hk_eq]
    refine ⟨fun i => if i.1 = 0 then p ⟨0, by omega⟩ else w, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · simp at hab
        exact absurd hab hw.ne
      · simp at hab
        exact absurd hab.symm hw.ne
      · rfl
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hw
  let last : V := p ⟨k, by omega⟩
  let prev : V := p ⟨k - 1, by omega⟩
  have hdeg : 2 ≤ (G.neighborFinset last).card := hmin last
  have hne : ((G.neighborFinset last).erase prev).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_erase_le (s := G.neighborFinset last) (a := prev)
    have h2 : (G.neighborFinset last).card - 1 ≤ ((G.neighborFinset last).erase prev).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨w, hw⟩ := hne
  have hw_ne_prev : w ≠ prev := (Finset.mem_erase.mp hw).1
  have hw_adj : G.Adj last w := (G.mem_neighborFinset last w).mp (Finset.mem_erase.mp hw).2
  have hw_mem : ∃ j : Fin (k + 1), p j = w := by
    by_contra hnot
    push Not at hnot
    apply hk_max
    let q : Fin (k + 2) → V := fun i =>
      if hi : i.1 < k + 1 then p ⟨i.1, hi⟩ else w
    refine ⟨q, ?_, ?_⟩
    · intro a b hab
      simp only [q] at hab
      by_cases ha : a.1 < k + 1 <;> by_cases hb : b.1 < k + 1
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hfin : (⟨a.1, ha⟩ : Fin (k + 1)) = ⟨b.1, hb⟩ := hp_inj hab
        exact Fin.ext (congrArg (Fin.val (n := k + 1)) hfin)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd hab (hnot ⟨a.1, ha⟩)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd hab.symm (hnot ⟨b.1, hb⟩)
      · exact Fin.ext (by omega)
    · intro i hi
      by_cases hi' : i + 1 < k + 1
      · have hi0 : i < k + 1 := by omega
        simp only [q, hi0, hi', ↓reduceDIte]
        exact hp_adj i hi'
      · have hik : i = k := by omega
        subst hik
        simp only [q, lt_add_one, ↓reduceDIte, lt_self_iff_false]
        exact hw_adj
  obtain ⟨j, hj⟩ := hw_mem
  have hj_ne_k : j.1 ≠ k := by
    intro hjk
    have : w = last := by rw [← hj]; congr 1; exact Fin.ext hjk
    exact G.loopless.irrefl last (this ▸ hw_adj)
  have hj_ne_prev : j.1 ≠ k - 1 := by
    intro hjp
    have : w = prev := by rw [← hj]; congr 1; exact Fin.ext hjp
    exact hw_ne_prev this
  have hj_le : j.1 + 2 ≤ k := by omega
  let L : ℕ := k - j.1 + 1
  have hLdef : L = k - j.1 + 1 := rfl
  have hL3 : 3 ≤ L := by omega
  have hLcard : L ≤ Fintype.card V := by omega
  refine ⟨L, hL3, hLcard, hL3, fun m => p ⟨j.1 + m.1, by omega⟩, ?_, ?_⟩
  · intro a b hab
    have := hp_inj hab
    have hval : j.1 + a.1 = j.1 + b.1 := congrArg Fin.val this
    exact Fin.ext (by omega)
  · intro m
    dsimp only
    by_cases hm : m.1 + 1 < L
    · have hmod : (m.1 + 1) % L = m.1 + 1 := Nat.mod_eq_of_lt hm
      have heq : (⟨j.1 + (m.1 + 1) % L, by omega⟩ : Fin (k + 1)) = ⟨j.1 + m.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]
      exact hp_adj (j.1 + m.1) (by omega)
    · have hm_eq : m.1 + 1 = L := by omega
      have hmod : (m.1 + 1) % L = 0 := by rw [hm_eq, Nat.mod_self]
      have h1 : (⟨j.1 + m.1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (⟨j.1 + (m.1 + 1) % L, by omega⟩ : Fin (k + 1)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [h1, h2, hj]
      exact hw_adj

/-- If a graph has no simple cycle of length `3 ≤ L ≤ |V|`, then it is 2-colorable. -/
private lemma exists_two_coloring_of_no_short_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ∀ L, 3 ≤ L → L ≤ Fintype.card V → ¬ HasSimpleCycleOfLength G L) :
    ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v := by
  suffices h : ∀ n : ℕ, ∀ (S : Finset V), S.card = n →
      ∃ c : V → Fin 2, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v by
    obtain ⟨c, hc⟩ := h (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨c, fun u v huv => hc u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero.mp hS]
    exact ⟨fun _ => 0, fun _ hu => by simp at hu⟩
  | succ n ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- Some vertex x ∈ S has at most 1 neighbor in S
    have hex : ∃ x ∈ S, (G.neighborFinset x ∩ S).card ≤ 1 := by
      by_contra hall
      push Not at hall
      have : Nonempty S := hSne.to_subtype
      let H : SimpleGraph S := G.induce (S : Set V)
      have hmin : ∀ v : S, 2 ≤ (H.neighborFinset v).card := by
        intro v
        have hcard_eq : (H.neighborFinset v).card = (G.neighborFinset v.1 ∩ S).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu
            rw [SimpleGraph.mem_neighborFinset] at hu
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 u.1).mpr hu, u.2⟩
          · intro u₁ _ u₂ _ h
            exact Subtype.ext h
          · intro u hu
            obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
            exact ⟨⟨u, hu2⟩, (H.mem_neighborFinset v ⟨u, hu2⟩).mpr ((G.mem_neighborFinset v.1 u).mp hu1), rfl⟩
        rw [hcard_eq]
        exact hall v.1 v.2
      obtain ⟨L, hL3, hLcard, _, f, hf_inj, hf_adj⟩ := exists_cycle_of_minDegree_ge_two H hmin
      have hLle : L ≤ Fintype.card V := by
        calc L ≤ Fintype.card S := hLcard
          _ = S.card := Fintype.card_coe S
          _ ≤ Fintype.card V := Finset.card_le_univ S
      apply hno L hL3 hLle
      refine ⟨hL3, fun i => (f i).1, fun a b hab => hf_inj (Subtype.ext hab), fun i => hf_adj i⟩
    obtain ⟨x, hxS, hxdeg⟩ := hex
    obtain ⟨c, hc⟩ := ih (S.erase x) (by rw [Finset.card_erase_of_mem hxS, hS]; omega)
    let used : Finset (Fin 2) := (G.neighborFinset x ∩ S.erase x).image c
    have hcard : used.card < Fintype.card (Fin 2) := by
      calc used.card
          ≤ (G.neighborFinset x ∩ S.erase x).card := Finset.card_image_le
        _ ≤ (G.neighborFinset x ∩ S).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset x S))
        _ ≤ 1 := hxdeg
        _ < 2 := by omega
        _ = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
    have hne : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      omega
    obtain ⟨col, hcol⟩ := hne
    have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
    refine ⟨Function.update c x col, ?_⟩
    intro u hu v hv huv
    by_cases hux : u = x <;> by_cases hvx : v = x
    · subst hux hvx; exact absurd huv (G.loopless.irrefl _)
    · subst hux
      have hvs : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hvx, hv⟩
      rw [Function.update_self, Function.update_of_ne hvx]
      intro heq
      apply hcol_not
      exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvs⟩, heq.symm⟩
    · subst hvx
      have hus : u ∈ S.erase v := Finset.mem_erase.mpr ⟨hux, hu⟩
      rw [Function.update_self, Function.update_of_ne hux]
      intro heq
      apply hcol_not
      exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, hus⟩, heq⟩
    · rw [Function.update_of_ne hux, Function.update_of_ne hvx]
      exact hc u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv

/-! ## Section 2: Finite uniform probability space for `G(n, d/n)` -/

private abbrev EdgeIdx (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

private abbrev Sample (n : ℕ) := EdgeIdx n → Fin n

private def mkEdgeIdx {n : ℕ} (u v : Fin n) (h : u ≠ v) : EdgeIdx n :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private lemma mkEdgeIdx_symm {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    mkEdgeIdx u v h = mkEdgeIdx v u h.symm := by
  unfold mkEdgeIdx
  by_cases hlt : u < v
  · have hlt' : ¬ v < u := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hlt']
  · have hlt' : v < u := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    simp [hlt, hlt']

private def randGraph (n d : ℕ) (ω : Sample n) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, (ω (mkEdgeIdx u v h)).1 < d
  symm := ⟨fun u v ⟨h, hlt⟩ => ⟨h.symm, by rwa [mkEdgeIdx_symm v u h.symm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private instance instDecidableRelRandGraph (n d : ℕ) (ω : Sample n) :
    DecidableRel (randGraph n d ω).Adj := fun u v =>
  if h : u ≠ v then
    if hlt : (ω (mkEdgeIdx u v h)).1 < d then isTrue ⟨h, hlt⟩
    else isFalse fun ⟨_, h'⟩ => hlt h'
  else isFalse fun ⟨h', _⟩ => h h'

/-- Cylinder counting lemma on `Sample n`: fixing predicates on a subset `S` of edges. -/
private lemma card_sample_filter_forall {n : ℕ} (S : Finset (EdgeIdx n))
    (P : EdgeIdx n → Fin n → Prop) [∀ e, DecidablePred (P e)] :
    (Finset.univ.filter (fun ω : Sample n => ∀ e ∈ S, P e (ω e))).card =
      (∏ e ∈ S, (Finset.univ.filter (P e)).card) *
        n ^ (Fintype.card (EdgeIdx n) - S.card) := by
  classical
  -- Bijection between filtered Sample n and (Π e : S, {x // P e x}) × (Π e : Sᶜ, Fin n)
  let eSplit : Sample n ≃ ((e : S) → Fin n) × ((e : (Sᶜ : Finset (EdgeIdx n))) → Fin n) :=
    { toFun := fun ω => (fun e => ω e.1, fun e => ω e.1)
      invFun := fun p e =>
        if h : e ∈ S then p.1 ⟨e, h⟩
        else p.2 ⟨e, Finset.mem_compl.mpr h⟩
      left_inv := fun ω => by
        funext e
        by_cases h : e ∈ S <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by
        ext ⟨e, he⟩
        · simp [he]
        · simp [Finset.mem_compl.mp he] }
  let A : Finset ((e : S) → Fin n) := Finset.univ.filter (fun f => ∀ e : S, P e.1 (f e))
  let B : Finset ((e : (Sᶜ : Finset (EdgeIdx n))) → Fin n) := Finset.univ
  have hbij : (Finset.univ.filter (fun ω : Sample n => ∀ e ∈ S, P e (ω e))).card =
      (A ×ˢ B).card := by
    refine Finset.card_bij (fun ω _ => eSplit ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => hω e.1 e.2⟩,
        Finset.mem_univ _⟩
    · intro ω₁ _ ω₂ _ h
      exact eSplit.injective h
    · intro p hp
      obtain ⟨hA, _⟩ := Finset.mem_product.mp hp
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      refine ⟨eSplit.symm p, ?_, eSplit.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      simpa [eSplit, he] using hA ⟨e, he⟩
  rw [hbij, Finset.card_product]
  have hAcard : A.card = ∏ e ∈ S, (Finset.univ.filter (P e)).card := by
    have hAeq : A = Fintype.piFinset (fun e : S => Finset.univ.filter (P e.1)) := by
      ext f
      simp [A, Fintype.mem_piFinset]
    rw [hAeq, Fintype.card_piFinset]
    exact Finset.prod_coe_sort S (fun e => (Finset.univ.filter (P e)).card)
  have hBcard : B.card = n ^ (Fintype.card (EdgeIdx n) - S.card) := by
    simp only [B, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Fintype.card_coe, Finset.card_compl]
  rw [hAcard, hBcard]

private lemma card_sample_eq (n : ℕ) :
    Fintype.card (Sample n) = n ^ Fintype.card (EdgeIdx n) := by
  simp [Sample]

private lemma card_sample_all_absent {n d : ℕ} (hd : d ≤ n) (S : Finset (EdgeIdx n)) :
    ((Finset.univ.filter (fun ω : Sample n => ∀ e ∈ S, ¬ (ω e).1 < d)).card : ℝ) =
      (1 - (d : ℝ) / n) ^ S.card * (Fintype.card (Sample n) : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    have hd0 : d = 0 := by omega
    subst hd0
    have hS : S = ∅ := by
      ext e
      exact e.1.1.elim0
    subst hS
    simp
  · have hfilt : (Finset.univ.filter (fun x : Fin n => ¬ x.1 < d)).card = n - d := by
      have h1 : (Finset.univ.filter (fun x : Fin n => x.1 < d)).card = d := by
        calc (Finset.univ.filter (fun x : Fin n => x.1 < d)).card
            = (Finset.univ : Finset (Fin d)).card := by
              refine Finset.card_bij (fun (x : Fin n) hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin d)) ?_ ?_ ?_
              · intro x _; exact Finset.mem_univ _
              · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (Fin.val (n := d)) h)
              · intro y _
                exact ⟨⟨y.1, lt_of_lt_of_le y.2 hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
          _ = d := by simp
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun x : Fin n => x.1 < d)
      rw [Finset.card_univ, Fintype.card_fin, h1] at h2
      omega
    have hcnt := card_sample_filter_forall S (fun _ x => ¬ x.1 < d)
    simp only [hfilt, Finset.prod_const] at hcnt
    rw [hcnt, card_sample_eq]
    have hle : S.card ≤ Fintype.card (EdgeIdx n) := Finset.card_le_univ S
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsub : (1 - (d : ℝ) / n) = ((n - d : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub hd]
      field_simp
    rw [hsub, div_pow]
    push_cast
    have hpow : (n : ℝ) ^ S.card * (n : ℝ) ^ (Fintype.card (EdgeIdx n) - S.card) =
        (n : ℝ) ^ Fintype.card (EdgeIdx n) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [← hpow]
    field_simp

private lemma card_sample_all_present {n d : ℕ} (hd : d ≤ n) (S : Finset (EdgeIdx n)) :
    ((Finset.univ.filter (fun ω : Sample n => ∀ e ∈ S, (ω e).1 < d)).card : ℝ) =
      ((d : ℝ) / n) ^ S.card * (Fintype.card (Sample n) : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    have hd0 : d = 0 := by omega
    subst hd0
    have hS : S = ∅ := by
      ext e
      exact e.1.1.elim0
    subst hS
    simp
  · have hfilt : (Finset.univ.filter (fun x : Fin n => x.1 < d)).card = d := by
      calc (Finset.univ.filter (fun x : Fin n => x.1 < d)).card
          = (Finset.univ : Finset (Fin d)).card := by
            refine Finset.card_bij (fun (x : Fin n) hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin d)) ?_ ?_ ?_
            · intro x _; exact Finset.mem_univ _
            · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (Fin.val (n := d)) h)
            · intro y _
              exact ⟨⟨y.1, lt_of_lt_of_le y.2 hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        _ = d := by simp
    have hcnt := card_sample_filter_forall S (fun _ x => x.1 < d)
    simp only [hfilt, Finset.prod_const] at hcnt
    rw [hcnt, card_sample_eq]
    have hle : S.card ≤ Fintype.card (EdgeIdx n) := Finset.card_le_univ S
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [div_pow]
    push_cast
    have hpow : (n : ℝ) ^ S.card * (n : ℝ) ^ (Fintype.card (EdgeIdx n) - S.card) =
        (n : ℝ) ^ Fintype.card (EdgeIdx n) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [← hpow]
    field_simp

/-! ### Moment bounds for Bad1 (independent sets), Bad2 (high-degree vertices), Bad3 (short cycles) -/

/-- Upper bound on the number of samples with an independent set of size `k`. -/
private lemma card_bad_indep_le {n d k : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    ((Finset.univ.filter (fun ω : Sample n =>
        ∃ A : Finset (Fin n), A.card = k ∧ (randGraph n d ω).IsIndepSet (A : Set (Fin n)))).card : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) *
        (Fintype.card (Sample n) : ℝ) := by
  classical
  let sets := (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = k)
  have hsub : Finset.univ.filter (fun ω : Sample n =>
      ∃ A : Finset (Fin n), A.card = k ∧ (randGraph n d ω).IsIndepSet (A : Set (Fin n))) ⊆
      sets.biUnion (fun A => Finset.univ.filter (fun ω : Sample n =>
        (randGraph n d ω).IsIndepSet (A : Set (Fin n)))) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨A, hAk, hAind⟩ := hω
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAind⟩⟩
  have hbound_each : ∀ A ∈ sets,
      ((Finset.univ.filter (fun ω : Sample n =>
          (randGraph n d ω).IsIndepSet (A : Set (Fin n)))).card : ℝ) ≤
        Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) *
          (Fintype.card (Sample n) : ℝ) := by
    intro A hA
    have hAk : A.card = k := (Finset.mem_filter.mp hA).2
    let E_A : Finset (EdgeIdx n) := Finset.univ.filter (fun e => e.1.1 ∈ A ∧ e.1.2 ∈ A)
    have hEA_card : E_A.card = k * (k - 1) / 2 := by
      have h2 : 2 * E_A.card = A.card * (A.card - 1) := by
        -- Compare with off-diagonal pairs in A × A
        let offDiag := A.offDiag
        have hoff : offDiag.card = A.card * (A.card - 1) := by
          rw [Finset.offDiag_card]
          cases A.card with
          | zero => simp
          | succ m =>
            rw [Nat.add_sub_cancel, Nat.mul_add_one, Nat.add_sub_cancel]
        rw [← hoff]
        have hpart : offDiag =
            (offDiag.filter (fun p => p.1 < p.2)) ∪ (offDiag.filter (fun p => p.2 < p.1)) := by
          ext ⟨u, v⟩
          simp only [offDiag, Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hu, hv, hne⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨⟨hu, hv, hne⟩, hlt⟩
            · exact Or.inr ⟨⟨hu, hv, hne⟩, hgt⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdisj : Disjoint (offDiag.filter (fun p => p.1 < p.2))
            (offDiag.filter (fun p => p.2 < p.1)) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          exact lt_asymm ‹_› ‹_›
        have h1 : (offDiag.filter (fun p => p.1 < p.2)).card = E_A.card := by
          refine Finset.card_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hoffp, _⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hoffp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          · intro p₁ _ p₂ _ h
            exact congrArg Subtype.val h
          · intro e he
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
            exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, ne_of_lt e.2⟩, e.2⟩, rfl⟩
        have h2' : (offDiag.filter (fun p => p.2 < p.1)).card = E_A.card := by
          refine Finset.card_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
          · intro p hp
            obtain ⟨hoffp, _⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hoffp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩
          · intro p₁ _ p₂ _ h
            have h' := congrArg Subtype.val h
            exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
          · intro e he
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
            exact ⟨(e.1.2, e.1.1),
              Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, ne_of_gt e.2⟩, e.2⟩, rfl⟩
        rw [hpart, Finset.card_union_of_disjoint hdisj, h1, h2']
        ring
      rw [hAk] at h2
      omega
    have hsub_A : Finset.univ.filter (fun ω : Sample n =>
        (randGraph n d ω).IsIndepSet (A : Set (Fin n))) ⊆
        Finset.univ.filter (fun ω : Sample n => ∀ e ∈ E_A, ¬ (ω e).1 < d) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      intro e he hlt
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
      have hadj : (randGraph n d ω).Adj e.1.1 e.1.2 := by
        refine ⟨ne_of_lt e.2, ?_⟩
        have hmk : mkEdgeIdx e.1.1 e.1.2 (ne_of_lt e.2) = e := by
          simp [mkEdgeIdx, e.2]
        rwa [hmk]
      exact hω h1 h2 (ne_of_lt e.2) hadj
    have hle1 : ((Finset.univ.filter (fun ω : Sample n =>
        (randGraph n d ω).IsIndepSet (A : Set (Fin n)))).card : ℝ) ≤
        ((Finset.univ.filter (fun ω : Sample n => ∀ e ∈ E_A, ¬ (ω e).1 < d)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_A
    rw [card_sample_all_absent hd E_A, hEA_card] at hle1
    have h1mx : (1 - (d : ℝ) / n) ^ (k * (k - 1) / 2) ≤
        Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) := by
      have h0 : 0 ≤ 1 - (d : ℝ) / n := by
        have : (d : ℝ) / n ≤ 1 := (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hd)
        linarith
      have hstep : 1 - (d : ℝ) / n ≤ Real.exp (- ((d : ℝ) / n)) := by
        have := Real.add_one_le_exp (- ((d : ℝ) / n))
        linarith
      calc (1 - (d : ℝ) / n) ^ (k * (k - 1) / 2)
          ≤ (Real.exp (- ((d : ℝ) / n))) ^ (k * (k - 1) / 2) := pow_le_pow_left₀ h0 hstep _
        _ = Real.exp (((k * (k - 1) / 2 : ℕ) : ℝ) * (- ((d : ℝ) / n))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) := by ring_nf
    calc ((Finset.univ.filter (fun ω : Sample n =>
            (randGraph n d ω).IsIndepSet (A : Set (Fin n)))).card : ℝ)
        ≤ (1 - (d : ℝ) / n) ^ (k * (k - 1) / 2) * (Fintype.card (Sample n) : ℝ) := hle1
      _ ≤ Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) *
            (Fintype.card (Sample n) : ℝ) :=
          mul_le_mul_of_nonneg_right h1mx (Nat.cast_nonneg _)
  have hsets_card : (sets.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have : sets.card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ sets
    rw [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  calc ((Finset.univ.filter (fun ω : Sample n =>
          ∃ A : Finset (Fin n), A.card = k ∧ (randGraph n d ω).IsIndepSet (A : Set (Fin n)))).card : ℝ)
      ≤ ((sets.biUnion (fun A => Finset.univ.filter (fun ω : Sample n =>
          (randGraph n d ω).IsIndepSet (A : Set (Fin n))))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ A ∈ sets, ((Finset.univ.filter (fun ω : Sample n =>
          (randGraph n d ω).IsIndepSet (A : Set (Fin n)))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ sets, (Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) *
          (Fintype.card (Sample n) : ℝ)) := Finset.sum_le_sum hbound_each
    _ = (sets.card : ℝ) * (Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) *
          (Fintype.card (Sample n) : ℝ)) := by simp
    _ ≤ (2 : ℝ) ^ n * (Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) *
          (Fintype.card (Sample n) : ℝ)) :=
        mul_le_mul_of_nonneg_right hsets_card (by positivity)
    _ = (2 : ℝ) ^ n * Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) *
          (Fintype.card (Sample n) : ℝ) := by ring

/-- Chebyshev bound for a single vertex having degree `> 2d` in `randGraph n d ω`. -/
private lemma card_high_deg_vertex_le {n d : ℕ} (hn : 0 < n) (hd_pos : 0 < d) (hd : d ≤ n)
    (v : Fin n) :
    ((Finset.univ.filter (fun ω : Sample n =>
        2 * d < ((randGraph n d ω).neighborFinset v).card)).card : ℝ) * (d : ℝ) ≤
      (Fintype.card (Sample n) : ℝ) := by
  classical
  let Ev : Finset (EdgeIdx n) := Finset.univ.filter (fun e => e.1.1 = v ∨ e.1.2 = v)
  have hEv_card : Ev.card = n - 1 := by
    have hbij : Ev.card = (Finset.univ.erase v).card := by
      refine Finset.card_bij (fun e he =>
          if e.1.1 = v then e.1.2 else e.1.1) ?_ ?_ ?_
      · intro e he
        obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp he
        · simp only [h1, ↓reduceIte]
          exact Finset.mem_erase.mpr ⟨fun h => (ne_of_lt e.2) (h1.trans h.symm), Finset.mem_univ _⟩
        · have hne : e.1.1 ≠ v := fun h => (ne_of_lt e.2) (h.trans h2.symm)
          simp only [hne, ↓reduceIte]
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      · intro e₁ he₁ e₂ he₂ h
        obtain ⟨_, h1a | h1b⟩ := Finset.mem_filter.mp he₁ <;>
        obtain ⟨_, h2a | h2b⟩ := Finset.mem_filter.mp he₂
        · simp only [h1a, h2a, ↓reduceIte] at h
          exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) h)
        · have hne2 : e₂.1.1 ≠ v := fun heq => (ne_of_lt e₂.2) (heq.trans h2b.symm)
          simp only [h1a, hne2, ↓reduceIte] at h
          exfalso
          have hlt1 : v < e₁.1.2 := h1a ▸ e₁.2
          have hlt2 : e₂.1.1 < v := h2b ▸ e₂.2
          rw [h] at hlt1
          exact lt_asymm hlt1 hlt2
        · have hne1 : e₁.1.1 ≠ v := fun heq => (ne_of_lt e₁.2) (heq.trans h1b.symm)
          simp only [hne1, h2a, ↓reduceIte] at h
          exfalso
          have hlt1 : e₁.1.1 < v := h1b ▸ e₁.2
          have hlt2 : v < e₂.1.2 := h2a ▸ e₂.2
          rw [h] at hlt1
          exact lt_asymm hlt1 hlt2
        · have hne1 : e₁.1.1 ≠ v := fun heq => (ne_of_lt e₁.2) (heq.trans h1b.symm)
          have hne2 : e₂.1.1 ≠ v := fun heq => (ne_of_lt e₂.2) (heq.trans h2b.symm)
          simp only [hne1, hne2, ↓reduceIte] at h
          exact Subtype.ext (Prod.ext h (h1b.trans h2b.symm))
      · intro u hu
        have hne : u ≠ v := (Finset.mem_erase.mp hu).1
        refine ⟨mkEdgeIdx v u hne.symm, ?_, ?_⟩
        · unfold mkEdgeIdx
          by_cases hlt : v < u
          · simp [Ev, hlt]
          · simp [Ev, hlt]
        · unfold mkEdgeIdx
          by_cases hlt : v < u
          · simp [hlt]
          · simp [hlt, hne]
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  let X : EdgeIdx n → Sample n → ℝ := fun e ω => if (ω e).1 < d then 1 else 0
  have hdeg_eq : ∀ ω : Sample n,
      (((randGraph n d ω).neighborFinset v).card : ℝ) = ∑ e ∈ Ev, X e ω := by
    intro ω
    have hcard : ((randGraph n d ω).neighborFinset v).card =
        (Ev.filter (fun e => (ω e).1 < d)).card := by
      refine Finset.card_bij (fun u hu =>
          mkEdgeIdx v u (by
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
            exact hadj.1)) ?_ ?_ ?_
      · intro u hu
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        refine Finset.mem_filter.mpr ⟨?_, hadj.2⟩
        unfold mkEdgeIdx
        by_cases hlt : v < u <;> simp [Ev, hlt]
      · intro u₁ hu₁ u₂ hu₂ h
        have h1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₁).1
        have h2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₂).1
        have hpair := congrArg Subtype.val h
        unfold mkEdgeIdx at hpair
        by_cases hlt1 : v < u₁ <;> by_cases hlt2 : v < u₂
        · simp only [hlt1, hlt2, ↓reduceDIte] at hpair
          exact congrArg Prod.snd hpair
        · simp only [hlt1, hlt2, ↓reduceDIte] at hpair
          have : v = u₂ := congrArg Prod.fst hpair
          exact absurd this h2
        · simp only [hlt1, hlt2, ↓reduceDIte] at hpair
          have : u₁ = v := congrArg Prod.fst hpair
          exact absurd this.symm h1
        · simp only [hlt1, hlt2, ↓reduceDIte] at hpair
          exact congrArg Prod.fst hpair
      · intro e he
        obtain ⟨heEv, hlt⟩ := Finset.mem_filter.mp he
        obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp heEv
        · refine ⟨e.1.2, ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset]
            have hne : v ≠ e.1.2 := h1 ▸ ne_of_lt e.2
            refine ⟨hne, ?_⟩
            have hmk : mkEdgeIdx v e.1.2 hne = e := by
              have hlt' : v < e.1.2 := h1 ▸ e.2
              exact Subtype.ext (by simp only [mkEdgeIdx, hlt', ↓reduceDIte]; exact Prod.ext h1.symm rfl)
            rwa [hmk]
          · have hne : v ≠ e.1.2 := h1 ▸ ne_of_lt e.2
            have hlt' : v < e.1.2 := h1 ▸ e.2
            exact Subtype.ext (by simp only [mkEdgeIdx, hlt', ↓reduceDIte]; exact Prod.ext h1.symm rfl)
        · refine ⟨e.1.1, ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset]
            have hne : v ≠ e.1.1 := h2 ▸ (ne_of_lt e.2).symm
            refine ⟨hne, ?_⟩
            have hmk : mkEdgeIdx v e.1.1 hne = e := by
              have hlt' : ¬ v < e.1.1 := not_lt.mpr (le_of_lt (h2 ▸ e.2))
              exact Subtype.ext (by simp only [mkEdgeIdx, hlt', ↓reduceDIte]; exact Prod.ext rfl h2.symm)
            rwa [hmk]
          · have hne : v ≠ e.1.1 := h2 ▸ (ne_of_lt e.2).symm
            have hlt' : ¬ v < e.1.1 := not_lt.mpr (le_of_lt (h2 ▸ e.2))
            exact Subtype.ext (by simp only [mkEdgeIdx, hlt', ↓reduceDIte]; exact Prod.ext rfl h2.symm)
    rw [hcard, Finset.card_filter]
    simp [X]
  let p : ℝ := (d : ℝ) / n
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hd)
  let N : ℝ := Fintype.card (Sample n)
  have hsumX : ∀ e : EdgeIdx n, ∑ ω : Sample n, X e ω = p * N := by
    intro e
    have h1 := card_sample_all_present hd ({e} : Finset (EdgeIdx n))
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h1
    calc ∑ ω : Sample n, X e ω
        = ((Finset.univ.filter (fun ω : Sample n => (ω e).1 < d)).card : ℝ) := by
          rw [Finset.card_filter]; simp [X]
      _ = p * N := h1
  have hsumXX : ∀ e₁ e₂ : EdgeIdx n,
      ∑ ω : Sample n, (X e₁ ω - p) * (X e₂ ω - p) =
        if e₁ = e₂ then p * (1 - p) * N else 0 := by
    intro e₁ e₂
    have hprod : ∑ ω : Sample n, X e₁ ω * X e₂ ω =
        if e₁ = e₂ then p * N else p ^ 2 * N := by
      by_cases heq : e₁ = e₂
      · subst heq
        simp only [↓reduceIte]
        have : ∀ ω : Sample n, X e₁ ω * X e₁ ω = X e₁ ω := by
          intro ω; simp only [X]; split_ifs <;> ring
        simp_rw [this]
        exact hsumX e₁
      · simp only [heq, ↓reduceIte]
        have h1 := card_sample_all_present hd ({e₁, e₂} : Finset (EdgeIdx n))
        rw [Finset.card_pair heq] at h1
        have hfilt : (Finset.univ.filter (fun ω : Sample n =>
            ∀ e ∈ ({e₁, e₂} : Finset (EdgeIdx n)), (ω e).1 < d)).card =
            (Finset.univ.filter (fun ω : Sample n => (ω e₁).1 < d ∧ (ω e₂).1 < d)).card := by
          congr 1; ext ω; simp
        rw [hfilt] at h1
        calc ∑ ω : Sample n, X e₁ ω * X e₂ ω
            = ((Finset.univ.filter (fun ω : Sample n => (ω e₁).1 < d ∧ (ω e₂).1 < d)).card : ℝ) := by
              rw [Finset.card_filter]
              push_cast
              refine Finset.sum_congr rfl fun ω _ => ?_
              simp only [X]
              by_cases h1' : (ω e₁).1 < d <;> by_cases h2' : (ω e₂).1 < d <;> simp [h1', h2']
          _ = p ^ 2 * N := h1
    have hexp : ∑ ω : Sample n, (X e₁ ω - p) * (X e₂ ω - p) =
        (∑ ω, X e₁ ω * X e₂ ω) - p * (∑ ω, X e₁ ω) - p * (∑ ω, X e₂ ω) + p ^ 2 * N := by
      have : ∀ ω : Sample n, (X e₁ ω - p) * (X e₂ ω - p) =
          X e₁ ω * X e₂ ω - p * X e₁ ω - p * X e₂ ω + p ^ 2 := fun ω => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hexp, hprod, hsumX e₁, hsumX e₂]
    split_ifs <;> ring
  have hvar : ∑ ω : Sample n, (∑ e ∈ Ev, (X e ω - p)) ^ 2 =
      (Ev.card : ℝ) * p * (1 - p) * N := by
    calc ∑ ω : Sample n, (∑ e ∈ Ev, (X e ω - p)) ^ 2
        = ∑ ω : Sample n, ∑ e₁ ∈ Ev, ∑ e₂ ∈ Ev, (X e₁ ω - p) * (X e₂ ω - p) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ e₁ ∈ Ev, ∑ e₂ ∈ Ev, ∑ ω : Sample n, (X e₁ ω - p) * (X e₂ ω - p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
      _ = ∑ e₁ ∈ Ev, ∑ e₂ ∈ Ev, (if e₁ = e₂ then p * (1 - p) * N else 0) := by
          refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => hsumXX e₁ e₂
      _ = ∑ _e₁ ∈ Ev, (p * (1 - p) * N) := by
          refine Finset.sum_congr rfl fun e₁ he₁ => ?_
          simp [he₁]
      _ = (Ev.card : ℝ) * p * (1 - p) * N := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hvar_le : ∑ ω : Sample n, (∑ e ∈ Ev, (X e ω - p)) ^ 2 ≤ (d : ℝ) * N := by
    rw [hvar, hEv_card]
    have h1 : ((n - 1 : ℕ) : ℝ) * p ≤ (d : ℝ) := by
      simp only [p]
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      calc ((n - 1 : ℕ) : ℝ) * ((d : ℝ) / n)
          ≤ (n : ℝ) * ((d : ℝ) / n) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (d : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    have h2 : (1 - p) ≤ 1 := by linarith
    have h3 : 0 ≤ (1 - p) := by linarith
    have h4 : 0 ≤ ((n - 1 : ℕ) : ℝ) * p := by positivity
    calc ((n - 1 : ℕ) : ℝ) * p * (1 - p) * N
        ≤ ((n - 1 : ℕ) : ℝ) * p * 1 * N := by gcongr
      _ = ((n - 1 : ℕ) : ℝ) * p * N := by ring
      _ ≤ (d : ℝ) * N := by gcongr
  -- Now apply Markov on the squared deviation
  let Bad := Finset.univ.filter (fun ω : Sample n =>
      2 * d < ((randGraph n d ω).neighborFinset v).card)
  have hmarkov : (Bad.card : ℝ) * (d : ℝ) ^ 2 ≤ ∑ ω : Sample n, (∑ e ∈ Ev, (X e ω - p)) ^ 2 := by
    calc (Bad.card : ℝ) * (d : ℝ) ^ 2
        = ∑ _ω ∈ Bad, (d : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Bad, (∑ e ∈ Ev, (X e ω - p)) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hgt : 2 * d < ((randGraph n d ω).neighborFinset v).card := (Finset.mem_filter.mp hω).2
          have hgtR : (2 * d : ℝ) < (((randGraph n d ω).neighborFinset v).card : ℝ) := by
            exact_mod_cast hgt
          have hEvp : (Ev.card : ℝ) * p ≤ (d : ℝ) := by
            rw [hEv_card]
            simp only [p]
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
            calc ((n - 1 : ℕ) : ℝ) * ((d : ℝ) / n)
                ≤ (n : ℝ) * ((d : ℝ) / n) := mul_le_mul_of_nonneg_right this (by positivity)
              _ = (d : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
          have hsum_eq : ∑ e ∈ Ev, (X e ω - p) =
              (((randGraph n d ω).neighborFinset v).card : ℝ) - (Ev.card : ℝ) * p := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hdeg_eq ω]
          rw [hsum_eq]
          have hdiff : (d : ℝ) ≤ (((randGraph n d ω).neighborFinset v).card : ℝ) - (Ev.card : ℝ) * p := by
            linarith
          nlinarith
      _ ≤ ∑ ω : Sample n, (∑ e ∈ Ev, (X e ω - p)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => sq_nonneg _
  have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hcombined : (Bad.card : ℝ) * (d : ℝ) * (d : ℝ) ≤ N * (d : ℝ) := by
    calc (Bad.card : ℝ) * (d : ℝ) * (d : ℝ)
        = (Bad.card : ℝ) * (d : ℝ) ^ 2 := by ring
      _ ≤ (d : ℝ) * N := hmarkov.trans hvar_le
      _ = N * (d : ℝ) := by ring
  exact le_of_mul_le_mul_right hcombined hd_posR

/-- Markov bound on the number of samples with at least `5n/d` high-degree vertices. -/
private lemma card_bad_deg_le {n d : ℕ} (hn : 0 < n) (hd_pos : 0 < d) (hd : d ≤ n) :
    ((Finset.univ.filter (fun ω : Sample n =>
        5 * (n : ℝ) / d ≤ ((Finset.univ.filter (fun v : Fin n =>
          2 * d < ((randGraph n d ω).neighborFinset v).card)).card : ℝ))).card : ℝ) * 5 ≤
      (Fintype.card (Sample n) : ℝ) := by
  classical
  let BadV : Sample n → Finset (Fin n) := fun ω =>
    Finset.univ.filter (fun v : Fin n => 2 * d < ((randGraph n d ω).neighborFinset v).card)
  have hsum_deg : ∑ ω : Sample n, ((BadV ω).card : ℝ) ≤
      (n : ℝ) / d * (Fintype.card (Sample n) : ℝ) := by
    have hcomm : ∑ ω : Sample n, ((BadV ω).card : ℝ) =
        ∑ v : Fin n, ((Finset.univ.filter (fun ω : Sample n =>
          2 * d < ((randGraph n d ω).neighborFinset v).card)).card : ℝ) := by
      simp_rw [BadV, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [hcomm]
    have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    calc ∑ v : Fin n, ((Finset.univ.filter (fun ω : Sample n =>
            2 * d < ((randGraph n d ω).neighborFinset v).card)).card : ℝ)
        ≤ ∑ _v : Fin n, ((Fintype.card (Sample n) : ℝ) / d) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [le_div_iff₀ hd_posR]
          exact card_high_deg_vertex_le hn hd_pos hd v
      _ = (n : ℝ) / d * (Fintype.card (Sample n) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  let Bad2 := Finset.univ.filter (fun ω : Sample n => 5 * (n : ℝ) / d ≤ ((BadV ω).card : ℝ))
  have hmarkov : (Bad2.card : ℝ) * (5 * (n : ℝ) / d) ≤ ∑ ω : Sample n, ((BadV ω).card : ℝ) := by
    calc (Bad2.card : ℝ) * (5 * (n : ℝ) / d)
        = ∑ _ω ∈ Bad2, (5 * (n : ℝ) / d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Bad2, ((BadV ω).card : ℝ) :=
          Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Sample n, ((BadV ω).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => Nat.cast_nonneg _
  have hpos : (0 : ℝ) < (n : ℝ) / d := div_pos (by exact_mod_cast hn) (by exact_mod_cast hd_pos)
  have h1 : (Bad2.card : ℝ) * 5 * ((n : ℝ) / d) ≤ (Fintype.card (Sample n) : ℝ) * ((n : ℝ) / d) := by
    calc (Bad2.card : ℝ) * 5 * ((n : ℝ) / d)
        = (Bad2.card : ℝ) * (5 * (n : ℝ) / d) := by ring
      _ ≤ (n : ℝ) / d * (Fintype.card (Sample n) : ℝ) := hmarkov.trans hsum_deg
      _ = (Fintype.card (Sample n) : ℝ) * ((n : ℝ) / d) := by ring
  exact le_of_mul_le_mul_right h1 hpos

/-- Number of ordered injective cycles of length `L` (`3 ≤ L`) in `randGraph n d ω`. -/
private def cycleCountAt (n d L : ℕ) (ω : Sample n) : ℕ :=
  (Finset.univ.filter (fun f : Fin L → Fin n =>
    Function.Injective f ∧
    ∀ i : Fin L, (randGraph n d ω).Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (by
      have := i.2; omega)⟩))).card

/-- Expected number of ordered injective cycles of length `L ≥ 3` is at most `d^L`. -/
private lemma sum_cycleCountAt_le {n d L : ℕ} (hd : d ≤ n) (hL : 3 ≤ L) :
    ∑ ω : Sample n, (cycleCountAt n d L ω : ℝ) ≤
      (d : ℝ) ^ L * (Fintype.card (Sample n) : ℝ) := by
  classical
  have hLpos : 0 < L := by omega
  let nextIdx : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩
  have hcomm : ∑ ω : Sample n, (cycleCountAt n d L ω : ℝ) =
      ∑ f : Fin L → Fin n, ((Finset.univ.filter (fun ω : Sample n =>
        Function.Injective f ∧ ∀ i : Fin L, (randGraph n d ω).Adj (f i) (f (nextIdx i)))).card : ℝ) := by
    simp_rw [cycleCountAt, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  rw [hcomm]
  have hle_each : ∀ f : Fin L → Fin n,
      ((Finset.univ.filter (fun ω : Sample n =>
          Function.Injective f ∧ ∀ i : Fin L, (randGraph n d ω).Adj (f i) (f (nextIdx i)))).card : ℝ) ≤
        ((d : ℝ) / n) ^ L * (Fintype.card (Sample n) : ℝ) := by
    intro f
    by_cases hf : Function.Injective f
    · -- The L edges along f are pairwise distinct
      have hne_step : ∀ i : Fin L, f i ≠ f (nextIdx i) := by
        intro i heq
        have := hf heq
        have hval := congrArg Fin.val this
        simp only [nextIdx] at hval
        by_cases hlt : i.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have : i.1 + 1 = L := by omega
          rw [this, Nat.mod_self] at hval; omega
      let edgeOf : Fin L → EdgeIdx n := fun i => mkEdgeIdx (f i) (f (nextIdx i)) (hne_step i)
      have hedge_inj : Function.Injective edgeOf := by
        intro i j hij
        have hpair := congrArg Subtype.val hij
        simp only [edgeOf, mkEdgeIdx] at hpair
        have hcases : (f i = f j ∧ f (nextIdx i) = f (nextIdx j)) ∨
            (f i = f (nextIdx j) ∧ f (nextIdx i) = f j) := by
          split_ifs at hpair
          · exact Or.inl ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
          · exact Or.inr ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
          · exact Or.inr ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩
          · exact Or.inl ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩
        rcases hcases with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hf h1
        · exfalso
          have hi : i = nextIdx j := hf h1
          have hj : nextIdx i = j := hf h2
          have hv1 : i.1 = (j.1 + 1) % L := congrArg Fin.val hi
          have hv2 : (i.1 + 1) % L = j.1 := congrArg Fin.val hj
          have : (j.1 + 2) % L = j.1 := by
            have hstep : (j.1 + 2) % L = ((j.1 + 1) % L + 1) % L := by
              have h2eq : j.1 + 2 = (j.1 + 1) + 1 := rfl
              rw [h2eq, Nat.add_mod (j.1 + 1) 1 L, Nat.add_mod ((j.1 + 1) % L) 1 L, Nat.mod_mod]
            calc (j.1 + 2) % L = ((j.1 + 1) % L + 1) % L := hstep
              _ = (i.1 + 1) % L := by rw [hv1]
              _ = j.1 := hv2
          have hjlt := j.2
          by_cases h1' : j.1 + 2 < L
          · rw [Nat.mod_eq_of_lt h1'] at this; omega
          · have h2' : j.1 + 2 - L < L := by omega
            have hmod : (j.1 + 2) % L = j.1 + 2 - L := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2']
            rw [hmod] at this
            omega
      let S : Finset (EdgeIdx n) := Finset.univ.image edgeOf
      have hScard : S.card = L := by
        rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.filter (fun ω : Sample n =>
          Function.Injective f ∧ ∀ i : Fin L, (randGraph n d ω).Adj (f i) (f (nextIdx i))) ⊆
          Finset.univ.filter (fun ω : Sample n => ∀ e ∈ S, (ω e).1 < d) := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact (hω.2 i).2
      calc ((Finset.univ.filter (fun ω : Sample n =>
              Function.Injective f ∧ ∀ i : Fin L, (randGraph n d ω).Adj (f i) (f (nextIdx i)))).card : ℝ)
          ≤ ((Finset.univ.filter (fun ω : Sample n => ∀ e ∈ S, (ω e).1 < d)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = ((d : ℝ) / n) ^ L * (Fintype.card (Sample n) : ℝ) := by
            rw [card_sample_all_present hd S, hScard]
    · simp only [hf, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      positivity
  calc ∑ f : Fin L → Fin n, ((Finset.univ.filter (fun ω : Sample n =>
          Function.Injective f ∧ ∀ i : Fin L, (randGraph n d ω).Adj (f i) (f (nextIdx i)))).card : ℝ)
      ≤ ∑ _f : Fin L → Fin n, (((d : ℝ) / n) ^ L * (Fintype.card (Sample n) : ℝ)) :=
        Finset.sum_le_sum fun f _ => hle_each f
    _ = ((Fintype.card (Fin L → Fin n) : ℕ) : ℝ) * (((d : ℝ) / n) ^ L * (Fintype.card (Sample n) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (d : ℝ) ^ L * (Fintype.card (Sample n) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        by_cases hn : n = 0
        · subst hn; have hd0 : d = 0 := by omega
          subst hd0; simp [zero_pow (Nat.ne_of_gt hLpos)]
        · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          rw [div_pow]
          have : (n : ℝ) ^ L * ((d : ℝ) ^ L / (n : ℝ) ^ L * (Fintype.card (Sample n) : ℝ)) =
              (d : ℝ) ^ L * (Fintype.card (Sample n) : ℝ) := by
            field_simp
          linarith

/-- Total number of ordered injective cycles of length `3 ≤ L ≤ t`. -/
private def shortCycleCount (n d t : ℕ) (ω : Sample n) : ℕ :=
  ∑ L ∈ Finset.Icc 3 t, cycleCountAt n d L ω

private lemma card_bad_cycles_le {n d t : ℕ} (hd_pos : 0 < d) (hd : d ≤ n) :
    ((Finset.univ.filter (fun ω : Sample n =>
        5 * ((t * d ^ t + 1 : ℕ) : ℝ) ≤ (shortCycleCount n d t ω : ℝ))).card : ℝ) * 5 ≤
      (Fintype.card (Sample n) : ℝ) := by
  classical
  have hsum : ∑ ω : Sample n, (shortCycleCount n d t ω : ℝ) ≤
      ((t * d ^ t + 1 : ℕ) : ℝ) * (Fintype.card (Sample n) : ℝ) := by
    calc ∑ ω : Sample n, (shortCycleCount n d t ω : ℝ)
        = ∑ L ∈ Finset.Icc 3 t, ∑ ω : Sample n, (cycleCountAt n d L ω : ℝ) := by
          simp_rw [shortCycleCount, Nat.cast_sum]
          exact Finset.sum_comm
      _ ≤ ∑ L ∈ Finset.Icc 3 t, ((d : ℝ) ^ L * (Fintype.card (Sample n) : ℝ)) :=
          Finset.sum_le_sum fun L hL => sum_cycleCountAt_le hd (Finset.mem_Icc.mp hL).1
      _ ≤ ∑ _L ∈ Finset.Icc 3 t, ((d : ℝ) ^ t * (Fintype.card (Sample n) : ℝ)) := by
          refine Finset.sum_le_sum fun L hL => ?_
          have hLt : L ≤ t := (Finset.mem_Icc.mp hL).2
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 hLt) (Nat.cast_nonneg _)
      _ = ((Finset.Icc 3 t).card : ℝ) * ((d : ℝ) ^ t * (Fintype.card (Sample n) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((t * d ^ t + 1 : ℕ) : ℝ) * (Fintype.card (Sample n) : ℝ) := by
          have hcard : (Finset.Icc 3 t).card ≤ t := by
            rw [Nat.card_Icc]; omega
          have h1 : ((Finset.Icc 3 t).card : ℝ) * (d : ℝ) ^ t ≤ ((t * d ^ t + 1 : ℕ) : ℝ) := by
            push_cast
            have : ((Finset.Icc 3 t).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hcard
            nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) t]
          calc ((Finset.Icc 3 t).card : ℝ) * ((d : ℝ) ^ t * (Fintype.card (Sample n) : ℝ))
              = (((Finset.Icc 3 t).card : ℝ) * (d : ℝ) ^ t) * (Fintype.card (Sample n) : ℝ) := by ring
            _ ≤ ((t * d ^ t + 1 : ℕ) : ℝ) * (Fintype.card (Sample n) : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  let B : ℝ := ((t * d ^ t + 1 : ℕ) : ℝ)
  have hBpos : 0 < B := by positivity
  let Bad3 := Finset.univ.filter (fun ω : Sample n => 5 * B ≤ (shortCycleCount n d t ω : ℝ))
  have hmarkov : (Bad3.card : ℝ) * (5 * B) ≤ ∑ ω : Sample n, (shortCycleCount n d t ω : ℝ) := by
    calc (Bad3.card : ℝ) * (5 * B)
        = ∑ _ω ∈ Bad3, (5 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Bad3, (shortCycleCount n d t ω : ℝ) :=
          Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Sample n, (shortCycleCount n d t ω : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => Nat.cast_nonneg _
  have hcomb : (Bad3.card : ℝ) * 5 * B ≤ (Fintype.card (Sample n) : ℝ) * B := by
    calc (Bad3.card : ℝ) * 5 * B = (Bad3.card : ℝ) * (5 * B) := by ring
      _ ≤ B * (Fintype.card (Sample n) : ℝ) := hmarkov.trans hsum
      _ = (Fintype.card (Sample n) : ℝ) * B := by ring
  exact le_of_mul_le_mul_right hcomb hBpos

/-! ## Section 3: Existence of a high-`χ_f`, bounded-`χ`, locally 2-colorable building block -/

private lemma exists_good_graph (M : ℕ) (hM : 1 ≤ M) (t : ℕ) :
    let R := 2 * (16 * M ^ 2) + 1
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      (M : ℝ) ≤ G.fractionalChromaticNumber ∧
      (∃ c : V → Fin R, ∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∀ S : Finset V, S.card ≤ t →
        ∃ c : S → Fin 2, ∀ u v, (G.induce (S : Set V)).Adj u v → c u ≠ c v) := by
  classical
  set d : ℕ := 16 * M ^ 2
  set R : ℕ := 2 * d + 1
  have hd_ge16 : 16 ≤ d := by
    have : 1 ≤ M ^ 2 := one_le_pow₀ hM
    omega
  have hd_pos : 0 < d := by omega
  let q : ℕ := max (8 * M) (40 * (t * d ^ t + 1))
  let n : ℕ := 2 * M * q
  let k : ℕ := q + 1
  have hq_ge : 8 * M ≤ q := le_max_left _ _
  have hq_ge2 : 40 * (t * d ^ t + 1) ≤ q := le_max_right _ _
  have hn_ge_d : d ≤ n := by
    have : 16 * M ^ 2 = 2 * M * (8 * M) := by ring
    calc d = 2 * M * (8 * M) := this
      _ ≤ 2 * M * q := Nat.mul_le_mul_left _ hq_ge
      _ = n := rfl
  have hn_pos : 0 < n := by omega
  have hn_ge16 : 16 ≤ n := le_trans hd_ge16 hn_ge_d
  -- Bound Bad1 < |Ω| / 4
  let Bad1 := Finset.univ.filter (fun ω : Sample n =>
      ∃ A : Finset (Fin n), A.card = k ∧ (randGraph n d ω).IsIndepSet (A : Set (Fin n)))
  let Bad2 := Finset.univ.filter (fun ω : Sample n =>
      5 * (n : ℝ) / d ≤ ((Finset.univ.filter (fun v : Fin n =>
        2 * d < ((randGraph n d ω).neighborFinset v).card)).card : ℝ))
  let Bad3 := Finset.univ.filter (fun ω : Sample n =>
      5 * ((t * d ^ t + 1 : ℕ) : ℝ) ≤ (shortCycleCount n d t ω : ℝ))
  have hBad1 : (Bad1.card : ℝ) * 4 ≤ (Fintype.card (Sample n) : ℝ) := by
    have h1 := card_bad_indep_le (k := k) hn_pos hn_ge_d
    have hk_prod : k * (k - 1) / 2 * 2 = k * (k - 1) := by
      have heven : Even (k * (k - 1)) := Nat.even_mul_pred_self k
      exact Nat.div_mul_cancel heven.two_dvd
    have hexp_arg : (2 * n : ℝ) ≤ ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ) := by
      have hk1 : k - 1 = q := by omega
      have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) / 2 := by
        have h2 : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) := by
          rw [← hk1]
          exact_mod_cast (by rw [mul_comm]; exact hk_prod)
        linarith
      rw [hcast]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
      have hn_eq : (n : ℝ) = 2 * (M : ℝ) * (q : ℝ) := by push_cast [n]; ring
      have hd_eq : (d : ℝ) = 16 * (M : ℝ) ^ 2 := by push_cast [d]; ring
      have hk_eq : (k : ℝ) = (q : ℝ) + 1 := by push_cast [k]; ring
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
      have hq_pos : (0 : ℝ) < q := by
        have : 0 < q := by omega
        exact_mod_cast this
      rw [hn_eq, hd_eq, hk_eq]
      have hval : (16 * (M : ℝ) ^ 2 / (2 * (M : ℝ) * (q : ℝ))) * (((q : ℝ) + 1) * (q : ℝ) / 2) =
          4 * (M : ℝ) * ((q : ℝ) + 1) := by
        field_simp
        ring
      rw [hval]
      nlinarith
    have h2e : (2 : ℝ) ^ n * Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) ^ n := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hexp1 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hle_exp : Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) ≤
          Real.exp (- (2 * n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
      have h4n : (4 : ℝ) ^ n ≤ Real.exp (2 * n : ℝ) := by
        calc (4 : ℝ) ^ n ≤ (Real.exp 2) ^ n := pow_le_pow_left₀ (by norm_num) hexp2 n
          _ = Real.exp ((n : ℝ) * 2) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (2 * n : ℝ) := by ring_nf
      calc (2 : ℝ) ^ n * Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ n * Real.exp (- (2 * n : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_exp (by positivity)
        _ = (2 : ℝ) ^ n / Real.exp (2 * n : ℝ) := by rw [Real.exp_neg, div_eq_mul_inv]
        _ ≤ (2 : ℝ) ^ n / (4 : ℝ) ^ n := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4n
        _ = (1 / 2 : ℝ) ^ n := by
            rw [← div_pow]; norm_num
    have hhalf : (1 / 2 : ℝ) ^ n * 4 ≤ 1 := by
      calc (1 / 2 : ℝ) ^ n * 4
          ≤ (1 / 2 : ℝ) ^ 2 * 4 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ n)) (by norm_num)
        _ = 1 := by norm_num
    calc (Bad1.card : ℝ) * 4
        ≤ ((2 : ℝ) ^ n * Real.exp (- ((d : ℝ) / n) * ((k * (k - 1) / 2 : ℕ) : ℝ)) *
            (Fintype.card (Sample n) : ℝ)) * 4 := mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ ≤ ((1 / 2 : ℝ) ^ n * (Fintype.card (Sample n) : ℝ)) * 4 := by
          gcongr
      _ = ((1 / 2 : ℝ) ^ n * 4) * (Fintype.card (Sample n) : ℝ) := by ring
      _ ≤ 1 * (Fintype.card (Sample n) : ℝ) := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)
      _ = (Fintype.card (Sample n) : ℝ) := one_mul _
  have hBad2 : (Bad2.card : ℝ) * 5 ≤ (Fintype.card (Sample n) : ℝ) :=
    card_bad_deg_le hn_pos hd_pos hn_ge_d
  have hBad3 : (Bad3.card : ℝ) * 5 ≤ (Fintype.card (Sample n) : ℝ) :=
    card_bad_cycles_le hd_pos hn_ge_d
  -- Union bound: Bad1 ∪ Bad2 ∪ Bad3 has cardinality strictly less than |Sample n|
  have hposN : (0 : ℝ) < Fintype.card (Sample n) := by
    rw [card_sample_eq]
    exact_mod_cast Nat.pow_pos hn_pos
  have hunion : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) < (Fintype.card (Sample n) : ℝ) := by
    have hcard_u : (Bad1 ∪ Bad2 ∪ Bad3).card ≤ Bad1.card + Bad2.card + Bad3.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hcast : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
      exact_mod_cast hcard_u
    linarith
  have hne_good : (Finset.univ \ (Bad1 ∪ Bad2 ∪ Bad3)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Finset.univ ⊆ Bad1 ∪ Bad2 ∪ Bad3 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card this
    rw [Finset.card_univ] at hle
    have hleR : (Fintype.card (Sample n) : ℝ) ≤ ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) := by
      exact_mod_cast hle
    linarith
  obtain ⟨ω, hω⟩ := hne_good
  have hω_not : ω ∉ Bad1 ∪ Bad2 ∪ Bad3 := (Finset.mem_sdiff.mp hω).2
  have hnot1 : ω ∉ Bad1 := fun h => hω_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnot2 : ω ∉ Bad2 := fun h => hω_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot3 : ω ∉ Bad3 := fun h => hω_not (Finset.mem_union_right _ h)
  -- Extract properties of G0 = randGraph n d ω
  let G0 : SimpleGraph (Fin n) := randGraph n d ω
  have hG0_indep : ∀ A : Finset (Fin n), G0.IsIndepSet (A : Set (Fin n)) → A.card ≤ q := by
    intro A hA
    by_contra hgt
    have hge : k ≤ A.card := by omega
    obtain ⟨B, hBA, hBk⟩ := Finset.exists_subset_card_eq hge
    apply hnot1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, hBk, ?_⟩
    exact hA.mono (Finset.coe_subset.mpr hBA)
  let B1 : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => 2 * d < (G0.neighborFinset v).card)
  have hB1_lt : (B1.card : ℝ) < 5 * (n : ℝ) / d := by
    by_contra hge
    push Not at hge
    exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  have hcyc_lt : (shortCycleCount n d t ω : ℝ) < 5 * ((t * d ^ t + 1 : ℕ) : ℝ) := by
    by_contra hge
    push Not at hge
    exact hnot3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  -- Collect one vertex (f 0) from every ordered injective cycle of length 3 ≤ L ≤ t
  let cycVertsAt (L : ℕ) (hL : 0 < L) : Finset (Fin n) :=
    (Finset.univ.filter (fun f : Fin L → Fin n =>
      Function.Injective f ∧
      ∀ i : Fin L, G0.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩))).image (fun f => f ⟨0, hL⟩)
  have hcycVertsAt_le : ∀ L (hL : 0 < L), (cycVertsAt L hL).card ≤ cycleCountAt n d L ω := by
    intro L hL
    exact Finset.card_image_le
  let B2 : Finset (Fin n) := (Finset.Icc 3 t).attach.biUnion
    (fun ⟨L, hL⟩ => cycVertsAt L (by have := (Finset.mem_Icc.mp hL).1; omega))
  have hB2_le : B2.card ≤ shortCycleCount n d t ω := by
    calc B2.card
        ≤ ∑ x ∈ (Finset.Icc 3 t).attach,
            (cycVertsAt x.1 (by have := (Finset.mem_Icc.mp x.2).1; omega)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ (Finset.Icc 3 t).attach, cycleCountAt n d x.1 ω :=
          Finset.sum_le_sum fun x _ => hcycVertsAt_le x.1 _
      _ = shortCycleCount n d t ω := by
          unfold shortCycleCount
          exact Finset.sum_attach (Finset.Icc 3 t) (fun L => cycleCountAt n d L ω)
  let Del : Finset (Fin n) := B1 ∪ B2
  let Keep : Finset (Fin n) := Finset.univ \ Del
  -- Show |Keep| ≥ n / 2
  have hDel_le : (Del.card : ℝ) ≤ (n : ℝ) / 2 := by
    have hB1_bound : (B1.card : ℝ) ≤ 5 * (n : ℝ) / 16 := by
      have hd16R : (16 : ℝ) ≤ d := by exact_mod_cast hd_ge16
      have : 5 * (n : ℝ) / d ≤ 5 * (n : ℝ) / 16 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hd16R
      linarith
    have hB2_bound : (B2.card : ℝ) ≤ (n : ℝ) / 8 := by
      have h1 : (B2.card : ℝ) ≤ (shortCycleCount n d t ω : ℝ) := by exact_mod_cast hB2_le
      have h2 : 40 * ((t * d ^ t + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
      have h3 : (q : ℝ) ≤ (n : ℝ) := by
        have : q ≤ n := by
          have : 1 * q ≤ (2 * M) * q := Nat.mul_le_mul_right q (by omega)
          simpa using this
        exact_mod_cast this
      linarith
    have hu : (Del.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le B1 B2
    linarith
  have hKeep_ge : (n : ℝ) / 2 ≤ (Keep.card : ℝ) := by
    have h1 : Keep.card + Del.card = n := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) Del
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      exact this
    have h1R : (Keep.card : ℝ) + (Del.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
    linarith
  -- Define the induced subgraph G' on Keep
  let G' : SimpleGraph Keep := G0.induce (Keep : Set (Fin n))
  refine ⟨Keep, inferInstance, inferInstance, G', ?_, ?_, ?_⟩
  · -- (1) M ≤ G'.fractionalChromaticNumber
    have hKeep_pos : 0 < Fintype.card Keep := by
      rw [Fintype.card_coe]
      have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
      have : (0 : ℝ) < (Keep.card : ℝ) := by linarith
      exact_mod_cast this
    have hInd_pos : 0 < G'.indepNum := by
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hKeep_pos
      have h1 : G'.IsIndepSet (({v₀} : Finset Keep) : Set Keep) := by
        intro x hx y hy hxy
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      have := h1.card_le_indepNum
      simp at this
      omega
    have hInd_le : G'.indepNum ≤ q := by
      obtain ⟨I, hI_ind, hI_card⟩ := G'.exists_isNIndepSet_indepNum
      let I0 : Finset (Fin n) := I.image Subtype.val
      have hI0_ind : G0.IsIndepSet (I0 : Set (Fin n)) := by
        intro x hx y hy hxy hadj
        simp only [I0, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        exact hI_ind hu hv (fun h => hxy (congrArg Subtype.val h)) hadj
      have hI0_card : I0.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
      rw [← hI_card, ← hI0_card]
      exact hG0_indep I0 hI0_ind
    have hfrac := card_div_indepNum_le_fractionalChromaticNumber G' hInd_pos
    have hcard_eq : (Fintype.card Keep : ℝ) = (Keep.card : ℝ) := by
      exact_mod_cast Fintype.card_coe Keep
    have hInd_leR : (G'.indepNum : ℝ) ≤ (q : ℝ) := by exact_mod_cast hInd_le
    have hInd_posR : (0 : ℝ) < (G'.indepNum : ℝ) := by exact_mod_cast hInd_pos
    have hM_le : (M : ℝ) ≤ (Fintype.card Keep : ℝ) / (G'.indepNum : ℝ) := by
      rw [le_div_iff₀ hInd_posR, hcard_eq]
      have hn_eq : (n : ℝ) / 2 = (M : ℝ) * (q : ℝ) := by
        push_cast [n]; ring
      calc (M : ℝ) * (G'.indepNum : ℝ)
          ≤ (M : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hInd_leR (Nat.cast_nonneg _)
        _ = (n : ℝ) / 2 := hn_eq.symm
        _ ≤ (Keep.card : ℝ) := hKeep_ge
    exact hM_le.trans hfrac
  · -- (2) G' is R-colorable (max degree ≤ 2d)
    apply exists_coloring_of_maxDegree_le G' (2 * d)
    intro v
    have hv_notB1 : v.1 ∉ B1 := by
      have hv_notDel : v.1 ∉ Del := (Finset.mem_sdiff.mp v.2).2
      exact fun h => hv_notDel (Finset.mem_union_left _ h)
    have hdeg_le : (G0.neighborFinset v.1).card ≤ 2 * d := by
      by_contra hgt
      push Not at hgt
      exact hv_notB1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hsub : (G'.neighborFinset v).card ≤ (G0.neighborFinset v.1).card := by
      have hinj : (G'.neighborFinset v).card = ((G'.neighborFinset v).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      rw [hinj]
      refine Finset.card_le_card fun u hu => ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact (G0.mem_neighborFinset v.1 w.1).mpr ((G'.mem_neighborFinset v w).mp hw)
    exact hsub.trans hdeg_le
  · -- (3) Every S ⊆ Keep with |S| ≤ t is 2-colorable
    intro S hSt
    apply exists_two_coloring_of_no_short_cycles (G'.induce (S : Set Keep))
    intro L hL3 hLcard hcyc
    have hLt : L ≤ t := by
      calc L ≤ Fintype.card S := hLcard
        _ = S.card := Fintype.card_coe S
        _ ≤ t := hSt
    obtain ⟨_, f, hf_inj, hf_adj⟩ := hcyc
    let f0 : Fin L → Fin n := fun i => (f i).1.1
    have hf0_inj : Function.Injective f0 := fun a b hab =>
      hf_inj (Subtype.ext (Subtype.ext hab))
    have hf0_adj : ∀ i : Fin L, G0.Adj (f0 i) (f0 ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) :=
      fun i => hf_adj i
    have h0_mem_B2 : f0 ⟨0, by omega⟩ ∈ B2 := by
      refine Finset.mem_biUnion.mpr ⟨⟨L, Finset.mem_Icc.mpr ⟨hL3, hLt⟩⟩, Finset.mem_attach _ _, ?_⟩
      exact Finset.mem_image.mpr ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_inj, hf0_adj⟩, rfl⟩
    have h0_keep : f0 ⟨0, by omega⟩ ∈ Keep := (f ⟨0, by omega⟩).1.2
    exact (Finset.mem_sdiff.mp h0_keep).2 (Finset.mem_union_right _ h0_mem_B2)

/-! ## Section 4: Complete join of `ℓ` graphs -/

private def joinGraph {ℓ : ℕ} {V : Fin ℓ → Type} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i : Fin ℓ, V i) where
  Adj x y := if h : x.1 = y.1 then (G x.1).Adj x.2 (h ▸ y.2) else True
  symm := ⟨fun x y => by
    by_cases h : x.1 = y.1
    · rcases x with ⟨i, a⟩
      rcases y with ⟨j, b⟩
      dsimp only at h
      subst h
      simp only [↓reduceDIte]
      exact fun hab => (G i).symm.symm a b hab
    · have h' : y.1 ≠ x.1 := Ne.symm h
      simp [h, h']⟩
  loopless := ⟨fun x => by
    simp only [↓reduceDIte]
    exact (G x.1).loopless.irrefl x.2⟩

/-- Superadditivity of `fractionalChromaticNumber` under complete join. -/
private lemma sum_fractionalChromaticNumber_le_join {ℓ : ℕ} {V : Fin ℓ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) :
    ∑ i : Fin ℓ, (G i).fractionalChromaticNumber ≤ (joinGraph G).fractionalChromaticNumber := by
  classical
  refine le_csInf (fractionalColoringWeights_nonempty (joinGraph G)) ?_
  rintro t ⟨w, hw, rfl⟩
  let emb (i : Fin ℓ) : V i ↪ (Σ j : Fin ℓ, V j) :=
    ⟨fun v => ⟨i, v⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  let wi (i : Fin ℓ) : Finset (V i) → ℝ :=
    fun S => if S.Nonempty then w (S.map (emb i)) else 0
  have hwi : ∀ i : Fin ℓ, (G i).IsFractionalColoring (wi i) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · intro S
      simp only [wi]
      split_ifs
      · exact hw.nonneg _
      · exact le_rfl
    · intro S hS
      simp only [wi] at hS
      split_ifs at hS with hne
      · have hind := hw.indep _ hS
        intro u hu v hv huv hadj
        have h1 : (⟨i, u⟩ : Σ j, V j) ∈ (S.map (emb i) : Set (Σ j, V j)) :=
          Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, Finset.mem_coe.mp hu, rfl⟩)
        have h2 : (⟨i, v⟩ : Σ j, V j) ∈ (S.map (emb i) : Set (Σ j, V j)) :=
          Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, Finset.mem_coe.mp hv, rfl⟩)
        have hne' : (⟨i, u⟩ : Σ j, V j) ≠ ⟨i, v⟩ := fun h => huv (eq_of_heq (Sigma.mk.inj h).2)
        exact hind h1 h2 hne' (by simpa [joinGraph] using hadj)
      · exact absurd rfl hS
    · intro v
      have hcov := hw.cover ⟨i, v⟩
      -- Every T containing ⟨i, v⟩ with w T ≠ 0 is contained in slice i
      let sliceT := (Finset.univ : Finset (Finset (Σ j, V j))).filter
          (fun T => (⟨i, v⟩ : Σ j, V j) ∈ T ∧ ∀ x ∈ T, x.1 = i)
      have hcov_slice : ∑ T ∈ (Finset.univ : Finset (Finset (Σ j, V j))).filter
          (fun T => (⟨i, v⟩ : Σ j, V j) ∈ T), w T = ∑ T ∈ sliceT, w T := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro T hT
          simp only [sliceT, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          exact hT.1
        · intro T hT hTnot
          by_contra hw0
          apply hTnot
          have hmem : (⟨i, v⟩ : Σ j, V j) ∈ T := (Finset.mem_filter.mp hT).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, ?_⟩
          intro x hx
          by_contra hxi
          have hind := hw.indep T hw0
          have hne' : (⟨i, v⟩ : Σ j, V j) ≠ x := fun h => hxi (congrArg Sigma.fst h).symm
          exact hind hmem hx hne' (by simp [joinGraph, Ne.symm hxi])
      have hbij : ∑ T ∈ sliceT, w T =
          ∑ S ∈ (Finset.univ : Finset (Finset (V i))).filter (fun S => v ∈ S), wi i S := by
        symm
        refine Finset.sum_bij (fun S _ => S.map (emb i)) ?_ ?_ ?_ ?_
        · intro S hS
          have hvS : v ∈ S := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact Finset.mem_map.mpr ⟨v, hvS, rfl⟩
          · intro x hx
            obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
            rfl
        · intro S₁ _ S₂ _ h
          exact Finset.map_injective (emb i) h
        · intro T hT
          obtain ⟨_, hmem, hall⟩ := Finset.mem_filter.mp hT
          let S : Finset (V i) := Finset.univ.filter (fun u => (⟨i, u⟩ : Σ j, V j) ∈ T)
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩, ?_⟩
          ext ⟨j, u⟩
          simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and, emb]
          constructor
          · rintro ⟨a, ha, heq⟩
            exact heq ▸ ha
          · intro hju
            have hji : j = i := hall ⟨j, u⟩ hju
            subst hji
            exact ⟨u, hju, rfl⟩
        · intro S hS
          have hne : S.Nonempty := ⟨v, (Finset.mem_filter.mp hS).2⟩
          simp [wi, hne]
      rw [← hbij, ← hcov_slice]
      exact hcov
  have hchi_le : ∀ i : Fin ℓ, (G i).fractionalChromaticNumber ≤ ∑ S : Finset (V i), wi i S := by
    intro i
    exact csInf_le ⟨0, fun _ ht => fractionalColoringWeights_nonneg (G i) ht⟩ ⟨wi i, hwi i, rfl⟩
  -- Sum over all i is bounded by ∑ T, w T because nonempty slices are pairwise disjoint
  let imageSet (i : Fin ℓ) : Finset (Finset (Σ j, V j)) :=
    ((Finset.univ : Finset (Finset (V i))).filter Finset.Nonempty).image (fun S => S.map (emb i))
  have hsum_i : ∀ i : Fin ℓ, ∑ S : Finset (V i), wi i S = ∑ T ∈ imageSet i, w T := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty (wi i)]
    have hzero : ∑ S ∈ (Finset.univ : Finset (Finset (V i))).filter (fun S => ¬ S.Nonempty), wi i S = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hnot := (Finset.mem_filter.mp hS).2
      simp [wi, hnot]
    rw [hzero, add_zero]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun S hS => ?_
      simp [wi, (Finset.mem_filter.mp hS).2]
    · intro S₁ _ S₂ _ h
      exact Finset.map_injective (emb i) h
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin ℓ)) imageSet := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T hTi hTj
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hTi
    obtain ⟨S₂, hS₂, hEq⟩ := Finset.mem_image.mp hTj
    obtain ⟨v₁, hv₁⟩ := (Finset.mem_filter.mp hS₁).2
    have hmem : (⟨i, v₁⟩ : Σ k, V k) ∈ S₂.map (emb j) := by
      rw [hEq]
      exact Finset.mem_map.mpr ⟨v₁, hv₁, rfl⟩
    obtain ⟨v₂, _, hmk⟩ := Finset.mem_map.mp hmem
    exact hij (congrArg Sigma.fst hmk).symm
  calc ∑ i : Fin ℓ, (G i).fractionalChromaticNumber
      ≤ ∑ i : Fin ℓ, ∑ S : Finset (V i), wi i S := Finset.sum_le_sum fun i _ => hchi_le i
    _ = ∑ i : Fin ℓ, ∑ T ∈ imageSet i, w T := Finset.sum_congr rfl fun i _ => hsum_i i
    _ = ∑ T ∈ Finset.univ.biUnion imageSet, w T := by
        rw [Finset.sum_biUnion]
        intro i _ j _ hij
        exact hdisj (Set.mem_univ i) (Set.mem_univ j) hij
    _ ≤ ∑ T : Finset (Σ j, V j), w T :=
        Finset.sum_le_univ_sum_of_nonneg fun T => hw.nonneg T

/-- Upper bound on the Hall ratio of a complete join of `R` graphs with rapidly growing
local 2-colorability thresholds and global `R`-colorability. -/
private lemma hallRatio_join_le {R : ℕ} (hR : 0 < R) {V : Fin R → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i))
    (hcol : ∀ i : Fin R, ∃ c : V i → Fin R, ∀ u v, (G i).Adj u v → c u ≠ c v)
    (hlocal : ∀ i : Fin R, ∀ S : Finset (V i),
      S.card ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin R => j < i), Fintype.card (V j) →
      ∃ c : S → Fin 2, ∀ u v, ((G i).induce (S : Set (V i))).Adj u v → c u ≠ c v) :
    hallRatio (joinGraph G) ≤ 4 * (R : ℝ) := by
  classical
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨X, hXne, rfl⟩
  let H := (joinGraph G).induce (X : Set (Σ i, V i))
  have hH_pos : 0 < H.indepNum := by
    obtain ⟨x₀, hx₀⟩ := hXne
    have h1 : H.IsIndepSet (({⟨x₀, hx₀⟩} : Finset X) : Set X) := by
      intro a ha b hb hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hab
    have := h1.card_le_indepNum
    simp at this
    omega
  -- Slice X into X_i ⊆ V i
  let Xi (i : Fin R) : Finset (V i) := Finset.univ.filter (fun v => (⟨i, v⟩ : Σ j, V j) ∈ X)
  have hX_sum : X.card = ∑ i : Fin R, (Xi i).card := by
    have hpart : X = Finset.univ.biUnion (fun i : Fin R =>
        (Xi i).image (fun v => (⟨i, v⟩ : Σ j, V j))) := by
      ext ⟨i, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Xi, Finset.mem_filter,
        true_and]
      constructor
      · intro h; exact ⟨i, v, h, rfl⟩
      · rintro ⟨a, b, h, heq⟩; exact heq ▸ h
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hij (congrArg Sigma.fst heq).symm
  -- Any independent set of (G i).induce (Xi i) lifts to an independent set of H
  have hind_lift : ∀ i : Fin R, ((G i).induce (Xi i : Set (V i))).indepNum ≤ H.indepNum := by
    intro i
    obtain ⟨I, hI_ind, hI_card⟩ := ((G i).induce (Xi i : Set (V i))).exists_isNIndepSet_indepNum
    let f : Xi i → X := fun v => ⟨⟨i, v.1⟩, (Finset.mem_filter.mp v.2).2⟩
    have hf_inj : Function.Injective f := fun a b h => by
      have h1 := congrArg Subtype.val h
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj h1).2)
    let J : Finset X := I.image f
    have hJ_ind : H.IsIndepSet (J : Set X) := by
      intro a ha b hb hab hadj
      simp only [J, Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨v, hv, rfl⟩ := hb
      have huv : u ≠ v := fun h => hab (congrArg f h)
      exact hI_ind hu hv huv (by simpa [H, f, joinGraph] using hadj)
    rw [← hI_card, ← Finset.card_image_of_injective I hf_inj]
    exact hJ_ind.card_le_indepNum
  -- Sufficient to show X.card ≤ 4 * R * H.indepNum
  suffices hgoal : X.card ≤ 4 * R * H.indepNum by
    rw [div_le_iff₀ (by exact_mod_cast hH_pos)]
    have hR_cast : (X.card : ℝ) ≤ (4 * R * H.indepNum : ℕ) := by exact_mod_cast hgoal
    push_cast at hR_cast
    linarith
  let thresh (i : Fin R) : ℕ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin R => j < i), Fintype.card (V j)
  let Big : Finset (Fin R) := Finset.univ.filter (fun i => thresh i < (Xi i).card)
  by_cases hBig : Big.Nonempty
  · -- Case B: let k be the maximum index in Big
    let k : Fin R := Big.max' hBig
    have hk_mem : k ∈ Big := Finset.max'_mem Big hBig
    have hk_big : thresh k < (Xi k).card := (Finset.mem_filter.mp hk_mem).2
    have hsmall_after : ∀ j : Fin R, k < j → (Xi j).card ≤ thresh j := by
      intro j hkj
      by_contra hgt
      push Not at hgt
      have hj_mem : j ∈ Big := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hj_le : j ≤ k := Finset.le_max' Big j hj_mem
      exact not_lt.mpr hj_le hkj
    have hbefore_le : ∑ j ∈ Finset.univ.filter (fun j : Fin R => j < k), (Xi j).card ≤ thresh k := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact Finset.card_le_univ (Xi j)
    let afterSum : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin R => k < j), (Xi j).card
    have hsplit : X.card ≤ 2 * (Xi k).card + afterSum := by
      rw [hX_sum]
      have hpart : (Finset.univ : Finset (Fin R)) =
          Finset.univ.filter (fun j => j < k) ∪ {k} ∪ Finset.univ.filter (fun j => k < j) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j k with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h
      have hd1 : Disjoint (Finset.univ.filter (fun j : Fin R => j < k)) {k} := by
        simp
      have hd2 : Disjoint (Finset.univ.filter (fun j : Fin R => j < k) ∪ {k})
          (Finset.univ.filter (fun j : Fin R => k < j)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have hkj := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hlt | heq
        · exact lt_asymm (Finset.mem_filter.mp hlt).2 hkj
        · rw [Finset.mem_singleton.mp heq] at hkj; exact lt_irrefl _ hkj
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      omega
    by_cases hsub : X.card ≤ 4 * (Xi k).card
    · -- Subcase B1: |X_k| ≥ |X| / 4; use R-colorability of G_k
      obtain ⟨ck, hck⟩ := hcol k
      have hk_ind : (Xi k).card ≤ R * ((G k).induce (Xi k : Set (V k))).indepNum := by
        have := card_le_mul_indepNum_of_coloring (G := (G k).induce (Xi k : Set (V k)))
          (fun v : Xi k => ck v.1) (fun u v huv => hck u.1 v.1 huv)
        simpa using this
      calc X.card ≤ 4 * (Xi k).card := hsub
        _ ≤ 4 * (R * ((G k).induce (Xi k : Set (V k))).indepNum) := Nat.mul_le_mul_left 4 hk_ind
        _ = 4 * R * ((G k).induce (Xi k : Set (V k))).indepNum := by ring
        _ ≤ 4 * R * H.indepNum := Nat.mul_le_mul_left _ (hind_lift k)
    · -- Subcase B2: afterSum ≥ |X| / 2; use 2-colorability on each j > k
      have hafter_ge : X.card ≤ 2 * afterSum := by omega
      have hafter_le : afterSum ≤ R * (2 * H.indepNum) := by
        calc afterSum
            = ∑ j ∈ Finset.univ.filter (fun j : Fin R => k < j), (Xi j).card := rfl
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin R => k < j), (2 * H.indepNum) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hkj : k < j := (Finset.mem_filter.mp hj).2
              obtain ⟨cj, hcj⟩ := hlocal j (Xi j) (hsmall_after j hkj)
              have hj_ind := card_le_mul_indepNum_of_coloring cj hcj
              rw [Fintype.card_coe] at hj_ind
              exact hj_ind.trans (Nat.mul_le_mul_left 2 (hind_lift j))
          _ = (Finset.univ.filter (fun j : Fin R => k < j)).card * (2 * H.indepNum) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ R * (2 * H.indepNum) := by
              refine Nat.mul_le_mul_right _ ?_
              have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin R => k < j))
              rwa [Fintype.card_fin] at this
      calc X.card ≤ 2 * afterSum := hafter_ge
        _ ≤ 2 * (R * (2 * H.indepNum)) := Nat.mul_le_mul_left 2 hafter_le
        _ = 4 * R * H.indepNum := by ring
  · -- Case A: every i satisfies |X_i| ≤ thresh i, so every G_i[X_i] is 2-colorable
    have hall : ∀ i : Fin R, (Xi i).card ≤ thresh i := by
      intro i
      by_contra hgt
      push Not at hgt
      exact hBig ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
    have hX_le : X.card ≤ R * (2 * H.indepNum) := by
      rw [hX_sum]
      calc ∑ i : Fin R, (Xi i).card
          ≤ ∑ _i : Fin R, (2 * H.indepNum) := by
            refine Finset.sum_le_sum fun i _ => ?_
            obtain ⟨ci, hci⟩ := hlocal i (Xi i) (hall i)
            have hi_ind := card_le_mul_indepNum_of_coloring ci hci
            rw [Fintype.card_coe] at hi_ind
            exact hi_ind.trans (Nat.mul_le_mul_left 2 (hind_lift i))
        _ = R * (2 * H.indepNum) := by simp
    calc X.card ≤ R * (2 * H.indepNum) := hX_le
      _ ≤ 4 * R * H.indepNum := by nlinarith

/-! ## Section 5: Main theorems -/

/-- A packaged building-block graph for recursive construction of the sequence `G_0, ..., G_{R-1}`. -/
private structure GoodGraph (M R t : ℕ) where
  V : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  G : SimpleGraph V
  hfrac : (M : ℝ) ≤ @SimpleGraph.fractionalChromaticNumber V fintypeV decEqV G
  hcol : ∃ c : V → Fin R, ∀ u v, G.Adj u v → c u ≠ c v
  hlocal : ∀ S : Finset V, S.card ≤ t →
    ∃ c : S → Fin 2, ∀ u v, (G.induce (S : Set V)).Adj u v → c u ≠ c v

private noncomputable def buildGoodGraph (M : ℕ) (hM : 1 ≤ M) (t : ℕ) :
    GoodGraph M (2 * (16 * M ^ 2) + 1) t :=
  let h := exists_good_graph M hM t
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
   h.choose_spec.choose_spec.choose_spec.choose,
   h.choose_spec.choose_spec.choose_spec.choose_spec.1,
   h.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
   h.choose_spec.choose_spec.choose_spec.choose_spec.2.2⟩

/-- Build a prefix of `k` good graphs whose thresholds dominate the sum of previous sizes. -/
private noncomputable def buildSeq (M : ℕ) (hM : 1 ≤ M) :
    (k : ℕ) → { seq : Fin k → Sigma (fun t => GoodGraph M (2 * (16 * M ^ 2) + 1) t) //
      ∀ i : Fin k, (seq i).1 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
          @Fintype.card (seq j).2.V (seq j).2.fintypeV }
  | 0 => ⟨Fin.elim0, fun i => i.elim0⟩
  | k + 1 =>
    let prev := buildSeq M hM k
    let tot : ℕ := ∑ j : Fin k, @Fintype.card (prev.1 j).2.V (prev.1 j).2.fintypeV
    let next : GoodGraph M (2 * (16 * M ^ 2) + 1) tot := buildGoodGraph M hM tot
    let elem : Sigma (fun t => GoodGraph M (2 * (16 * M ^ 2) + 1) t) := ⟨tot, next⟩
    ⟨Fin.snoc (α := fun _ => Sigma (fun t => GoodGraph M (2 * (16 * M ^ 2) + 1) t)) prev.1 elem, fun i => by
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        dsimp only [elem, tot]
        refine Finset.sum_bij (fun (j : Fin k) _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩
        · intro a _ b _ h
          exact Fin.castSucc_injective k h
        · intro j hj
          have hlt : j < Fin.last k := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _
          have hsnoc : Fin.snoc (α := fun _ => Sigma (fun t => GoodGraph M (2 * (16 * M ^ 2) + 1) t))
              prev.1 elem j.castSucc = prev.1 j :=
            Fin.snoc_castSucc (α := fun _ => Sigma (fun t => GoodGraph M (2 * (16 * M ^ 2) + 1) t))
              elem prev.1 j
          rw [hsnoc]
      · intro i'
        simp only [Fin.snoc_castSucc, prev.2 i']
        refine Finset.sum_bij (fun (j : Fin k) _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩
        · intro a _ b _ h
          exact Fin.castSucc_injective k h
        · intro j hj
          have hlt : j < i'.castSucc := (Finset.mem_filter.mp hj).2
          have hjlt : j.1 < k := lt_trans hlt i'.2
          exact ⟨⟨j.1, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Fin.ext rfl⟩
        · intro j _
          have hsnoc : Fin.snoc (α := fun _ => Sigma (fun t => GoodGraph M (2 * (16 * M ^ 2) + 1) t))
              prev.1 elem j.castSucc = prev.1 j :=
            Fin.snoc_castSucc (α := fun _ => Sigma (fun t => GoodGraph M (2 * (16 * M ^ 2) + 1) t))
              elem prev.1 j
          rw [hsnoc]⟩

/--
**Unbounded ratio (Dvořák–Ossona de Mendez–Wu 2020; Blumenthal et al. 2022).**

For every $C$ there is a graph with $\chi_f(G) > C\,\rho(G)$.
-/
theorem hall_ratio_conjecture.variants.unbounded (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * hallRatio G < G.fractionalChromaticNumber := by
  classical
  let M : ℕ := max 1 (Int.toNat ⌈4 * C⌉ + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : 4 * C < (M : ℝ) := by
    have h1 : ⌈4 * C⌉ ≤ (Int.toNat ⌈4 * C⌉ : ℤ) := Int.self_le_toNat ⌈4 * C⌉
    have h2 : (4 * C : ℝ) ≤ (Int.toNat ⌈4 * C⌉ : ℝ) :=
      le_trans (Int.le_ceil (4 * C)) (by exact_mod_cast h1)
    have h3 : Int.toNat ⌈4 * C⌉ + 1 ≤ M := le_max_right _ _
    have h4 : (Int.toNat ⌈4 * C⌉ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h3
    linarith
  set R : ℕ := 2 * (16 * M ^ 2) + 1
  have hR_pos : 0 < R := by omega
  let seq := buildSeq M hM1 R
  let V : Fin R → Type := fun i => (seq.1 i).2.V
  let _ : ∀ i, Fintype (V i) := fun i => (seq.1 i).2.fintypeV
  let _ : ∀ i, DecidableEq (V i) := fun i => (seq.1 i).2.decEqV
  let G : ∀ i, SimpleGraph (V i) := fun i => (seq.1 i).2.G
  let J : SimpleGraph (Σ i : Fin R, V i) := joinGraph G
  refine ⟨Σ i : Fin R, V i, inferInstance, inferInstance, J, ?_⟩
  have hfrac : (R : ℝ) * (M : ℝ) ≤ J.fractionalChromaticNumber := by
    calc (R : ℝ) * (M : ℝ)
        = ∑ _i : Fin R, (M : ℝ) := by simp
      _ ≤ ∑ i : Fin R, (G i).fractionalChromaticNumber :=
          Finset.sum_le_sum fun i _ => (seq.1 i).2.hfrac
      _ ≤ J.fractionalChromaticNumber := sum_fractionalChromaticNumber_le_join G
  have hhall : hallRatio J ≤ 4 * (R : ℝ) := by
    refine hallRatio_join_le hR_pos G (fun i => (seq.1 i).2.hcol) ?_
    intro i S hS
    rw [← seq.2 i] at hS
    exact (seq.1 i).2.hlocal S hS
  have hhall_nonneg : 0 ≤ hallRatio J := hallRatio_nonneg J
  have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  by_cases hC : C ≤ 0
  · have h1 : C * hallRatio J ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hhall_nonneg
    have h2 : (0 : ℝ) < (R : ℝ) * (M : ℝ) := mul_pos hR_posR hM_posR
    linarith
  · push Not at hC
    have h1 : C * hallRatio J ≤ C * (4 * (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hhall (le_of_lt hC)
    have h2 : C * (4 * (R : ℝ)) < (R : ℝ) * (M : ℝ) := by nlinarith
    linarith

/--
**The Hall ratio conjecture (Harris 2019) — disproved.**

Harris conjectured that the fractional chromatic number is bounded by a constant multiple of the
Hall ratio: there is a constant $C$ with $\chi_f(G) \le C\,\rho(G)$ for every graph $G$. This
is **false**: Dvořák, Ossona de Mendez and Wu [DOW20] and, independently, Blumenthal, Lidický,
Martin, Norin, Pfender and Volec [BLMNPV22] constructed graphs with $\chi_f / \rho$
arbitrarily large.
-/
theorem hall_ratio_conjecture : ¬
    ∃ C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.fractionalChromaticNumber ≤ C * hallRatio G := by
  rintro ⟨C, hC⟩
  obtain ⟨V, _, _, G, hG⟩ := hall_ratio_conjecture.variants.unbounded C
  linarith [hC G]

end HallRatioConjecture
