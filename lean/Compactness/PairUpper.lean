import Compactness.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Individual and joint upper bounds for `J` and `K`

Self-contained formalization of Sections 2–7 of `compactness.tex`:
- Section 2: `K`-free orientation reduction and almost-regular subgraph extraction
  (inline Jiang–Seiver / Conlon–Janzer–Lee style regularization).
- Inline Ramsey bound `R(k, 3) ≤ k(k+1)/2` with light-pair and light-triple averaging.
- Section 3: Local incidence bound, dyadic block-tail bound, and `ex(n, K) = O(n^{4/3})`.
- Sections 4–6: Second count through a block, many `S_2` copies on distinct base triples,
  gluing without unintended intersections, and `ex(n, {J, K}) = O(n^{94/71})`.
- Section 7: Individual upper bound `ex(n, J) = O(n^{4/3})`.
-/

namespace Compactness

open Finset

/-! ### Elementary analytic and combinatorial helpers -/

section Helpers

private lemma cast_sSup_le_of_bound {S : Set ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ m ∈ S, (m : ℝ) ≤ B) :
    ((sSup S : ℕ) : ℝ) ≤ B := by
  by_cases hne : S.Nonempty
  · have hfloor : sSup S ≤ Nat.floor B := csSup_le hne fun m hm => Nat.le_floor (hle m hm)
    exact le_trans (Nat.cast_le.mpr hfloor) (Nat.floor_le hB)
  · have h0 : sSup S = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; rfl
    rw [h0, Nat.cast_zero]
    exact hB

private lemma weighted_cs {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * (b i) ^ 2) := by
  have hnonneg :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (sq_nonneg _)
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * (b i - b j) ^ 2 =
        2 * ((∑ i ∈ s, a i) * (∑ i ∈ s, a i * (b i) ^ 2) -
          (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i j, a i * a j * (b i - b j) ^ 2 =
        (a i * (b i) ^ 2) * a j + a i * (a j * (b j) ^ 2) -
          2 * ((a i * b i) * (a j * b j)) := fun i j => by ring
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

private lemma sq_sum_le_card_mul {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (∑ i ∈ s, b i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (b i) ^ 2 := by
  simpa using weighted_cs s (fun _ => (1 : ℝ)) b (fun _ _ => zero_le_one)

private lemma cube_sum_le_card_sq_mul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, (a i) ^ 3 := by
  by_cases hs : s.card = 0
  · simp [Finset.card_eq_zero.mp hs]
  · have hn : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    set y : ℝ := (∑ i ∈ s, a i) / (s.card : ℝ) with hy_def
    have hy : 0 ≤ y := div_nonneg (sum_nonneg ha) hn.le
    have hpt : ∀ i ∈ s, 3 * a i * y ^ 2 ≤ (a i) ^ 3 + 2 * y ^ 3 := fun i hi => by
      have hai := ha i hi
      nlinarith [sq_nonneg (a i - y)]
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
    have hleft : ∑ i ∈ s, 3 * a i * y ^ 2 = 3 * (s.card : ℝ) * y ^ 3 := by
      have hsy : ∑ i ∈ s, a i = (s.card : ℝ) * y := by
        rw [hy_def, mul_div_cancel₀ _ hn.ne']
      calc ∑ i ∈ s, 3 * a i * y ^ 2
          = 3 * (∑ i ∈ s, a i) * y ^ 2 := by
              rw [mul_sum, sum_mul]
        _ = 3 * (s.card : ℝ) * y ^ 3 := by rw [hsy]; ring
    have hny : (s.card : ℝ) * y ^ 3 ≤ ∑ i ∈ s, (a i) ^ 3 := by linarith
    have hpow : (∑ i ∈ s, a i) ^ 3 = (s.card : ℝ) ^ 3 * y ^ 3 := by
      rw [hy_def, div_pow, mul_div_cancel₀ _ (pow_ne_zero 3 hn.ne')]
    rw [hpow]
    nlinarith [sq_nonneg (s.card : ℝ)]

private lemma cube_sum_le_nat {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ s, a i) ^ 3 ≤ s.card ^ 2 * ∑ i ∈ s, (a i) ^ 3 := by
  have h := cube_sum_le_card_sq_mul s (fun i => (a i : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  exact_mod_cast h

private lemma sum_le_of_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (w : α → ℝ) (g : β → ℝ) (K : ℝ)
    (hf : ∀ a ∈ s, f a ∈ t)
    (hw : ∀ a ∈ s, w a ≤ g (f a))
    (hg : ∀ b ∈ t, 0 ≤ g b)
    (hfib : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ K) :
    ∑ a ∈ s, w a ≤ K * ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, w a
      ≤ ∑ a ∈ s, g (f a) := sum_le_sum hw
    _ = ∑ b ∈ t, ∑ a ∈ s.filter (fun a => f a = b), g (f a) := by
          rw [← Finset.sum_fiberwise_of_maps_to hf]
    _ ≤ ∑ b ∈ t, K * g b := by
          refine sum_le_sum fun b hb => ?_
          have hconst : ∑ a ∈ s.filter (fun a => f a = b), g (f a) =
              ((s.filter (fun a => f a = b)).card : ℝ) * g b := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
          rw [hconst]
          exact mul_le_mul_of_nonneg_right (hfib b hb) (hg b hb)
    _ = K * ∑ b ∈ t, g b := by rw [mul_sum]

private lemma card_le_of_fiber_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (g : β → ℕ)
    (hf : ∀ a ∈ s, f a ∈ t)
    (hfib : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ g b) :
    s.card ≤ ∑ b ∈ t, g b := by
  rw [Finset.card_eq_sum_card_fiberwise hf]
  exact sum_le_sum hfib

private lemma exists_large_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty) :
    ∃ b ∈ t, s.card ≤ t.card * (s.filter fun a => f a = b).card := by
  have hsum : s.card = ∑ b ∈ t, (s.filter fun a => f a = b).card :=
    Finset.card_eq_sum_card_fiberwise hf
  by_contra h
  push Not at h
  have hlt : ∑ b ∈ t, t.card * (s.filter fun a => f a = b).card <
      ∑ _b ∈ t, s.card := Finset.sum_lt_sum_of_nonempty ht h
  rw [← mul_sum, ← hsum, sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

private lemma rpow_le_of_pow_le {x M p : ℝ} (hx : 0 ≤ x)
    (hp : 0 < p) (h : x ^ p ≤ M) :
    x ≤ M ^ p⁻¹ := by
  calc x = (x ^ p) ^ p⁻¹ := by
          rw [← Real.rpow_mul hx, mul_inv_cancel₀ hp.ne', Real.rpow_one]
    _ ≤ M ^ p⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg hx p) h (inv_nonneg.mpr hp.le)

private lemma sum_geom_inv_sqrt2 (m : ℕ) :
    ∑ i ∈ range m, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i ≤ 4 := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hqsq : q ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq_lt : q < 3 / 4 := by nlinarith
  have hmul : ∀ k : ℕ, (∑ i ∈ range k, q ^ i) * (1 - q) = 1 - q ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; nlinarith [pow_succ q k]
  have hmulm := hmul m
  have hqm : 0 ≤ q ^ m := pow_nonneg hq0.le m
  nlinarith

private lemma exists_dyadic_nat (k : ℕ) {D : ℝ} (hD : 2 ≤ D) (hk : D ≤ (k : ℝ)) :
    ∃ i ∈ range (k + 1), D * (2 : ℝ) ^ i ≤ (k : ℝ) ∧ (k : ℝ) < D * (2 : ℝ) ^ (i + 1) := by
  classical
  have htop : (k : ℝ) < D * (2 : ℝ) ^ (k + 1) := by
    have hpow : k < 2 ^ (k + 1) :=
      lt_of_lt_of_le (Nat.lt_two_pow_self (n := k)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpowR : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hpow
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
    nlinarith
  have hex : ∃ i : ℕ, (k : ℝ) < D * (2 : ℝ) ^ (i + 1) := ⟨k, htop⟩
  let i := Nat.find hex
  have hi_hi : (k : ℝ) < D * (2 : ℝ) ^ (i + 1) := Nat.find_spec hex
  have hi_le : i ≤ k := Nat.find_min' hex htop
  have hi_lo : D * (2 : ℝ) ^ i ≤ (k : ℝ) := by
    cases hi0 : i with
    | zero => simpa using hk
    | succ j =>
        have hnot := Nat.find_min hex (m := j) (by omega)
        exact le_of_not_gt hnot
  exact ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi_le), hi_lo, hi_hi⟩

/-- Counting Boolean functions matching prescribed values on a finite set. -/
private lemma card_bool_fun_agree {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (target : V → Bool) :
    (univ.filter (fun f : V → Bool => ∀ v ∈ S, f v = target v)).card * 2 ^ S.card =
      Fintype.card (V → Bool) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [card_insert_of_notMem has, pow_succ, ← mul_assoc]
      let A := univ.filter (fun f : V → Bool => ∀ v ∈ insert a s, f v = target v)
      let B := univ.filter (fun f : V → Bool => (∀ v ∈ s, f v = target v) ∧ f a = !target a)
      let C := univ.filter (fun f : V → Bool => ∀ v ∈ s, f v = target v)
      have hcardAB : A.card = B.card := by
        refine Finset.card_bij (fun f _ => Function.update f a (!target a)) ?_ ?_ ?_
        · intro f hf
          simp only [A, B, mem_filter, mem_univ, true_and, mem_insert] at hf ⊢
          refine ⟨fun v hv => ?_, by simp⟩
          rw [Function.update_of_ne (fun h : v = a => has (h ▸ hv))]
          exact hf v (Or.inr hv)
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [A, mem_filter, mem_univ, true_and, mem_insert] at hf₁ hf₂
          funext v
          by_cases hv : v = a
          · subst hv; rw [hf₁ v (Or.inl rfl), hf₂ v (Or.inl rfl)]
          · have := congrFun heq v
            simpa [Function.update_of_ne hv] using this
        · intro g hg
          simp only [A, B, mem_filter, mem_univ, true_and, mem_insert] at hg ⊢
          refine ⟨Function.update g a (target a), ?_, ?_⟩
          · rintro v (rfl | hv)
            · simp
            · rw [Function.update_of_ne (fun h : v = a => has (h ▸ hv))]
              exact hg.1 v hv
          · funext v
            by_cases hv : v = a
            · subst hv; simp [hg.2]
            · simp [Function.update_of_ne hv]
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro f hfA hfB
        simp only [A, B, mem_filter, mem_univ, true_and, mem_insert] at hfA hfB
        have h1 := hfA a (Or.inl rfl)
        have h2 := hfB.2
        rw [h1] at h2
        cases hta : target a <;> rw [hta] at h2 <;> simp at h2
      have hunion : A ∪ B = C := by
        ext f
        simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro (h | h) v hv
          · exact h v (Or.inr hv)
          · exact h.1 v hv
        · intro h
          cases hfa : f a <;> cases hta : target a
          · left; rintro v (rfl | hv); exact hfa.trans hta.symm; exact h v hv
          · right; exact ⟨h, rfl⟩
          · right; exact ⟨h, rfl⟩
          · left; rintro v (rfl | hv); exact hfa.trans hta.symm; exact h v hv
      have h2 : A.card * 2 = C.card := by
        rw [← hunion, card_union_of_disjoint hdisj, hcardAB, mul_two]
      calc A.card * 2 ^ s.card * 2 = (A.card * 2) * 2 ^ s.card := by ring
        _ = C.card * 2 ^ s.card := by rw [h2]
        _ = Fintype.card (V → Bool) := ih

/-- Averaging yields a `a`-subset attaining at least the average value of `f`. -/
private lemma exists_subset_sum_ge {V : Type*} [DecidableEq V]
    (Y : Finset V) (f : V → ℕ) (a : ℕ) (ha : a ≤ Y.card) :
    ∃ Y' ∈ Y.powersetCard a, a * (∑ y ∈ Y, f y) ≤ Y.card * (∑ y ∈ Y', f y) := by
  cases a with
  | zero => exact ⟨∅, mem_powersetCard.mpr ⟨empty_subset _, rfl⟩, by simp⟩
  | succ a' =>
      have hb : 1 ≤ Y.card := by omega
      have hswap : ∑ Y' ∈ Y.powersetCard (a' + 1), ∑ y ∈ Y', f y =
          ∑ y ∈ Y, (Y.card - 1).choose a' * f y := by
        calc ∑ Y' ∈ Y.powersetCard (a' + 1), ∑ y ∈ Y', f y
            = ∑ Y' ∈ Y.powersetCard (a' + 1), ∑ y ∈ Y, if y ∈ Y' then f y else 0 := by
                refine sum_congr rfl fun Y' hY' => ?_
                rw [← sum_filter, filter_mem_eq_inter,
                  inter_eq_right.mpr (mem_powersetCard.mp hY').1]
          _ = ∑ y ∈ Y, ∑ Y' ∈ Y.powersetCard (a' + 1), if y ∈ Y' then f y else 0 := sum_comm
          _ = ∑ y ∈ Y, (Y.card - 1).choose a' * f y := by
                refine sum_congr rfl fun y hy => ?_
                rw [← sum_filter, sum_const, smul_eq_mul]
                congr 1
                have hbij : ((Y.powersetCard (a' + 1)).filter (fun Y' => y ∈ Y')).card =
                    ((Y.erase y).powersetCard a').card := by
                  refine Finset.card_bij (fun Y' _ => Y'.erase y) ?_ ?_ ?_
                  · intro Y' hY'
                    simp only [mem_filter, mem_powersetCard] at hY' ⊢
                    exact ⟨erase_subset_erase y hY'.1.1, by rw [card_erase_of_mem hY'.2, hY'.1.2]; omega⟩
                  · intro Y₁ hY₁ Y₂ hY₂ heq
                    rw [← insert_erase (mem_filter.mp hY₁).2,
                      ← insert_erase (mem_filter.mp hY₂).2, heq]
                  · intro Z hZ
                    simp only [mem_filter, mem_powersetCard] at hZ ⊢
                    have hyZ : y ∉ Z := fun h => (mem_erase.mp (hZ.1 h)).1 rfl
                    refine ⟨insert y Z, ⟨⟨?_, by rw [card_insert_of_notMem hyZ, hZ.2]⟩,
                      mem_insert_self _ _⟩, erase_insert hyZ⟩
                    intro z hz
                    rcases mem_insert.mp hz with rfl | hz'
                    · exact hy
                    · exact mem_of_mem_erase (hZ.1 hz')
                rw [hbij, card_powersetCard, card_erase_of_mem hy]
      have hchoose : Y.card * (Y.card - 1).choose a' =
          (a' + 1) * Y.card.choose (a' + 1) := by
        have h := Nat.add_one_mul_choose_eq (Y.card - 1) a'
        rw [Nat.sub_add_cancel hb] at h
        linarith
      have htot : ∑ _Y' ∈ Y.powersetCard (a' + 1), (a' + 1) * ∑ y ∈ Y, f y =
          ∑ Y' ∈ Y.powersetCard (a' + 1), Y.card * ∑ y ∈ Y', f y := by
        rw [sum_const, card_powersetCard, smul_eq_mul, ← mul_sum, hswap, ← mul_sum]
        calc Y.card.choose (a' + 1) * ((a' + 1) * ∑ y ∈ Y, f y)
            = ((a' + 1) * Y.card.choose (a' + 1)) * ∑ y ∈ Y, f y := by ring
          _ = (Y.card * (Y.card - 1).choose a') * ∑ y ∈ Y, f y := by rw [hchoose]
          _ = Y.card * ((Y.card - 1).choose a' * ∑ y ∈ Y, f y) := by ring
      have hne : (Y.powersetCard (a' + 1)).Nonempty :=
        Finset.card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos ha)
      exact Finset.exists_le_of_sum_le hne htot.le

end Helpers

/-! ### Inline Ramsey `R(k, 3)` and light pair/triple averaging -/

section Ramsey

private def HasClique {V : Type*} (R : V → V → Prop) (S : Finset V) (k : ℕ) : Prop :=
  ∃ T ⊆ S, T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → R u v

private def ramseyBound (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma ramsey_k_three {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (hsym : ∀ u v, R u v → R v u) :
    ∀ (k : ℕ) (S : Finset V), ramseyBound k ≤ S.card →
      HasClique R S k ∨
        ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
          u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ R u v ∧ ¬ R u w ∧ ¬ R v w := by
  classical
  intro k
  induction k with
  | zero =>
      intro S _
      exact Or.inl ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
      intro S hS
      have hstep : ramseyBound (k + 1) = ramseyBound k + (k + 1) := by
        simp only [ramseyBound]
        have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
        rw [h, Nat.add_mul_div_right _ _ (by omega)]
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      let S' := S.erase x
      let N := S'.filter (fun y => R x y)
      let M := S'.filter (fun y => ¬ R x y)
      have hNM : N.card + M.card = S'.card := Finset.card_filter_add_card_filter_not _
      have hS' : S'.card = S.card - 1 := card_erase_of_mem hx
      by_cases hN : ramseyBound k ≤ N.card
      · rcases ih N hN with ⟨T, hTN, hTcard, hTcl⟩ | ⟨u, hu, v, hv, w, hw, hrest⟩
        · left
          have hxT : x ∉ T := fun h => (mem_erase.mp (mem_filter.mp (hTN h)).1).1 rfl
          refine ⟨insert x T, ?_, by rw [card_insert_of_notMem hxT, hTcard], ?_⟩
          · intro z hz
            rcases mem_insert.mp hz with rfl | hz'
            · exact hx
            · exact mem_of_mem_erase (mem_filter.mp (hTN hz')).1
          · intro u hu v hv huv
            rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
            · exact (huv rfl).elim
            · exact (mem_filter.mp (hTN hv')).2
            · exact hsym _ _ (mem_filter.mp (hTN hu')).2
            · exact hTcl u hu' v hv' huv
        · right
          exact ⟨u, mem_of_mem_erase (mem_filter.mp hu).1,
            v, mem_of_mem_erase (mem_filter.mp hv).1,
            w, mem_of_mem_erase (mem_filter.mp hw).1, hrest⟩
      · have hM : k + 1 ≤ M.card := by omega
        by_cases hnon : ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ ¬ R u v
        · obtain ⟨u, hu, v, hv, huv, hRuv⟩ := hnon
          right
          have hu' := mem_filter.mp hu
          have hv' := mem_filter.mp hv
          exact ⟨x, hx, u, mem_of_mem_erase hu'.1, v, mem_of_mem_erase hv'.1,
            (mem_erase.mp hu'.1).1.symm, (mem_erase.mp hv'.1).1.symm, huv,
            hu'.2, hv'.2, hRuv⟩
        · left
          push Not at hnon
          obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hM
          refine ⟨T, fun z hz => mem_of_mem_erase (mem_filter.mp (hTM hz)).1, hTcard,
            fun u hu v hv huv => hnon u (hTM hu) v (hTM hv) huv⟩

private def lightPairs {V : Type*} [DecidableEq V] (R : V → V → Prop)
    [DecidableRel R] (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2)

private def lightTriples {V : Type*} [DecidableEq V] (R : V → V → Prop)
    [DecidableRel R] (S : Finset V) : Finset (V × V × V) :=
  (S ×ˢ S ×ˢ S).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      ¬ R t.1 t.2.1 ∧ ¬ R t.1 t.2.2 ∧ ¬ R t.2.1 t.2.2)

private lemma mul_choose_two {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k := by
  have h1 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h1
  have h2 := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h2
  calc n * (n - 1) * (n - 2).choose (k - 2)
      = n * ((n - 1) * (n - 2).choose (k - 2)) := by ring
    _ = n * ((n - 1).choose (k - 1) * (k - 1)) := by rw [h2]
    _ = (n * (n - 1).choose (k - 1)) * (k - 1) := by ring
    _ = (n.choose k * k) * (k - 1) := by rw [h1]
    _ = k * (k - 1) * n.choose k := by ring

private lemma mul_choose_three {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    n * (n - 1) * (n - 2) * (n - 3).choose (k - 3) =
      k * (k - 1) * (k - 2) * n.choose k := by
  have h12 := mul_choose_two (by omega : 2 ≤ k) hkn
  have h3 := Nat.add_one_mul_choose_eq (n - 3) (k - 3)
  rw [show n - 3 + 1 = n - 2 by omega, show k - 3 + 1 = k - 2 by omega] at h3
  calc n * (n - 1) * (n - 2) * (n - 3).choose (k - 3)
      = n * (n - 1) * ((n - 2) * (n - 3).choose (k - 3)) := by ring
    _ = n * (n - 1) * ((n - 2).choose (k - 2) * (k - 2)) := by rw [h3]
    _ = (n * (n - 1) * (n - 2).choose (k - 2)) * (k - 2) := by ring
    _ = (k * (k - 1) * n.choose k) * (k - 2) := by rw [h12]
    _ = k * (k - 1) * (k - 2) * n.choose k := by ring

private lemma card_lightPairs_ge {V : Type*} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (k : ℕ) (hk : 2 ≤ k)
    (S : Finset V) (hfree : ¬ HasClique R S k) (hS : k ≤ S.card) :
    S.card * (S.card - 1) ≤ k * (k - 1) * (lightPairs R S).card := by
  have hcover : S.powersetCard k ⊆
      (lightPairs R S).biUnion (fun p =>
        (S.powersetCard k).filter (fun T => p.1 ∈ T ∧ p.2 ∈ T)) := by
    intro T hT
    obtain ⟨hTS, hTc⟩ := mem_powersetCard.mp hT
    have hnot : ¬ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → R u v := fun h => hfree ⟨T, hTS, hTc, h⟩
    push Not at hnot
    obtain ⟨u, hu, v, hv, huv, hRuv⟩ := hnot
    exact mem_biUnion.mpr ⟨(u, v),
      mem_filter.mpr ⟨mem_product.mpr ⟨hTS hu, hTS hv⟩, huv, hRuv⟩,
      mem_filter.mpr ⟨hT, hu, hv⟩⟩
  have hle : S.card.choose k ≤ (lightPairs R S).card * (S.card - 2).choose (k - 2) := by
    calc S.card.choose k
        = (S.powersetCard k).card := (card_powersetCard _ _).symm
      _ ≤ ∑ p ∈ lightPairs R S,
            ((S.powersetCard k).filter (fun T => p.1 ∈ T ∧ p.2 ∈ T)).card :=
            le_trans (card_le_card hcover) card_biUnion_le
      _ ≤ ∑ _p ∈ lightPairs R S, (S.card - 2).choose (k - 2) := by
            refine sum_le_sum fun p hp => ?_
            have hp' := mem_filter.mp hp
            obtain ⟨hp1, hp2⟩ := mem_product.mp hp'.1
            have hne := hp'.2.1
            calc ((S.powersetCard k).filter (fun T => p.1 ∈ T ∧ p.2 ∈ T)).card
                ≤ (((S.erase p.1).erase p.2).powersetCard (k - 2)).card := by
                  refine card_le_card_of_injOn (fun T => (T.erase p.1).erase p.2) ?_ ?_
                  · intro T hT
                    simp only [mem_coe, mem_filter, mem_powersetCard] at hT ⊢
                    refine ⟨erase_subset_erase _ (erase_subset_erase _ hT.1.1), ?_⟩
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hT.2.2⟩),
                      card_erase_of_mem hT.2.1, hT.1.2, Nat.sub_sub]
                  · intro T₁ hT₁ T₂ hT₂ heq
                    dsimp only at heq
                    simp only [mem_coe, mem_filter] at hT₁ hT₂
                    have h1 : insert p.2 ((T₁.erase p.1).erase p.2) = T₁.erase p.1 :=
                      insert_erase (mem_erase.mpr ⟨hne.symm, hT₁.2.2⟩)
                    have h2 : insert p.2 ((T₂.erase p.1).erase p.2) = T₂.erase p.1 :=
                      insert_erase (mem_erase.mpr ⟨hne.symm, hT₂.2.2⟩)
                    rw [heq] at h1
                    have heq' : T₁.erase p.1 = T₂.erase p.1 := h1.symm.trans h2
                    rw [← insert_erase hT₁.2.1, ← insert_erase hT₂.2.1, heq']
              _ = (S.card - 2).choose (k - 2) := by
                  rw [card_powersetCard,
                    card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hp2⟩),
                    card_erase_of_mem hp1, Nat.sub_sub]
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hpos : 0 < (S.card - 2).choose (k - 2) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc S.card * (S.card - 1) * (S.card - 2).choose (k - 2)
      = k * (k - 1) * S.card.choose k := mul_choose_two hk hS
    _ ≤ k * (k - 1) * ((lightPairs R S).card * (S.card - 2).choose (k - 2)) :=
        Nat.mul_le_mul_left _ hle
    _ = k * (k - 1) * (lightPairs R S).card * (S.card - 2).choose (k - 2) := by ring

private lemma falling_pairs_le_light {V : Type*} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (k : ℕ) (hk : 2 ≤ k)
    (S : Finset V) (hfree : ¬ HasClique R S k) :
    S.card * (S.card - 1) ≤ k * S.card + k ^ 2 * (lightPairs R S).card := by
  by_cases hS : k ≤ S.card
  · have h := card_lightPairs_ge R k hk S hfree hS
    have hk2 : k * (k - 1) ≤ k ^ 2 := by nlinarith [Nat.sub_le k 1]
    nlinarith
  · have h1 : S.card * (S.card - 1) ≤ k * S.card := by nlinarith [Nat.sub_le S.card 1]
    omega

private lemma card_lightTriples_ge {V : Type*} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hsym : ∀ u v, R u v → R v u)
    (k : ℕ) (hk : 2 ≤ k) (S : Finset V) (hfree : ¬ HasClique R S k)
    (hS : ramseyBound k ≤ S.card) :
    S.card ^ 3 ≤ 5 * ramseyBound k ^ 3 * (lightTriples R S).card := by
  set r := ramseyBound k
  have hr3 : 3 ≤ r := by
    simp only [r, ramseyBound]
    have : 6 ≤ k * (k + 1) := by nlinarith
    omega
  have hcover : S.powersetCard r ⊆
      (lightTriples R S).biUnion (fun t =>
        (S.powersetCard r).filter (fun T => t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T)) := by
    intro T hT
    obtain ⟨hTS, hTc⟩ := mem_powersetCard.mp hT
    rcases ramsey_k_three R hsym k T hTc.ge with ⟨C, hCT, hCc, hCcl⟩ |
        ⟨u, hu, v, hv, w, hw, huv, huw, hvw, h1, h2, h3⟩
    · exact (hfree ⟨C, hCT.trans hTS, hCc, hCcl⟩).elim
    · exact mem_biUnion.mpr ⟨(u, v, w),
        mem_filter.mpr ⟨mem_product.mpr ⟨hTS hu, mem_product.mpr ⟨hTS hv, hTS hw⟩⟩,
          huv, huw, hvw, h1, h2, h3⟩,
        mem_filter.mpr ⟨hT, hu, hv, hw⟩⟩
  have hle : S.card.choose r ≤ (lightTriples R S).card * (S.card - 3).choose (r - 3) := by
    calc S.card.choose r
        = (S.powersetCard r).card := (card_powersetCard _ _).symm
      _ ≤ ∑ t ∈ lightTriples R S,
            ((S.powersetCard r).filter (fun T => t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T)).card :=
            le_trans (card_le_card hcover) card_biUnion_le
      _ ≤ ∑ _t ∈ lightTriples R S, (S.card - 3).choose (r - 3) := by
            refine sum_le_sum fun ⟨u, v, w⟩ ht => ?_
            simp only [lightTriples, mem_filter, mem_product] at ht
            obtain ⟨⟨hu, hv, hw⟩, huv, huw, hvw, _, _, _⟩ := ht
            calc ((S.powersetCard r).filter (fun T => u ∈ T ∧ v ∈ T ∧ w ∈ T)).card
                ≤ ((((S.erase u).erase v).erase w).powersetCard (r - 3)).card := by
                  refine card_le_card_of_injOn (fun T => ((T.erase u).erase v).erase w) ?_ ?_
                  · intro T hT
                    simp only [mem_coe, mem_filter, mem_powersetCard] at hT ⊢
                    refine ⟨erase_subset_erase _ (erase_subset_erase _
                      (erase_subset_erase _ hT.1.1)), ?_⟩
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, mem_erase.mpr ⟨huw.symm, hT.2.2.2⟩⟩),
                      card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hT.2.2.1⟩),
                      card_erase_of_mem hT.2.1, hT.1.2, Nat.sub_sub, Nat.sub_sub]
                  · intro T₁ hT₁ T₂ hT₂ heq
                    dsimp only at heq
                    simp only [mem_coe, mem_filter] at hT₁ hT₂
                    have hw1 : w ∈ (T₁.erase u).erase v :=
                      mem_erase.mpr ⟨hvw.symm, mem_erase.mpr ⟨huw.symm, hT₁.2.2.2⟩⟩
                    have hw2 : w ∈ (T₂.erase u).erase v :=
                      mem_erase.mpr ⟨hvw.symm, mem_erase.mpr ⟨huw.symm, hT₂.2.2.2⟩⟩
                    have e1 : (T₁.erase u).erase v = (T₂.erase u).erase v := by
                      rw [← insert_erase hw1, ← insert_erase hw2, heq]
                    have e2 : T₁.erase u = T₂.erase u := by
                      rw [← insert_erase (mem_erase.mpr ⟨huv.symm, hT₁.2.2.1⟩),
                        ← insert_erase (mem_erase.mpr ⟨huv.symm, hT₂.2.2.1⟩), e1]
                    rw [← insert_erase hT₁.2.1, ← insert_erase hT₂.2.1, e2]
              _ = (S.card - 3).choose (r - 3) := by
                  rw [card_powersetCard,
                    card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, mem_erase.mpr ⟨huw.symm, hw⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩),
                    card_erase_of_mem hu, Nat.sub_sub, Nat.sub_sub]
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hpos : 0 < (S.card - 3).choose (r - 3) := Nat.choose_pos (by omega)
  have hfall : S.card * (S.card - 1) * (S.card - 2) ≤
      r * (r - 1) * (r - 2) * (lightTriples R S).card := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc S.card * (S.card - 1) * (S.card - 2) * (S.card - 3).choose (r - 3)
        = r * (r - 1) * (r - 2) * S.card.choose r := mul_choose_three hr3 hS
      _ ≤ r * (r - 1) * (r - 2) * ((lightTriples R S).card * (S.card - 3).choose (r - 3)) :=
          Nat.mul_le_mul_left _ hle
      _ = r * (r - 1) * (r - 2) * (lightTriples R S).card * (S.card - 3).choose (r - 3) := by ring
  have hS3 : S.card ^ 3 ≤ 5 * (S.card * (S.card - 1) * (S.card - 2)) := by
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 3 := ⟨S.card - 3, by omega⟩
    rw [hm, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    nlinarith [sq_nonneg m]
  have hrle : r * (r - 1) * (r - 2) ≤ r ^ 3 := by
    have h1 : r - 1 ≤ r := Nat.sub_le r 1
    have h2 : r - 2 ≤ r := Nat.sub_le r 2
    calc r * (r - 1) * (r - 2) ≤ r * r * r := Nat.mul_le_mul (Nat.mul_le_mul_left r h1) h2
      _ = r ^ 3 := by ring
  calc S.card ^ 3 ≤ 5 * (S.card * (S.card - 1) * (S.card - 2)) := hS3
    _ ≤ 5 * (r * (r - 1) * (r - 2) * (lightTriples R S).card) := Nat.mul_le_mul_left 5 hfall
    _ ≤ 5 * (r ^ 3 * (lightTriples R S).card) :=
        Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ hrle)
    _ = 5 * r ^ 3 * (lightTriples R S).card := by ring

end Ramsey

/-! ### Inline Jiang–Seiver / CJL almost-regular subgraph extraction -/

section Regularization

private noncomputable def sdeg {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (u : V) : ℕ := by
  classical exact (S.filter (G.Adj u)).card

private noncomputable def sdirE {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ u ∈ S, sdeg G S u

private lemma sdeg_mono {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (u : V) :
    sdeg G S₁ u ≤ sdeg G S₂ u := by
  classical
  simp only [sdeg]
  exact card_le_card (filter_subset_filter _ h)

private lemma sdirE_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    sdirE G univ = 2 * G.edgeSet.ncard := by
  classical
  have h1 : sdirE G univ = ∑ u : V, G.degree u := by
    refine sum_congr rfl fun u _ => ?_
    simp only [sdeg, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]

private lemma sdirE_partition {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {X Y : Finset V} (hd : Disjoint X Y) :
    sdirE G (X ∪ Y) = sdirE G X + sdirE G Y + 2 * ∑ y ∈ Y, sdeg G X y := by
  classical
  have hsplit : ∀ u : V, sdeg G (X ∪ Y) u = sdeg G X u + sdeg G Y u := fun u => by
    simp only [sdeg, filter_union]
    exact card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd)
  have hcross : ∑ x ∈ X, sdeg G Y x = ∑ y ∈ Y, sdeg G X y := by
    simp only [sdeg, Finset.card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  simp only [sdirE, sum_union hd, hsplit, sum_add_distrib, hcross]
  ring

private lemma sdirE_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = sdirE G univ := by
  simp only [sdirE, sdeg, Finset.card_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
    by_cases h : G.Adj u v <;> simp [h]

private lemma sdirE_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {Z : Finset V} {v : V} (hv : v ∈ Z) :
    sdirE G Z = sdirE G (Z.erase v) + 2 * sdeg G Z v := by
  classical
  have hhd : Disjoint ({v} : Finset V) (Z.erase v) := disjoint_singleton_left.mpr (notMem_erase _ _)
  have hu : ({v} : Finset V) ∪ Z.erase v = Z := by rw [singleton_union, insert_erase hv]
  have hp := sdirE_partition G hhd
  rw [hu] at hp
  have hs0 : sdirE G {v} = 0 := by simp [sdirE, sdeg]
  have hcross : ∑ y ∈ Z.erase v, sdeg G {v} y = sdeg G Z v := by
    simp only [sdeg, Finset.card_filter, sum_singleton]
    rw [← Finset.card_filter, ← Finset.card_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha.symm⟩,
      fun ⟨hy, ha⟩ => ⟨⟨fun h => ha.ne h.symm, hy⟩, ha.symm⟩⟩
  omega

private lemma prune_min_deg {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (t : ℝ) (Y : Finset V) :
    ∃ W ⊆ Y, (∀ v ∈ W, t ≤ (sdeg G W v : ℝ)) ∧
      (sdirE G Y : ℝ) ≤ (sdirE G W : ℝ) + ((Y.card - W.card : ℕ) : ℝ) * (2 * t) := by
  suffices h : ∀ m (Y : Finset V), Y.card = m →
      ∃ W ⊆ Y, (∀ v ∈ W, t ≤ (sdeg G W v : ℝ)) ∧
        (sdirE G Y : ℝ) ≤ (sdirE G W : ℝ) + ((Y.card - W.card : ℕ) : ℝ) * (2 * t) from
    h Y.card Y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro Y hn
      by_cases hall : ∀ v ∈ Y, t ≤ (sdeg G Y v : ℝ)
      · exact ⟨Y, Subset.rfl, hall, by simp⟩
      · push Not at hall
        obtain ⟨v, hv, hlt⟩ := hall
        have hc : (Y.erase v).card < m := by rw [card_erase_of_mem hv]; have := Finset.card_pos.mpr ⟨v, hv⟩; omega
        obtain ⟨W, hWY, hWdeg, hWsum⟩ := ih _ hc (Y.erase v) rfl
        have hWsub : W ⊆ Y := hWY.trans (erase_subset _ _)
        have hcardle : W.card ≤ (Y.erase v).card := card_le_card hWY
        have hcardY : Y.card - W.card = (Y.erase v).card - W.card + 1 := by
          rw [card_erase_of_mem hv]
          have : 1 ≤ Y.card := Finset.card_pos.mpr ⟨v, hv⟩
          omega
        have herase : (sdirE G Y : ℝ) = (sdirE G (Y.erase v) : ℝ) + 2 * (sdeg G Y v : ℝ) := by
          exact_mod_cast sdirE_erase G hv
        refine ⟨W, hWsub, hWdeg, ?_⟩
        rw [hcardY, Nat.cast_add, Nat.cast_one]
        linarith

private noncomputable def regRatio (α : ℝ) : ℕ := 2 ^ (3 + Nat.ceil (3 / α))

private noncomputable def regConst (α : ℝ) : ℕ := 8 * regRatio α

private lemma regRatio_ge_eight (α : ℝ) : 8 ≤ regRatio α := by
  simp only [regRatio]
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (3 + Nat.ceil (3 / α)) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma regConst_pos (α : ℝ) : 1 ≤ regConst α := by
  have := regRatio_ge_eight α
  simp only [regConst]; omega

private lemma regRatio_rpow_ge {α : ℝ} (hα : 0 < α) :
    (2 : ℝ) ^ (3 + α) ≤ (regRatio α : ℝ) ^ α := by
  simp only [regRatio]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hceil : 3 / α ≤ (Nat.ceil (3 / α) : ℝ) := Nat.le_ceil _
  have h3 : 3 ≤ (Nat.ceil (3 / α) : ℝ) * α := (div_le_iff₀ hα).mp hceil
  push_cast
  nlinarith

private lemma regularize_induced {V : Type*} [DecidableEq V]
    {α : ℝ} (hα0 : 0 < α) (G : SimpleGraph V) (S : Finset V) (c : ℝ)
    (hc : 0 < c) (hS : S.Nonempty) (he : c * (S.card : ℝ) ^ (1 + α) ≤ (sdirE G S : ℝ)) :
    ∃ W : Finset V, ∃ d : ℕ,
      W ⊆ S ∧ W.Nonempty ∧
      (c / 8) * (W.card : ℝ) ^ α ≤ (d : ℝ) ∧
      ∀ v ∈ W, d ≤ sdeg G W v ∧ sdeg G W v ≤ regConst α * d := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
      set r := regRatio α
      have hr8 : 8 ≤ r := regRatio_ge_eight α
      have hrR : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
      have hn_pos : 0 < n := hn ▸ hS.card_pos
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      rw [hn] at he
      set eR : ℝ := (sdirE G S : ℝ)
      have he_pos : 0 < eR := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hnR _)) he
      set dR : ℝ := eR / (n : ℝ)
      have hdR_pos : 0 < dR := div_pos he_pos hnR
      have hdR_ge : c * (n : ℝ) ^ α ≤ dR := by
        rw [le_div_iff₀ hnR]
        calc c * (n : ℝ) ^ α * (n : ℝ)
            = c * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ α) := by rw [Real.rpow_one]; ring
          _ = c * (n : ℝ) ^ (1 + α) := by rw [← Real.rpow_add hnR]
          _ ≤ eR := he
      let X := S.filter (fun v => (r : ℝ) * dR ≤ (sdeg G S v : ℝ))
      let Y := S.filter (fun v => ¬ (r : ℝ) * dR ≤ (sdeg G S v : ℝ))
      have hdisj : Disjoint X Y := by
        rw [disjoint_left]; intro v hx hy; exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
      have hunion : X ∪ Y = S := by
        ext v; simp only [X, Y, mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hv => (em _).elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)⟩
      have hcardXY : X.card + Y.card = n := by rw [← card_union_of_disjoint hdisj, hunion, hn]
      have hX_bound : (X.card : ℝ) * ((r : ℝ) * dR) ≤ eR := by
        calc (X.card : ℝ) * ((r : ℝ) * dR)
            = ∑ _v ∈ X, (r : ℝ) * dR := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ X, (sdeg G S v : ℝ) := sum_le_sum fun v hv => (mem_filter.mp hv).2
          _ ≤ ∑ v ∈ S, (sdeg G S v : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
          _ = eR := by simp [eR, sdirE]
      have hX_le_n : (r : ℝ) * (X.card : ℝ) ≤ (n : ℝ) := by
        have h1 : ((r : ℝ) * (X.card : ℝ)) * dR ≤ (n : ℝ) * dR := by
          rw [show (n : ℝ) * dR = eR from mul_div_cancel₀ eR hnR.ne']
          linarith
        exact le_of_mul_le_mul_right h1 hdR_pos
      have hpart_nat := sdirE_partition G hdisj
      rw [hunion] at hpart_nat
      set cross := ∑ y ∈ Y, sdeg G X y
      have hpart : eR = (sdirE G X : ℝ) + (sdirE G Y : ℝ) + 2 * (cross : ℝ) := by
        simp only [eR, hpart_nat]; push_cast; rfl
      by_cases hcase1 : eR / 4 ≤ (sdirE G X : ℝ)
      · have hXne : X.Nonempty := by
          by_contra h
          rw [not_nonempty_iff_eq_empty.mp h] at hcase1
          simp [sdirE] at hcase1
          linarith
        have hXlt : X.card < n := by
          have : (X.card : ℝ) < (n : ℝ) := by nlinarith
          exact_mod_cast this
        have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
        have hr_pow : (4 : ℝ) ≤ (r : ℝ) ^ (1 + α) := by
          calc (4 : ℝ) ≤ (r : ℝ) := by linarith
            _ = (r : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (r : ℝ) ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hXe : c * (X.card : ℝ) ^ (1 + α) ≤ (sdirE G X : ℝ) := by
          have h1 : (r : ℝ) ^ (1 + α) * (X.card : ℝ) ^ (1 + α) ≤ (n : ℝ) ^ (1 + α) := by
            rw [← Real.mul_rpow (by linarith) hX_pos.le]
            exact Real.rpow_le_rpow (mul_nonneg (by linarith) hX_pos.le) hX_le_n (by linarith)
          have h2 : c * (r : ℝ) ^ (1 + α) * (X.card : ℝ) ^ (1 + α) ≤ eR := by
            nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
          have h3 : 4 * (X.card : ℝ) ^ (1 + α) ≤ (r : ℝ) ^ (1 + α) * (X.card : ℝ) ^ (1 + α) :=
            mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hX_pos.le _)
          nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
        obtain ⟨W, d, hWX, hWne, hd, hdeg⟩ := ih X.card hXlt X hXne hXe rfl
        exact ⟨W, d, hWX.trans (filter_subset _ _), hWne, hd, hdeg⟩
      · by_cases hcase2 : eR / 2 ≤ (sdirE G Y : ℝ)
        · obtain ⟨W, hWY, hWdeg, hWsum⟩ := prune_min_deg G (dR / 8) Y
          have hYle : (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast show Y.card ≤ n by omega
          have hdiff : ((Y.card - W.card : ℕ) : ℝ) ≤ (n : ℝ) :=
            le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) hYle
          have hloss : ((Y.card - W.card : ℕ) : ℝ) * (2 * (dR / 8)) ≤ eR / 4 := by
            calc ((Y.card - W.card : ℕ) : ℝ) * (2 * (dR / 8))
                ≤ (n : ℝ) * (2 * (dR / 8)) := mul_le_mul_of_nonneg_right hdiff (by linarith)
              _ = (n : ℝ) * dR / 4 := by ring
              _ = eR / 4 := by rw [mul_div_cancel₀ eR hnR.ne']
          have hWe_pos : 0 < (sdirE G W : ℝ) := by linarith
          have hWne : W.Nonempty := by
            by_contra h
            rw [not_nonempty_iff_eq_empty.mp h] at hWe_pos
            simp [sdirE] at hWe_pos
          let d := Nat.ceil (dR / 8)
          have hWS : W ⊆ S := hWY.trans (filter_subset _ _)
          have hWle : (W.card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show W.card ≤ n by rw [← hn]; exact card_le_card hWS)
          refine ⟨W, d, hWS, hWne, ?_, ?_⟩
          · calc (c / 8) * (W.card : ℝ) ^ α
                ≤ (c / 8) * (n : ℝ) ^ α :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (Nat.cast_nonneg _) hWle hα0.le) (by linarith)
              _ ≤ dR / 8 := by linarith
              _ ≤ (d : ℝ) := Nat.le_ceil _
          · intro v hv
            constructor
            · exact Nat.ceil_le.mpr (hWdeg v hv)
            · have hvY : ¬ (r : ℝ) * dR ≤ (sdeg G S v : ℝ) := (mem_filter.mp (hWY hv)).2
              have hmono : (sdeg G W v : ℝ) ≤ (sdeg G S v : ℝ) :=
                Nat.cast_le.mpr (sdeg_mono G hWS v)
              have hd_ge : dR / 8 ≤ (d : ℝ) := Nat.le_ceil _
              have hlt : (sdeg G W v : ℝ) ≤ (regConst α : ℝ) * (d : ℝ) := by
                simp only [regConst, Nat.cast_mul, Nat.cast_ofNat]
                nlinarith
              exact_mod_cast hlt
        · have hcase3 : eR / 4 ≤ 2 * (cross : ℝ) := by linarith
          have hXne : X.Nonempty := by
            by_contra h
            have hXe : X = ∅ := not_nonempty_iff_eq_empty.mp h
            have hc0 : cross = 0 := by simp [cross, hXe, sdeg]
            rw [hc0, Nat.cast_zero] at hcase3
            linarith
          have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
          have h8X : 8 * X.card ≤ n := by
            have : (8 : ℝ) * (X.card : ℝ) ≤ (n : ℝ) := by nlinarith
            exact_mod_cast this
          have hXY_le : X.card ≤ Y.card := by omega
          have hY_le_n : (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Y.card ≤ n by omega)
          obtain ⟨Y', hY'mem, hY'sum⟩ := exists_subset_sum_ge Y (sdeg G X) X.card hXY_le
          obtain ⟨hY'Y, hY'card⟩ := mem_powersetCard.mp hY'mem
          let U := X ∪ Y'
          have hdisj' : Disjoint X Y' := hdisj.mono_right hY'Y
          have hUcard : U.card = 2 * X.card := by
            rw [card_union_of_disjoint hdisj', hY'card, two_mul]
          have hUlt : U.card < n := by have := hXne.card_pos; omega
          have hUne : U.Nonempty := hXne.mono subset_union_left
          have hUe_ge_cross : 2 * ∑ y ∈ Y', sdeg G X y ≤ sdirE G U := by
            have := sdirE_partition G hdisj'
            change 2 * ∑ y ∈ Y', sdeg G X y ≤ sdirE G (X ∪ Y')
            omega
          have hsumR : (X.card : ℝ) * (cross : ℝ) ≤ (Y.card : ℝ) * ((∑ y ∈ Y', sdeg G X y : ℕ) : ℝ) := by
            exact_mod_cast hY'sum
          have hUe_ge1 : (X.card : ℝ) * (eR / 4) / (n : ℝ) ≤ (sdirE G U : ℝ) := by
            have h1 : (X.card : ℝ) * (eR / 4) ≤ (n : ℝ) * (2 * ((∑ y ∈ Y', sdeg G X y : ℕ) : ℝ)) := by
              have ha : (X.card : ℝ) * (eR / 4) ≤ 2 * ((X.card : ℝ) * (cross : ℝ)) := by
                nlinarith only [hX_pos, hcase3]
              have hb : (Y.card : ℝ) * (2 * ((∑ y ∈ Y', sdeg G X y : ℕ) : ℝ)) ≤
                  (n : ℝ) * (2 * ((∑ y ∈ Y', sdeg G X y : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hY_le_n (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
              linarith only [ha, hb, hsumR]
            have h2 : (X.card : ℝ) * (eR / 4) / (n : ℝ) ≤ 2 * ((∑ y ∈ Y', sdeg G X y : ℕ) : ℝ) :=
              (div_le_iff₀ hnR).mpr (by linarith only [h1])
            have h3 : 2 * ((∑ y ∈ Y', sdeg G X y : ℕ) : ℝ) ≤ (sdirE G U : ℝ) := by
              exact_mod_cast hUe_ge_cross
            linarith only [h2, h3]
          have hUe : c * (U.card : ℝ) ^ (1 + α) ≤ (sdirE G U : ℝ) := by
            have hpow_n : (r : ℝ) ^ α * (X.card : ℝ) ^ α ≤ (n : ℝ) ^ α := by
              rw [← Real.mul_rpow (by linarith) hX_pos.le]
              exact Real.rpow_le_rpow (mul_nonneg (by linarith) hX_pos.le) hX_le_n hα0.le
            have hpow_r : 4 * (2 : ℝ) ^ (1 + α) ≤ (r : ℝ) ^ α := by
              have hrp := regRatio_rpow_ge hα0
              have h4 : (4 : ℝ) * (2 : ℝ) ^ (1 + α) = (2 : ℝ) ^ (3 + α) := by
                calc (4 : ℝ) * (2 : ℝ) ^ (1 + α)
                    = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (1 + α) := by norm_num
                  _ = (2 : ℝ) ^ (2 + (1 + α)) := (Real.rpow_add (by norm_num) _ _).symm
                  _ = (2 : ℝ) ^ (3 + α) := by ring_nf
              linarith
            have hU_eq : (U.card : ℝ) ^ (1 + α) =
                (2 : ℝ) ^ (1 + α) * ((X.card : ℝ) * (X.card : ℝ) ^ α) := by
              rw [hUcard, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hX_pos.le,
                Real.rpow_add hX_pos, Real.rpow_one]
            have hstep1 : c * (U.card : ℝ) ^ (1 + α) ≤
                (c / 4) * ((r : ℝ) ^ α * (X.card : ℝ) * (X.card : ℝ) ^ α) := by
              rw [hU_eq]
              have hxpos : 0 ≤ (X.card : ℝ) * (X.card : ℝ) ^ α :=
                mul_nonneg hX_pos.le (Real.rpow_nonneg hX_pos.le _)
              have h1 := mul_le_mul_of_nonneg_right hpow_r hxpos
              have h2 := mul_le_mul_of_nonneg_left h1 hc.le
              linarith only [h2]
            have hstep2 : (c / 4) * ((r : ℝ) ^ α * (X.card : ℝ) * (X.card : ℝ) ^ α) ≤
                (X.card : ℝ) * (eR / 4) / (n : ℝ) := by
              have h1 : (c / 4) * (X.card : ℝ) * (n : ℝ) ^ α ≤ (X.card : ℝ) * (dR / 4) := by
                have := mul_le_mul_of_nonneg_left hdR_ge (div_nonneg hX_pos.le (by norm_num : (0 : ℝ) ≤ 4))
                linarith only [this]
              have hdn : (X.card : ℝ) * (dR / 4) = (X.card : ℝ) * (eR / 4) / (n : ℝ) := by
                simp only [dR]; ring
              have h2 := mul_le_mul_of_nonneg_left hpow_n
                (mul_nonneg (div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 4)) hX_pos.le)
              linarith only [h1, hdn, h2]
            linarith only [hstep1, hstep2, hUe_ge1]
          have hUS : U ⊆ S := union_subset (filter_subset _ _) (hY'Y.trans (filter_subset _ _))
          obtain ⟨W, d, hWU, hWne, hd, hdeg⟩ := ih U.card hUlt U hUne hUe rfl
          exact ⟨W, d, hWU.trans hUS, hWne, hd, hdeg⟩

end Regularization

/-! ### Bipartite graph helpers, templates `S_3`, `J`, `K`, and orientation reduction -/

section Templates

private noncomputable def nbrA {A B : Type*} [Fintype B] (G : BipGraph A B) (a : A) : Finset B := by
  classical exact univ.filter (fun b => G.adj a b)

private noncomputable def nbrB {A B : Type*} [Fintype A] (G : BipGraph A B) (b : B) : Finset A := by
  classical exact univ.filter (fun a => G.adj a b)

@[simp]
private lemma mem_nbrA {A B : Type*} [Fintype B] {G : BipGraph A B} {a : A} {b : B} :
    b ∈ nbrA G a ↔ G.adj a b := by
  classical simp [nbrA]

@[simp]
private lemma mem_nbrB {A B : Type*} [Fintype A] {G : BipGraph A B} {a : A} {b : B} :
    a ∈ nbrB G b ↔ G.adj a b := by
  classical simp [nbrB]

private lemma sum_card_nbrA_eq_nbrB {A B : Type*} [Fintype A] [Fintype B] (G : BipGraph A B) :
    ∑ a : A, (nbrA G a).card = ∑ b : B, (nbrB G b).card := by
  classical
  simp only [nbrA, nbrB, Finset.card_filter]
  exact sum_comm

/-- A bipartite graph on `(A, B)` is `OrientedS3Free` if it contains no copy of `S_3`
    with all three bases and all three centres in `A` (and nine subdivision vertices in `B`). -/
def OrientedS3Free {A B : Type*} (G : BipGraph A B) : Prop :=
  ¬ ∃ (base centre : Fin 3 → A) (sub : Fin 3 × Fin 3 → B),
      Function.Injective base ∧ Function.Injective centre ∧ Function.Injective sub ∧
      (∀ i j, base i ≠ centre j) ∧
      (∀ i j, G.adj (base i) (sub (i, j))) ∧
      (∀ i j, G.adj (centre j) (sub (i, j)))

private def copyJOfParts {A B : Type*} {G : BipGraph A B}
    (x₀ x₁ y z : A) (c₀ c₁ : Fin 2 → A) (lam : B) (s₀ s₁ : Fin 3 → Fin 2 → B)
    (hA : Function.Injective (fun
      | (0 : Fin 8) => x₀
      | 1 => x₁
      | 2 => y
      | 3 => z
      | 4 => c₀ 0
      | 5 => c₀ 1
      | 6 => c₁ 0
      | 7 => c₁ 1))
    (hB_lam : ∀ b c, s₀ b c ≠ lam ∧ s₁ b c ≠ lam)
    (hB_inj₀ : Function.Injective (fun p : Fin 3 × Fin 2 => s₀ p.1 p.2))
    (hB_inj₁ : Function.Injective (fun p : Fin 3 × Fin 2 => s₁ p.1 p.2))
    (hB_disj : ∀ b₀ c₀' b₁ c₁', s₀ b₀ c₀' ≠ s₁ b₁ c₁')
    (hlam₀ : G.adj x₀ lam) (hlam₁ : G.adj x₁ lam)
    (hs₀_c : ∀ b c, G.adj (c₀ c) (s₀ b c))
    (hs₁_c : ∀ b c, G.adj (c₁ c) (s₁ b c))
    (hs₀_b : ∀ c, G.adj x₀ (s₀ 0 c) ∧ G.adj y (s₀ 1 c) ∧ G.adj z (s₀ 2 c))
    (hs₁_b : ∀ c, G.adj x₁ (s₁ 0 c) ∧ G.adj y (s₁ 1 c) ∧ G.adj z (s₁ 2 c)) :
    graphJ.Copy G.toSimpleGraph := by
  let gA : Fin 8 → A := fun
    | 0 => x₀ | 1 => x₁ | 2 => y | 3 => z
    | 4 => c₀ 0 | 5 => c₀ 1 | 6 => c₁ 0 | 7 => c₁ 1
  let gB : Unit ⊕ Bool × Fin 3 × Fin 2 → B := fun
    | .inl () => lam
    | .inr (false, b, c) => s₀ b c
    | .inr (true, b, c) => s₁ b c
  let code : JVert → Fin 8 ⊕ (Unit ⊕ Bool × Fin 3 × Fin 2) := fun
    | .baseX false => .inl 0
    | .baseX true => .inl 1
    | .baseY => .inl 2
    | .baseZ => .inl 3
    | .joinV => .inr (.inl ())
    | .centre false ⟨0, _⟩ => .inl 4
    | .centre false ⟨1, _⟩ => .inl 5
    | .centre true ⟨0, _⟩ => .inl 6
    | .centre true ⟨1, _⟩ => .inl 7
    | .sub s b c => .inr (.inr (s, b, c))
  have hcode_inj : Function.Injective code := by
    intro u v huv
    rcases u with (_ | _) | _ | _ | _ | ⟨_ | _, ⟨_ | _ | _, hu⟩⟩ | ⟨_, _, _⟩ <;>
      rcases v with (_ | _) | _ | _ | _ | ⟨_ | _, ⟨_ | _ | _, hv⟩⟩ | ⟨_, _, _⟩ <;>
      first | rfl | omega | (simp only [code, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq] at huv; rcases huv with ⟨rfl, rfl, rfl⟩; rfl) |
        (simp only [code, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at huv; try omega)
  have hgB_inj : Function.Injective gB := by
    rintro (⟨⟩ | ⟨_ | _, b₁, c₁'⟩) (⟨⟩ | ⟨_ | _, b₂, c₂'⟩) h <;> dsimp only [gB] at h
    · rfl
    · exact ((hB_lam b₂ c₂').1 h.symm).elim
    · exact ((hB_lam b₂ c₂').2 h.symm).elim
    · exact ((hB_lam b₁ c₁').1 h).elim
    · have hp := hB_inj₀ (a₁ := (b₁, c₁')) (a₂ := (b₂, c₂')) h
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl
    · exact (hB_disj b₁ c₁' b₂ c₂' h).elim
    · exact ((hB_lam b₁ c₁').2 h).elim
    · exact (hB_disj b₂ c₂' b₁ c₁' h.symm).elim
    · have hp := hB_inj₁ (a₁ := (b₁, c₁')) (a₂ := (b₂, c₂')) h
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl
  let f : JVert → A ⊕ B := Sum.map gA gB ∘ code
  have hfinj : Function.Injective f := (Function.Injective.sumMap hA hgB_inj).comp hcode_inj
  have hfc : ∀ (s : Bool) (c : Fin 2),
      f (.centre s c) = .inl (if s then c₁ c else c₀ c) := by
    rintro (_ | _) ⟨_ | _ | _, hc⟩ <;> first | omega | rfl
  refine ⟨⟨f, ?_⟩, hfinj⟩
  rintro u v (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨s, p, q, hpq, rfl, rfl⟩)
  · exact hlam₀
  · exact hlam₁
  · exact hlam₀
  · exact hlam₁
  · rcases p with b | c | ⟨b, c⟩ <;> rcases q with b' | c' | ⟨b', c'⟩ <;>
      simp only [oneSubdivK3] at hpq
    · subst b; cases s <;> fin_cases b'
      · exact (hs₀_b c').1
      · exact (hs₀_b c').2.1
      · exact (hs₀_b c').2.2
      · exact (hs₁_b c').1
      · exact (hs₁_b c').2.1
      · exact (hs₁_b c').2.2
    · subst c; simp only [embS2InJ, hfc]; cases s
      · exact hs₀_c b' c'
      · exact hs₁_c b' c'
    · subst b; cases s <;> fin_cases b'
      · exact (hs₀_b c).1
      · exact (hs₀_b c).2.1
      · exact (hs₀_b c).2.2
      · exact (hs₁_b c).1
      · exact (hs₁_b c).2.1
      · exact (hs₁_b c).2.2
    · subst c; simp only [embS2InJ, hfc]; cases s
      · exact hs₀_c b c'
      · exact hs₁_c b c'

private lemma greedy_distinct_pick {B : Type*} [DecidableEq B]
    (m : ℕ) (S : Fin m → Finset B) (hS : ∀ i, m ≤ (S i).card) :
    ∃ f : Fin m → B, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ f : Fin k → B, Function.Injective f ∧ ∀ i : Fin k, f i ∈ S ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ by
    obtain ⟨f, hf, hmem⟩ := h m le_rfl
    exact ⟨f, hf, fun i => hmem i⟩
  intro k
  induction k with
  | zero => intro _; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
      intro hk
      obtain ⟨f, hf, hmem⟩ := ih (by omega)
      let used : Finset B := univ.image f
      have hused : used.card ≤ k := le_trans card_image_le (by simp)
      have hpos : 0 < (S ⟨k, hk⟩ \ used).card := by
        have := card_sdiff_add_card_inter (S ⟨k, hk⟩) used
        have hi : (S ⟨k, hk⟩ ∩ used).card ≤ used.card := card_le_card inter_subset_right
        have hs := hS ⟨k, hk⟩
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      obtain ⟨hbS, hbU⟩ := mem_sdiff.mp hb
      refine ⟨Fin.snoc f b, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hbU (mem_image.mpr ⟨j', mem_univ _, hij.symm⟩)).elim
        · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
          · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (hbU (mem_image.mpr ⟨i', mem_univ _, hij⟩)).elim
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hf hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa using hbS
        · simpa using hmem i'

private lemma bipartite_cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ (H : SimpleGraph V) (part : V → Bool),
      H ≤ G ∧
      (∀ u v, H.Adj u v → part u ≠ part v) ∧
      G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  let dirE : Finset (V × V) := univ.filter (fun p => G.Adj p.1 p.2)
  have hsum : dirE.card * Fintype.card (V → Bool) ≤
      ∑ f : V → Bool, 4 * (dirE.filter (fun p => f p.1 = false ∧ f p.2 = true)).card := by
    have hswap : ∑ f : V → Bool, (dirE.filter (fun p => f p.1 = false ∧ f p.2 = true)).card =
        ∑ p ∈ dirE, (univ.filter (fun f : V → Bool => f p.1 = false ∧ f p.2 = true)).card := by
      simp only [Finset.card_filter]; exact sum_comm
    rw [← mul_sum, hswap, mul_sum, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
    let S : Finset V := {p.1, p.2}
    let tgt : V → Bool := fun v => if v = p.1 then false else true
    have hSc : S.card = 2 := card_pair hne
    have hagree := card_bool_fun_agree S tgt
    rw [hSc] at hagree
    have heq : (univ.filter (fun f : V → Bool => f p.1 = false ∧ f p.2 = true)) =
        univ.filter (fun f : V → Bool => ∀ v ∈ S, f v = tgt v) := by
      ext f
      simp only [mem_filter, mem_univ, true_and, S, tgt, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩ v (rfl | rfl)
        · simpa using h1
        · simp [hne.symm, h2]
      · intro h
        exact ⟨by simpa using h p.1 (Or.inl rfl),
          by simpa [hne.symm] using h p.2 (Or.inr rfl)⟩
    rw [heq]; linarith
  rw [show dirE.card * Fintype.card (V → Bool) = ∑ _f : V → Bool, dirE.card by
    rw [sum_const, card_univ, smul_eq_mul, mul_comm]] at hsum
  obtain ⟨part, _, hpart⟩ := Finset.exists_le_of_sum_le univ_nonempty hsum
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ part u ≠ part v
      symm := ⟨fun _ _ ⟨ha, hp⟩ => ⟨ha.symm, hp.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hp⟩ => hp rfl⟩ }
  refine ⟨H, part, fun _ _ h => h.1, fun _ _ h => h.2, ?_⟩
  have hdirE : dirE.card = sdirE G univ := sdirE_eq_card_filter G
  have hH_ge : 2 * (dirE.filter (fun p => part p.1 = false ∧ part p.2 = true)).card ≤
      sdirE H univ := by
    let F₁ := dirE.filter (fun p => part p.1 = false ∧ part p.2 = true)
    let F₂ := dirE.filter (fun p => part p.1 = true ∧ part p.2 = false)
    have hd : Disjoint F₁ F₂ := by
      rw [disjoint_left]; intro p h1 h2
      simp only [F₁, F₂, mem_filter] at h1 h2; rw [h1.2.1] at h2; cases h2.2.1
    have hbij : F₁.card = F₂.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [F₁, F₂, dirE, mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
      · intro p q _ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
      · intro q hq; simp only [F₁, F₂, dirE, mem_filter, mem_univ, true_and] at hq ⊢
        exact ⟨(q.2, q.1), ⟨hq.1.symm, hq.2.2, hq.2.1⟩, rfl⟩
    have hsub : F₁ ∪ F₂ ⊆ univ.filter (fun p : V × V => H.Adj p.1 p.2) := by
      intro p hp
      simp only [F₁, F₂, dirE, H, mem_union, mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ <;> exact ⟨ha, by simp [h1, h2]⟩
    have hHc : (univ.filter (fun p : V × V => H.Adj p.1 p.2)).card = sdirE H univ :=
      sdirE_eq_card_filter H
    have hcle := card_le_card hsub
    rw [card_union_of_disjoint hd, ← hbij, hHc] at hcle
    change (dirE.filter (fun p => part p.1 = false ∧ part p.2 = true)).card +
      (dirE.filter (fun p => part p.1 = false ∧ part p.2 = true)).card ≤ sdirE H univ at hcle
    omega
  rw [sdirE_univ] at hdirE hH_ge
  omega

/-- Reusable `K`-free orientation reduction (Section 2 of `compactness.tex`):
    every `K`-free graph `G` has a bipartite subgraph `H ≤ G` with parts `part`
    retaining at least `2⁻¹⁷` of its edges such that `H` has no `S_3` placing
    `centre 0` in the `false` part (in particular, all bases and centres in the `false` part). -/
lemma reduce_K_free_to_oriented_S3_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hK : IsHFree graphK G) :
    ∃ (H : SimpleGraph V) (part : V → Bool),
      H ≤ G ∧
      (∀ u v, H.Adj u v → part u ≠ part v) ∧
      G.edgeSet.ncard ≤ 2 ^ 17 * H.edgeSet.ncard ∧
      ∀ (φ : (oneSubdivK3 3).Copy H), part (φ (Sum.inr (Sum.inl 0))) = true := by
  classical
  let Fails (u v : V) : Prop :=
    ∃ B : Finset V, B.card ≤ 13 ∧ u ∉ B ∧ v ∉ B ∧
      ¬ ∃ φ : (oneSubdivK3 3).Copy G,
          φ (Sum.inr (Sum.inl 0)) = u ∧ φ (Sum.inr (Sum.inr (0, 0))) = v ∧
          ∀ x, φ x ∉ B
  have hfail_or : ∀ u v, G.Adj u v → Fails u v ∨ Fails v u := by
    intro u v _
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hex0 : ∃ φ₀ : (oneSubdivK3 3).Copy G,
        φ₀ (Sum.inr (Sum.inl 0)) = u ∧ φ₀ (Sum.inr (Sum.inr (0, 0))) = v := by
      by_contra hn0
      apply h1
      refine ⟨∅, by simp, by simp, by simp, ?_⟩
      rintro ⟨φ, ha, hb, _⟩; exact hn0 ⟨φ, ha, hb⟩
    obtain ⟨φ₀, hφ0c, hφ0s⟩ := hex0
    let c0 : SubdivVert 3 := Sum.inr (Sum.inl 0)
    let s0 : SubdivVert 3 := Sum.inr (Sum.inr (0, 0))
    let rest : Finset (SubdivVert 3) := (univ.erase c0).erase s0
    have hrest_card : rest.card = 13 := by
      have hs0c0 : s0 ≠ c0 := by simp [s0, c0]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hs0c0, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ]
      decide
    let B₀ : Finset V := rest.image φ₀
    have hB0_card : B₀.card ≤ 13 := hrest_card ▸ card_image_le
    have huB0 : u ∉ B₀ := by
      intro hu
      obtain ⟨x, hx, hxu⟩ := mem_image.mp hu
      have hxc := φ₀.injective (hxu.trans hφ0c.symm)
      exact (mem_erase.mp (mem_erase.mp hx).2).1 hxc
    have hvB0 : v ∉ B₀ := by
      intro hv
      obtain ⟨x, hx, hxv⟩ := mem_image.mp hv
      have hxs := φ₀.injective (hxv.trans hφ0s.symm)
      exact (mem_erase.mp hx).1 hxs
    have hex1 : ∃ φ₁ : (oneSubdivK3 3).Copy G,
        φ₁ c0 = v ∧ φ₁ s0 = u ∧ ∀ x, φ₁ x ∉ B₀ := by
      by_contra hn1
      exact h2 ⟨B₀, hB0_card, hvB0, huB0, hn1⟩
    obtain ⟨φ₁, hφ1c, hφ1s, hφ1av⟩ := hex1
    let ψ : KVert → V := fun
      | .seam false => u
      | .seam true => v
      | .base false b => φ₀ (Sum.inl b)
      | .base true b => φ₁ (Sum.inl b)
      | .centre false k => φ₀ (Sum.inr (Sum.inl k.succ))
      | .centre true k => φ₁ (Sum.inr (Sum.inl k.succ))
      | .sub false p => φ₀ (Sum.inr (Sum.inr p.1))
      | .sub true p => φ₁ (Sum.inr (Sum.inr p.1))
    have hcomp0 : ∀ x, ψ (embS3InK false x) = φ₀ x := by
      rintro (b | ⟨_ | k, hk⟩ | p)
      · rfl
      · exact hφ0c.symm
      · rfl
      · simp only [embS3InK, Bool.not_false]; split_ifs with hp
        · subst hp; exact hφ0s.symm
        · rfl
    have hcomp1 : ∀ x, ψ (embS3InK true x) = φ₁ x := by
      rintro (b | ⟨_ | k, hk⟩ | p)
      · rfl
      · exact hφ1c.symm
      · rfl
      · simp only [embS3InK, Bool.not_true]; split_ifs with hp
        · subst hp; exact hφ1s.symm
        · rfl
    have hmem_rest : ∀ x : SubdivVert 3, x ≠ c0 → x ≠ s0 → φ₀ x ∈ B₀ := fun x hxc hxs =>
      mem_image.mpr ⟨x, mem_erase.mpr ⟨hxs, mem_erase.mpr ⟨hxc, mem_univ _⟩⟩, rfl⟩
    have huv_ne : u ≠ v := by
      rw [← hφ0c, ← hφ0s]; exact φ₀.injective.ne (by simp)
    have hψ_inj : Function.Injective ψ := by
      have aux01 : ∀ (x y : SubdivVert 3), x ≠ c0 → x ≠ s0 → φ₀ x ≠ φ₁ y := fun x y hxc hxs heq =>
        hφ1av y (heq ▸ hmem_rest x hxc hxs)
      have h0u : ∀ x, x ≠ c0 → φ₀ x ≠ u := fun x hx heq => hx (φ₀.injective (heq.trans hφ0c.symm))
      have h0v : ∀ x, x ≠ s0 → φ₀ x ≠ v := fun x hx heq => hx (φ₀.injective (heq.trans hφ0s.symm))
      have h1v : ∀ x, x ≠ c0 → φ₁ x ≠ v := fun x hx heq => hx (φ₁.injective (heq.trans hφ1c.symm))
      have h1u : ∀ x, x ≠ s0 → φ₁ x ≠ u := fun x hx heq => hx (φ₁.injective (heq.trans hφ1s.symm))
      intro a b hab
      rcases a with wa | ⟨sa, ba⟩ | ⟨sa, ca⟩ | ⟨sa, pa, hpa⟩ <;>
        rcases b with wb | ⟨sb, bb⟩ | ⟨sb, cb⟩ | ⟨sb, pb, hpb⟩
      · cases wa <;> cases wb <;> simp only [ψ] at hab
        · rfl
        · exact (huv_ne hab).elim
        · exact (huv_ne hab.symm).elim
        · rfl
      · cases wa <;> cases sb <;> simp only [ψ] at hab
        · exact (h0u _ (by simp [c0]) hab.symm).elim
        · exact (h1u _ (by simp [s0]) hab.symm).elim
        · exact (h0v _ (by simp [s0]) hab.symm).elim
        · exact (h1v _ (by simp [c0]) hab.symm).elim
      · cases wa <;> cases sb <;> simp only [ψ] at hab
        · exact (h0u _ (by simp [c0]) hab.symm).elim
        · exact (h1u _ (by simp [s0]) hab.symm).elim
        · exact (h0v _ (by simp [s0]) hab.symm).elim
        · exact (h1v _ (by simp [c0]) hab.symm).elim
      · cases wa <;> cases sb <;> simp only [ψ] at hab
        · exact (h0u _ (by simp [c0]) hab.symm).elim
        · exact (h1u _ (by simp [s0, hpb]) hab.symm).elim
        · exact (h0v _ (by simp [s0, hpb]) hab.symm).elim
        · exact (h1v _ (by simp [c0]) hab.symm).elim
      · cases sa <;> cases wb <;> simp only [ψ] at hab
        · exact (h0u _ (by simp [c0]) hab).elim
        · exact (h0v _ (by simp [s0]) hab).elim
        · exact (h1u _ (by simp [s0]) hab).elim
        · exact (h1v _ (by simp [c0]) hab).elim
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · have := φ₀.injective hab; injection this with h; rw [h]
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab.symm).elim
        · have := φ₁.injective hab; injection this with h; rw [h]
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · exact (by cases φ₀.injective hab)
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab.symm).elim
        · exact (by cases φ₁.injective hab)
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · exact (by cases φ₀.injective hab)
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0, hpb]) hab.symm).elim
        · exact (by cases φ₁.injective hab)
      · cases sa <;> cases wb <;> simp only [ψ] at hab
        · exact (h0u _ (by simp [c0]) hab).elim
        · exact (h0v _ (by simp [s0]) hab).elim
        · exact (h1u _ (by simp [s0]) hab).elim
        · exact (h1v _ (by simp [c0]) hab).elim
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · exact (by cases φ₀.injective hab)
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab.symm).elim
        · exact (by cases φ₁.injective hab)
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · have := φ₀.injective hab
          simp only [Sum.inr.injEq, Sum.inl.injEq] at this
          rw [Fin.succ_inj.mp this]
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab.symm).elim
        · have := φ₁.injective hab
          simp only [Sum.inr.injEq, Sum.inl.injEq] at this
          rw [Fin.succ_inj.mp this]
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · exact (by cases φ₀.injective hab)
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0, hpb]) hab.symm).elim
        · exact (by cases φ₁.injective hab)
      · cases sa <;> cases wb <;> simp only [ψ] at hab
        · exact (h0u _ (by simp [c0]) hab).elim
        · exact (h0v _ (by simp [s0, hpa]) hab).elim
        · exact (h1u _ (by simp [s0, hpa]) hab).elim
        · exact (h1v _ (by simp [c0]) hab).elim
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · exact (by cases φ₀.injective hab)
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0, hpa]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab.symm).elim
        · exact (by cases φ₁.injective hab)
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · exact (by cases φ₀.injective hab)
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0, hpa]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0]) hab.symm).elim
        · exact (by cases φ₁.injective hab)
      · cases sa <;> cases sb <;> simp only [ψ] at hab
        · have := φ₀.injective hab
          simp only [Sum.inr.injEq] at this
          subst this; rfl
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0, hpa]) hab).elim
        · exact (aux01 _ _ (by simp [c0]) (by simp [s0, hpb]) hab.symm).elim
        · have := φ₁.injective hab
          simp only [Sum.inr.injEq] at this
          subst this; rfl
    refine hK.false ⟨⟨ψ, ?_⟩, hψ_inj⟩
    rintro a b ⟨s, x, y, hxy, rfl, rfl⟩
    cases s
    · rw [hcomp0, hcomp0]; exact φ₀.toHom.map_rel hxy
    · rw [hcomp1, hcomp1]; exact φ₁.toHom.map_rel hxy
  -- Step 1: bipartite cut retaining at least half the edges
  obtain ⟨H₀, p₀, hH₀G, hH₀p, hH₀e⟩ := bipartite_cut G
  let E₀ : Finset (V × V) := univ.filter (fun e => H₀.Adj e.1 e.2 ∧ p₀ e.1 = false ∧ p₀ e.2 = true)
  have hE0_card : H₀.edgeSet.ncard ≤ E₀.card := by
    have h1 := sdirE_univ H₀
    have h2 : sdirE H₀ univ = 2 * E₀.card := by
      let E₀' := univ.filter (fun e : V × V => H₀.Adj e.1 e.2 ∧ p₀ e.1 = true ∧ p₀ e.2 = false)
      have hd : Disjoint E₀ E₀' := by
        rw [disjoint_left]; intro e h1' h2'
        simp only [E₀, E₀', mem_filter] at h1' h2'; rw [h1'.2.2.1] at h2'; cases h2'.2.2.1
      have hbij : E₀.card = E₀'.card := by
        refine card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
        · intro e he; simp only [E₀, E₀', mem_filter, mem_univ, true_and] at he ⊢
          exact ⟨he.1.symm, he.2.2, he.2.1⟩
        · intro a b _ _ h; rcases Prod.mk.inj h with ⟨ha, hb⟩; exact Prod.ext hb ha
        · intro e he; simp only [E₀, E₀', mem_filter, mem_univ, true_and] at he ⊢
          exact ⟨(e.2, e.1), ⟨he.1.symm, he.2.2, he.2.1⟩, rfl⟩
      have hu : E₀ ∪ E₀' = univ.filter (fun e : V × V => H₀.Adj e.1 e.2) := by
        ext e; simp only [E₀, E₀', mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro ha
          have hp := hH₀p e.1 e.2 ha
          cases h1' : p₀ e.1 <;> cases h2' : p₀ e.2 <;> simp_all
      have hs : (univ.filter (fun e : V × V => H₀.Adj e.1 e.2)).card = sdirE H₀ univ :=
        sdirE_eq_card_filter H₀
      rw [← hs, ← hu, card_union_of_disjoint hd, hbij, two_mul]
    omega
  -- Step 2: orient in a failing direction and keep the majority direction
  let Efwd := E₀.filter (fun e => Fails e.1 e.2)
  let Ebwd := (E₀.filter (fun e => Fails e.2 e.1)).image Prod.swap
  have hcov : E₀.card ≤ Efwd.card + Ebwd.card := by
    have hsub : E₀ ⊆ Efwd ∪ E₀.filter (fun e => Fails e.2 e.1) := by
      intro e he
      have ha : G.Adj e.1 e.2 := hH₀G (mem_filter.mp he).2.1
      rcases hfail_or e.1 e.2 ha with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, h⟩)
    have hbi : Ebwd.card = (E₀.filter (fun e => Fails e.2 e.1)).card :=
      card_image_of_injective _ Prod.swap_injective
    linarith [card_le_card hsub, card_union_le Efwd (E₀.filter (fun e => Fails e.2 e.1))]
  have hex_orient : ∃ (part : V → Bool) (E₁ : Finset (V × V)),
      G.edgeSet.ncard ≤ 4 * E₁.card ∧
      ∀ e ∈ E₁, G.Adj e.1 e.2 ∧ part e.1 = false ∧ part e.2 = true ∧ Fails e.1 e.2 := by
    by_cases hmaj : Ebwd.card ≤ Efwd.card
    · refine ⟨p₀, Efwd, by omega, ?_⟩
      intro e he
      obtain ⟨he0, hf⟩ := mem_filter.mp he
      obtain ⟨_, ha, h1, h2⟩ := mem_filter.mp he0
      exact ⟨hH₀G ha, h1, h2, hf⟩
    · refine ⟨fun v => !p₀ v, Ebwd, by omega, ?_⟩
      intro e he
      obtain ⟨e', he', rfl⟩ := mem_image.mp he
      obtain ⟨he0, hf⟩ := mem_filter.mp he'
      obtain ⟨_, ha, h1, h2⟩ := mem_filter.mp he0
      exact ⟨(hH₀G ha).symm, by simp [h2], by simp [h1], hf⟩
  obtain ⟨part, E₁, hE₁e, hE₁⟩ := hex_orient
  -- Step 3: choose blocking sets and average over random markings
  let blk : V × V → Finset V := fun e =>
    if h : Fails e.1 e.2 then h.choose else ∅
  have hblk : ∀ e ∈ E₁, (blk e).card ≤ 13 ∧ e.1 ∉ blk e ∧ e.2 ∉ blk e ∧
      ¬ ∃ φ : (oneSubdivK3 3).Copy G,
          φ (Sum.inr (Sum.inl 0)) = e.1 ∧ φ (Sum.inr (Sum.inr (0, 0))) = e.2 ∧
          ∀ x, φ x ∉ blk e := fun e he => by
    have hf := (hE₁ e he).2.2.2
    simpa [blk, hf] using hf.choose_spec
  let ok (m : V → Bool) (e : V × V) : Prop :=
    m e.1 = true ∧ m e.2 = true ∧ ∀ w ∈ blk e, m w = false
  have hmark_sum : ∑ _m : V → Bool, E₁.card ≤
      ∑ m : V → Bool, 2 ^ 15 * (E₁.filter (ok m)).card := by
    have hswap : ∑ m : V → Bool, (E₁.filter (ok m)).card =
        ∑ e ∈ E₁, (univ.filter (fun m : V → Bool => ok m e)).card := by
      simp only [Finset.card_filter]; exact sum_comm
    rw [← mul_sum, hswap, mul_sum, sum_const, card_univ, smul_eq_mul,
      show Fintype.card (V → Bool) * E₁.card = ∑ _e ∈ E₁, Fintype.card (V → Bool) by
        rw [sum_const, smul_eq_mul, mul_comm]]
    refine sum_le_sum fun e he => ?_
    obtain ⟨hbc, h1b, h2b, _⟩ := hblk e he
    let S : Finset V := insert e.1 (insert e.2 (blk e))
    let tgt : V → Bool := fun v => if v = e.1 ∨ v = e.2 then true else false
    have hSc : S.card ≤ 15 := by
      have : S.card ≤ (insert e.2 (blk e)).card + 1 := card_insert_le _ _
      have : (insert e.2 (blk e)).card ≤ (blk e).card + 1 := card_insert_le _ _
      omega
    have hagree := card_bool_fun_agree S tgt
    have heq : univ.filter (fun m : V → Bool => ok m e) =
        univ.filter (fun m : V → Bool => ∀ v ∈ S, m v = tgt v) := by
      ext m
      simp only [mem_filter, mem_univ, true_and, ok, S, tgt, mem_insert]
      constructor
      · rintro ⟨hm1, hm2, hmb⟩ v (rfl | rfl | hvb)
        · simp [hm1]
        · simp [hm2]
        · have hne1 : v ≠ e.1 := fun h => h1b (h ▸ hvb)
          have hne2 : v ≠ e.2 := fun h => h2b (h ▸ hvb)
          simp [hne1, hne2, hmb v hvb]
      · intro hm
        refine ⟨by simpa using hm e.1 (Or.inl rfl),
          by simpa using hm e.2 (Or.inr (Or.inl rfl)), fun w hw => ?_⟩
        have hne1 : w ≠ e.1 := fun h => h1b (h ▸ hw)
        have hne2 : w ≠ e.2 := fun h => h2b (h ▸ hw)
        simpa [hne1, hne2] using hm w (Or.inr (Or.inr hw))
    rw [heq]
    have hpow : 2 ^ S.card ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hSc
    calc Fintype.card (V → Bool)
        = (univ.filter (fun m : V → Bool => ∀ v ∈ S, m v = tgt v)).card * 2 ^ S.card := hagree.symm
      _ ≤ (univ.filter (fun m : V → Bool => ∀ v ∈ S, m v = tgt v)).card * 2 ^ 15 :=
          Nat.mul_le_mul_left _ hpow
      _ = 2 ^ 15 * _ := mul_comm _ _
  obtain ⟨mark, _, hmark⟩ := Finset.exists_le_of_sum_le univ_nonempty hmark_sum
  let E₂ := E₁.filter (ok mark)
  let H : SimpleGraph V :=
    { Adj := fun u v => (u, v) ∈ E₂ ∨ (v, u) ∈ E₂
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with h | h
        · exact (hE₁ (u, u) (mem_filter.mp h).1).1.ne rfl
        · exact (hE₁ (u, u) (mem_filter.mp h).1).1.ne rfl⟩ }
  refine ⟨H, part, ?_, ?_, ?_, ?_⟩
  · rintro u v (h | h)
    · exact (hE₁ (u, v) (mem_filter.mp h).1).1
    · exact (hE₁ (v, u) (mem_filter.mp h).1).1.symm
  · rintro u v (h | h)
    · have := hE₁ (u, v) (mem_filter.mp h).1; simp [this.2.1, this.2.2.1]
    · have := hE₁ (v, u) (mem_filter.mp h).1; simp [this.2.1, this.2.2.1]
  · have hE2_le : 2 * E₂.card ≤ sdirE H univ := by
      let E₂' := E₂.image Prod.swap
      have hd : Disjoint E₂ E₂' := by
        rw [disjoint_left]; intro e h1 h2
        obtain ⟨e', he', rfl⟩ := mem_image.mp h2
        have a := hE₁ e' (mem_filter.mp he').1
        have b := hE₁ (e'.2, e'.1) (mem_filter.mp h1).1
        rw [a.2.2.1] at b; cases b.2.1
      have hsub : E₂ ∪ E₂' ⊆ univ.filter (fun p : V × V => H.Adj p.1 p.2) := by
        intro p hp
        simp only [E₂', mem_union, mem_image, mem_filter, mem_univ, true_and, H] at hp ⊢
        rcases hp with h | ⟨q, hq, rfl⟩
        · exact Or.inl h
        · exact Or.inr hq
      have hs : (univ.filter (fun p : V × V => H.Adj p.1 p.2)).card = sdirE H univ :=
        sdirE_eq_card_filter H
      have := card_le_card hsub
      rw [card_union_of_disjoint hd, card_image_of_injective _ Prod.swap_injective, hs] at this
      omega
    rw [sdirE_univ] at hE2_le
    have : 4 * (2 ^ 15) = 2 ^ 17 := by norm_num
    nlinarith
  · intro φ
    by_contra hfalse
    have hp_c : part (φ (Sum.inr (Sum.inl 0))) = false := by
      cases h : part (φ (Sum.inr (Sum.inl 0))) <;> simp_all
    have hadj0 : H.Adj (φ (Sum.inr (Sum.inl 0))) (φ (Sum.inr (Sum.inr (0, 0)))) :=
      φ.toHom.map_rel (by simp [oneSubdivK3])
    have hmemE2 : (φ (Sum.inr (Sum.inl 0)), φ (Sum.inr (Sum.inr (0, 0)))) ∈ E₂ := by
      rcases hadj0 with h | h
      · exact h
      · have := (hE₁ _ (mem_filter.mp h).1).2.2.1
        rw [hp_c] at this; cases this
    have hok := (mem_filter.mp hmemE2).2
    have hmark_all : ∀ x : SubdivVert 3, mark (φ x) = true := by
      have hadj_mark : ∀ u v, H.Adj u v → mark u = true := by
        rintro u v (h | h)
        · exact (mem_filter.mp h).2.1
        · exact (mem_filter.mp h).2.2.1
      rintro (b | c | ⟨b, c⟩)
      · exact hadj_mark _ _ (φ.toHom.map_rel (b := Sum.inr (Sum.inr (b, 0))) (by simp [oneSubdivK3]))
      · exact hadj_mark _ _ (φ.toHom.map_rel (b := Sum.inr (Sum.inr (0, c))) (by simp [oneSubdivK3]))
      · exact hadj_mark _ _ (φ.toHom.map_rel (b := Sum.inl b) (by simp [oneSubdivK3]))
    refine (hblk _ (mem_filter.mp hmemE2).1).2.2.2 ⟨⟨⟨φ, fun {a b} hab => ?_⟩, φ.injective⟩, rfl, rfl, ?_⟩
    · have hh := φ.toHom.map_rel hab
      rcases hh with h | h
      · exact (hE₁ _ (mem_filter.mp h).1).1
      · exact (hE₁ _ (mem_filter.mp h).1).1.symm
    · intro x hxin
      have := hok.2.2 (φ x) hxin
      rw [hmark_all x] at this; cases this

/-- Extract an almost-regular `BipGraph` from a bipartite graph on `Fin n` with excess edges. -/
private lemma extract_regular_bip {V : Type} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα0 : 0 < α) (H : SimpleGraph V) (part : V → Bool)
    (hHp : ∀ u v, H.Adj u v → part u ≠ part v)
    {c : ℝ} (hc : 0 < c) (hne : Nonempty V)
    (he : c * (Fintype.card V : ℝ) ^ (1 + α) ≤ (H.edgeSet.ncard : ℝ)) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
      (G : BipGraph A B) (f : A ⊕ B → V) (d : ℕ),
      Function.Injective f ∧
      (∀ u v, G.toSimpleGraph.Adj u v → H.Adj (f u) (f v)) ∧
      (∀ a, part (f (Sum.inl a)) = false) ∧
      Nonempty A ∧ Nonempty B ∧ 1 ≤ d ∧
      (c / 4) * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ α ≤ (d : ℝ) ∧
      (∀ a, d ≤ (nbrA G a).card ∧ (nbrA G a).card ≤ regConst α * d) ∧
      (∀ b, d ≤ (nbrB G b).card ∧ (nbrB G b).card ≤ regConst α * d) := by
  classical
  have hdir : (2 * c) * ((univ : Finset V).card : ℝ) ^ (1 + α) ≤ (sdirE H univ : ℝ) := by
    rw [sdirE_univ, card_univ, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨W, d, _, hWne, hd, hdeg⟩ :=
    regularize_induced hα0 H univ (2 * c) (by linarith) (@univ_nonempty V _ hne) hdir
  let A := {v : V // v ∈ W ∧ part v = false}
  let B := {v : V // v ∈ W ∧ part v = true}
  let G : BipGraph A B := ⟨fun a b => H.Adj a.1 b.1⟩
  let f : A ⊕ B → V := Sum.elim Subtype.val Subtype.val
  have hd1 : 1 ≤ d := by
    have hpos : (0 : ℝ) < (d : ℝ) := by
      have : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hWne.card_pos
      have := mul_pos (show 0 < 2 * c / 8 by linarith) (Real.rpow_pos_of_pos this α)
      linarith
    exact_mod_cast hpos
  have hcardAB : Fintype.card A + Fintype.card B = W.card := by
    have h1 : Fintype.card A = (W.filter (fun v => part v = false)).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    have h2 : Fintype.card B = (W.filter (fun v => part v = true)).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    have hdAB : Disjoint (W.filter (fun v => part v = false)) (W.filter (fun v => part v = true)) := by
      rw [disjoint_left]; intro v ha hb; simp only [mem_filter] at ha hb; rw [ha.2] at hb; cases hb.2
    have huAB : W.filter (fun v => part v = false) ∪ W.filter (fun v => part v = true) = W := by
      ext v; simp only [mem_union, mem_filter]; cases part v <;> simp
    rw [h1, h2, ← card_union_of_disjoint hdAB, huAB]
  have hdegA : ∀ a : A, (nbrA G a).card = sdeg H W a.1 := fun a => by
    refine card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb; simp only [mem_nbrA, G] at hb
      exact mem_filter.mpr ⟨b.2.1, hb⟩
    · intro b₁ b₂ _ _ h; exact Subtype.ext h
    · intro v hv; obtain ⟨hvW, ha⟩ := mem_filter.mp hv
      have hp : part v = true := by
        have := hHp a.1 v ha; rw [a.2.2] at this; cases h : part v <;> simp_all
      exact ⟨⟨v, hvW, hp⟩, by simp [G, ha], rfl⟩
  have hdegB : ∀ b : B, (nbrB G b).card = sdeg H W b.1 := fun b => by
    refine card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha; simp only [mem_nbrB, G] at ha
      exact mem_filter.mpr ⟨a.2.1, ha.symm⟩
    · intro a₁ a₂ _ _ h; exact Subtype.ext h
    · intro v hv; obtain ⟨hvW, ha⟩ := mem_filter.mp hv
      have hp : part v = false := by
        have := hHp b.1 v ha; rw [b.2.2] at this; cases h : part v <;> simp_all
      exact ⟨⟨v, hvW, hp⟩, by simp [G, ha.symm], rfl⟩
  obtain ⟨w₀, hw₀⟩ := hWne
  have hAne : Nonempty A ∧ Nonempty B := by
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < (W.filter (H.Adj w₀)).card by
      have := (hdeg w₀ hw₀).1; simp only [sdeg] at this; omega)
    obtain ⟨hu₀W, hadj⟩ := mem_filter.mp hu₀
    have hp := hHp w₀ u₀ hadj
    cases hw : part w₀ <;> cases hu : part u₀
    · rw [hw, hu] at hp; exact (hp rfl).elim
    · exact ⟨⟨⟨w₀, hw₀, hw⟩⟩, ⟨⟨u₀, hu₀W, hu⟩⟩⟩
    · exact ⟨⟨⟨u₀, hu₀W, hu⟩⟩, ⟨⟨w₀, hw₀, hw⟩⟩⟩
    · rw [hw, hu] at hp; exact (hp rfl).elim
  refine ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, G, f, d,
    ?_, ?_, fun a => a.2.2, hAne.1, hAne.2, hd1, ?_, ?_, ?_⟩
  · rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have : part a₁.1 = part b₂.1 := congrArg part h
      rw [a₁.2.2, b₂.2.2] at this; cases this
    · have : part b₁.1 = part a₂.1 := congrArg part h
      rw [b₁.2.2, a₂.2.2] at this; cases this
    · exact congrArg Sum.inr (Subtype.ext h)
  · rintro (a₁ | b₁) (a₂ | b₂) h
    · exact h.elim
    · exact h
    · exact H.symm.symm _ _ h
    · exact h.elim
  · rw [hcardAB]; linarith
  · intro a; rw [hdegA]; exact hdeg a.1 a.2.1
  · intro b; rw [hdegB]; exact hdeg b.1 b.2.1

private lemma orientedS3Free_of_emb {A B V : Type*} {G : BipGraph A B} {H : SimpleGraph V}
    (part : V → Bool) (f : A ⊕ B → V) (hf : Function.Injective f)
    (hmap : ∀ u v, G.toSimpleGraph.Adj u v → H.Adj (f u) (f v))
    (hpf : ∀ a, part (f (Sum.inl a)) = false)
    (hH : ∀ φ : (oneSubdivK3 3).Copy H, part (φ (Sum.inr (Sum.inl 0))) = true) :
    OrientedS3Free G := by
  rintro ⟨base, centre, sub, hb, hc, hs, hbc, hab, hac⟩
  let g : SubdivVert 3 → A ⊕ B := fun
    | .inl i => .inl (base i)
    | .inr (.inl j) => .inl (centre j)
    | .inr (.inr p) => .inr (sub p)
  have hginj : Function.Injective g := by
    rintro (i₁ | j₁ | p₁) (i₂ | j₂ | p₂) h <;>
      simp only [g, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rw [hb h]
    · exact (hbc i₁ j₂ h).elim
    · exact (hbc i₂ j₁ h.symm).elim
    · rw [hc h]
    · rw [hs h]
  let φ : (oneSubdivK3 3).Copy H :=
    { toHom := ⟨f ∘ g, by
        rintro (i | j | ⟨i, j⟩) (i' | j' | ⟨i', j'⟩) h <;> simp only [oneSubdivK3] at h
        · subst i; exact hmap _ _ (hab i' j')
        · subst j; exact hmap _ _ (hac i' j')
        · subst i; exact hmap _ _ (hab i' j)
        · subst j; exact hmap _ _ (hac i j')⟩
      injective' := hf.comp hginj }
  have := hH φ
  change part (f (Sum.inl (centre 0))) = true at this
  rw [hpf (centre 0)] at this
  cases this

end Templates

/-! ### Coloured distance-two graph `R`, packing lemmas, and local incidence bound -/

section Rainbow

open Classical in
private noncomputable def commonNbrs {A B : Type*} [Fintype B]
    (G : BipGraph A B) (u v : A) : Finset B :=
  univ.filter (fun t => G.adj u t ∧ G.adj v t)

@[simp]
private lemma mem_commonNbrs {A B : Type*} [Fintype B]
    {G : BipGraph A B} {u v : A} {t : B} :
    t ∈ commonNbrs G u v ↔ G.adj u t ∧ G.adj v t := by
  classical simp [commonNbrs]

private lemma commonNbrs_symm {A B : Type*} [Fintype B]
    (G : BipGraph A B) (u v : A) :
    commonNbrs G u v = commonNbrs G v u := by
  ext t; simp [and_comm]

private noncomputable def pairCommon {A B : Type*} [Fintype B]
    (G : BipGraph A B) (e : Sym2 A) : Finset B :=
  e.lift ⟨commonNbrs G, commonNbrs_symm G⟩

@[simp]
private lemma pairCommon_mk {A B : Type*} [Fintype B]
    (G : BipGraph A B) (u v : A) :
    pairCommon G s(u, v) = commonNbrs G u v := rfl

private def heavyAdj {A B : Type*} [Fintype B]
    (G : BipGraph A B) (thr : ℕ) (u v : A) : Prop :=
  thr ≤ (commonNbrs G u v).card

private lemma heavyAdj_symm {A B : Type*} [Fintype B]
    (G : BipGraph A B) (thr : ℕ) (u v : A) :
    heavyAdj G thr u v → heavyAdj G thr v u := by
  simp only [heavyAdj, commonNbrs_symm G u v]; exact id

private def rAdj {A B : Type*} [Fintype B]
    (G : BipGraph A B) (thr : ℕ) (u v : A) : Prop :=
  u ≠ v ∧ 1 ≤ (commonNbrs G u v).card ∧ (commonNbrs G u v).card < thr

private lemma rAdj_symm {A B : Type*} [Fintype B]
    {G : BipGraph A B} {thr : ℕ} {u v : A} (h : rAdj G thr u v) :
    rAdj G thr v u := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · simpa [commonNbrs_symm G u v] using h.2.1
  · simpa [commonNbrs_symm G u v] using h.2.2

private lemma rAdj_irrefl {A B : Type*} [Fintype B]
    {G : BipGraph A B} {thr : ℕ} {u : A} (h : rAdj G thr u u) : False :=
  h.1 rfl

open Classical in
private noncomputable def rNbr {A B : Type*} [Fintype A] [Fintype B]
    (G : BipGraph A B) (thr : ℕ) (u : A) : Finset A :=
  univ.filter (rAdj G thr u)

@[simp]
private lemma mem_rNbr {A B : Type*} [Fintype A] [Fintype B]
    {G : BipGraph A B} {thr : ℕ} {u v : A} :
    v ∈ rNbr G thr u ↔ rAdj G thr u v := by
  classical simp [rNbr]

private lemma rNbr_card_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (thr D_A D_B : ℕ)
    (hA : ∀ a, (nbrA G a).card ≤ D_A) (hB : ∀ b, (nbrB G b).card ≤ D_B) (u : A) :
    (rNbr G thr u).card ≤ D_A * D_B := by
  have hsub : rNbr G thr u ⊆ (nbrA G u).biUnion (nbrB G) := by
    intro v hv
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_rNbr.mp hv).2.1)
    obtain ⟨hut, hvt⟩ := mem_commonNbrs.mp ht
    exact mem_biUnion.mpr ⟨t, mem_nbrA.mpr hut, mem_nbrB.mpr hvt⟩
  calc (rNbr G thr u).card
      ≤ ((nbrA G u).biUnion (nbrB G)).card := card_le_card hsub
    _ ≤ ∑ t ∈ nbrA G u, (nbrB G t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ nbrA G u, D_B := sum_le_sum fun t _ => hB t
    _ = (nbrA G u).card * D_B := by rw [sum_const, smul_eq_mul]
    _ ≤ D_A * D_B := Nat.mul_le_mul_right D_B (hA u)

open Classical in
private noncomputable def rCol {A B : Type*} [Fintype B]
    (G : BipGraph A B) (b₀ : B) (u v : A) : B :=
  if h : (pairCommon G s(u, v)).Nonempty then h.choose else b₀

private lemma rCol_symm {A B : Type*} [Fintype B]
    (G : BipGraph A B) (b₀ : B) (u v : A) :
    rCol G b₀ u v = rCol G b₀ v u := by
  classical simp only [rCol, Sym2.eq_swap]

private lemma rCol_mem_common {A B : Type*} [Fintype B]
    {G : BipGraph A B} {thr : ℕ} {b₀ : B} {u v : A} (h : rAdj G thr u v) :
    rCol G b₀ u v ∈ commonNbrs G u v := by
  classical
  have hne : (pairCommon G s(u, v)).Nonempty :=
    Finset.card_pos.mp (by rw [pairCommon_mk]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)
  change (if h : (pairCommon G s(u, v)).Nonempty then h.choose else b₀) ∈ commonNbrs G u v
  simp only [hne, ↓reduceDIte]
  exact hne.choose_spec

private lemma rCol_adj_left {A B : Type*} [Fintype B]
    {G : BipGraph A B} {thr : ℕ} {b₀ : B} {u v : A} (h : rAdj G thr u v) :
    G.adj u (rCol G b₀ u v) :=
  (mem_commonNbrs.mp (rCol_mem_common h)).1

private lemma rCol_adj_right {A B : Type*} [Fintype B]
    {G : BipGraph A B} {thr : ℕ} {b₀ : B} {u v : A} (h : rAdj G thr u v) :
    G.adj v (rCol G b₀ u v) :=
  (mem_commonNbrs.mp (rCol_mem_common h)).2

private lemma card_rNbr_col_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (thr D_B : ℕ) (b₀ : B)
    (hB : ∀ t, (nbrB G t).card ≤ D_B) (u : A) (t : B) :
    ((rNbr G thr u).filter (fun v => rCol G b₀ u v = t)).card ≤ D_B := by
  have hsub : (rNbr G thr u).filter (fun v => rCol G b₀ u v = t) ⊆ nbrB G t := by
    intro v hv
    obtain ⟨hvr, hvt⟩ := mem_filter.mp hv
    exact mem_nbrB.mpr (hvt ▸ rCol_adj_right (mem_rNbr.mp hvr))
  exact le_trans (card_le_card hsub) (hB t)

private def isDist3 {A : Type*} (T : A × A × A) : Prop :=
  T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2

open Classical in
private noncomputable def distTriples (A : Type*) [Fintype A] : Finset (A × A × A) :=
  univ.filter isDist3

@[simp]
private lemma mem_distTriples {A : Type*} [Fintype A] {T : A × A × A} :
    T ∈ distTriples A ↔ isDist3 T := by
  classical simp [distTriples]

private def isLight3 {A B : Type*} [Fintype B]
    (G : BipGraph A B) (thr : ℕ) (T : A × A × A) : Prop :=
  isDist3 T ∧ ¬ heavyAdj G thr T.1 T.2.1 ∧
    ¬ heavyAdj G thr T.1 T.2.2 ∧ ¬ heavyAdj G thr T.2.1 T.2.2

open Classical in
private noncomputable def light3 {A B : Type*} [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (thr : ℕ) (S : Finset A) : Finset (A × A × A) :=
  (S ×ˢ S ×ˢ S).filter (isLight3 G thr)

@[simp]
private lemma mem_light3 {A B : Type*} [Fintype B] [DecidableEq A]
    {G : BipGraph A B} {thr : ℕ} {S : Finset A} {T : A × A × A} :
    T ∈ light3 G thr S ↔ T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S ∧ isLight3 G thr T := by
  classical simp [light3, and_assoc]

private lemma card_light3_ge {A B : Type*} [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (thr k : ℕ) (hk : 2 ≤ k) (S : Finset A)
    (hfree : ¬ HasClique (heavyAdj G thr) S k) (hS : ramseyBound k ≤ S.card) :
    S.card ^ 3 ≤ 5 * ramseyBound k ^ 3 * (light3 G thr S).card := by
  classical
  have h := card_lightTriples_ge (heavyAdj G thr) (heavyAdj_symm G thr) k hk S hfree hS
  have heq : lightTriples (heavyAdj G thr) S = light3 G thr S := by
    ext ⟨u, v, w⟩; simp only [lightTriples, mem_light3, mem_filter, mem_product, isLight3, isDist3, and_assoc]
  rwa [heq] at h

private def tAt {A : Type*} (T : A × A × A) : Fin 3 → A
  | 0 => T.1
  | 1 => T.2.1
  | 2 => T.2.2

private def tOth1 {A : Type*} (T : A × A × A) : Fin 3 → A
  | 0 => T.2.1
  | 1 => T.1
  | 2 => T.1

private def tOth2 {A : Type*} (T : A × A × A) : Fin 3 → A
  | 0 => T.2.2
  | 1 => T.2.2
  | 2 => T.2.1

private def mkTriple {A : Type*} : Fin 3 → A → A → A → A × A × A
  | 0, a, b₁, b₂ => (a, b₁, b₂)
  | 1, a, b₁, b₂ => (b₁, a, b₂)
  | 2, a, b₁, b₂ => (b₁, b₂, a)

private lemma mkTriple_tAt {A : Type*} (j : Fin 3) (T : A × A × A) :
    mkTriple j (tAt T j) (tOth1 T j) (tOth2 T j) = T := by
  rcases T with ⟨x, y, z⟩; fin_cases j <;> rfl

private lemma tOth_ne_tAt {A : Type*} {T : A × A × A} (hT : isDist3 T) (j : Fin 3) :
    tOth1 T j ≠ tOth2 T j ∧ tOth1 T j ≠ tAt T j ∧ tOth2 T j ≠ tAt T j := by
  rcases hT with ⟨h1, h2, h3⟩
  fin_cases j
  · exact ⟨h3, h1.symm, h2.symm⟩
  · exact ⟨h2, h1, h3.symm⟩
  · exact ⟨h1, h2, h3⟩

private lemma tOth_not_heavy {A B : Type*} [Fintype B] {G : BipGraph A B} {thr : ℕ}
    {T : A × A × A} (hT : isLight3 G thr T) (j : Fin 3) :
    tOth1 T j ≠ tOth2 T j ∧ ¬ heavyAdj G thr (tOth1 T j) (tOth2 T j) := by
  rcases hT with ⟨⟨h1, h2, h3⟩, l1, l2, l3⟩
  fin_cases j
  · exact ⟨h3, l3⟩
  · exact ⟨h2, l2⟩
  · exact ⟨h1, l1⟩

private noncomputable def colSet {A B : Type*} [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (b₀ : B) (u : A) (T : A × A × A) : Finset B :=
  {rCol G b₀ u T.1, rCol G b₀ u T.2.1, rCol G b₀ u T.2.2}

private lemma mem_colSet_iff {A B : Type*} [Fintype B] [DecidableEq B]
    {G : BipGraph A B} {b₀ : B} {u : A} {T : A × A × A} {t : B} :
    t ∈ colSet G b₀ u T ↔ ∃ j : Fin 3, rCol G b₀ u (tAt T j) = t := by
  simp only [colSet, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [tAt]

private lemma card_colSet_le {A B : Type*} [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (b₀ : B) (u : A) (T : A × A × A) :
    (colSet G b₀ u T).card ≤ 3 := by
  have h1 := card_insert_le (rCol G b₀ u T.1) {rCol G b₀ u T.2.1, rCol G b₀ u T.2.2}
  have h2 := card_insert_le (rCol G b₀ u T.2.1) {rCol G b₀ u T.2.2}
  simp only [colSet, card_singleton] at h1 h2 ⊢
  omega

private def isRainbow {A B : Type*} [Fintype B]
    (G : BipGraph A B) (thr : ℕ) (b₀ : B) (T : A × A × A) (u : A) : Prop :=
  rAdj G thr u T.1 ∧ rAdj G thr u T.2.1 ∧ rAdj G thr u T.2.2 ∧
  rCol G b₀ u T.1 ≠ rCol G b₀ u T.2.1 ∧
  rCol G b₀ u T.1 ≠ rCol G b₀ u T.2.2 ∧
  rCol G b₀ u T.2.1 ≠ rCol G b₀ u T.2.2

open Classical in
private noncomputable def rainbowNbrs {A B : Type*} [Fintype A] [Fintype B]
    (G : BipGraph A B) (thr : ℕ) (b₀ : B) (T : A × A × A) : Finset A :=
  univ.filter (isRainbow G thr b₀ T)

@[simp]
private lemma mem_rainbowNbrs {A B : Type*} [Fintype A] [Fintype B]
    {G : BipGraph A B} {thr : ℕ} {b₀ : B} {T : A × A × A} {u : A} :
    u ∈ rainbowNbrs G thr b₀ T ↔ isRainbow G thr b₀ T u := by
  classical simp [rainbowNbrs]

private noncomputable def rcount {A B : Type*} [Fintype A] [Fintype B]
    (G : BipGraph A B) (thr : ℕ) (b₀ : B) (T : A × A × A) : ℕ :=
  (rainbowNbrs G thr b₀ T).card

private lemma isRainbow_tAt {A B : Type*} [Fintype B] {G : BipGraph A B} {thr : ℕ} {b₀ : B}
    {T : A × A × A} {u : A} (hr : isRainbow G thr b₀ T u) (j : Fin 3) :
    rAdj G thr u (tAt T j) := by
  fin_cases j
  · exact hr.1
  · exact hr.2.1
  · exact hr.2.2.1

private lemma isRainbow_tOth {A B : Type*} [Fintype B] {G : BipGraph A B} {thr : ℕ} {b₀ : B}
    {T : A × A × A} {u : A} (hr : isRainbow G thr b₀ T u) (j : Fin 3) :
    rAdj G thr u (tOth1 T j) ∧ rAdj G thr u (tOth2 T j) := by
  fin_cases j
  · exact ⟨hr.2.1, hr.2.2.1⟩
  · exact ⟨hr.1, hr.2.2.1⟩
  · exact ⟨hr.1, hr.2.1⟩

private def IsPacking {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (thr : ℕ) (b₀ : B) (T : A × A × A) (M : Finset A) : Prop :=
  M ⊆ rainbowNbrs G thr b₀ T ∧
  ∀ u ∈ M, ∀ v ∈ M, u ≠ v → Disjoint (colSet G b₀ u T) (colSet G b₀ v T)

private def MaxPackAtMost {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (thr : ℕ) (b₀ : B) (T : A × A × A) (m : ℕ) : Prop :=
  ∀ M, IsPacking G thr b₀ T M → M.card ≤ m

private lemma maxPack_two_of_S3Free {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (thr : ℕ) (b₀ : B) (hS3 : OrientedS3Free G)
    {T : A × A × A} (hT : isDist3 T) :
    MaxPackAtMost G thr b₀ T 2 := by
  intro M ⟨hMr, hMdisj⟩
  by_contra hgt
  have h3 : 3 ≤ M.card := by omega
  obtain ⟨M', hM'M, hM'c⟩ := Finset.exists_subset_card_eq h3
  have hfin := Finset.equivFinOfCardEq hM'c
  let centre : Fin 3 → A := fun j => (hfin.symm j).1
  let base : Fin 3 → A := fun i => tAt T i
  let sub : Fin 3 × Fin 3 → B := fun p => rCol G b₀ (centre p.2) (base p.1)
  have hc_mem : ∀ j, centre j ∈ M := fun j => hM'M (hfin.symm j).2
  have hc_rain : ∀ j, isRainbow G thr b₀ T (centre j) := fun j => mem_rainbowNbrs.mp (hMr (hc_mem j))
  have hc_inj : Function.Injective centre := fun i j h =>
    hfin.symm.injective (Subtype.ext h)
  have hb_inj : Function.Injective base := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp only [base, tAt] at h
    all_goals first | rfl | exact (hT.1 h).elim | exact (hT.1 h.symm).elim |
      exact (hT.2.1 h).elim | exact (hT.2.1 h.symm).elim |
      exact (hT.2.2 h).elim | exact (hT.2.2 h.symm).elim
  have hadj : ∀ i j, rAdj G thr (centre j) (base i) := fun i j => by
    have hr := hc_rain j; fin_cases i <;> simp only [base, tAt]
    · exact hr.1
    · exact hr.2.1
    · exact hr.2.2.1
  have hsub_inj : Function.Injective sub := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    by_cases hj : j₁ = j₂
    · subst hj
      have hr := hc_rain j₁
      have hi : i₁ = i₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> simp only [sub, base, tAt] at h
        all_goals first | rfl | exact (hr.2.2.2.1 h).elim | exact (hr.2.2.2.1 h.symm).elim |
          exact (hr.2.2.2.2.1 h).elim | exact (hr.2.2.2.2.1 h.symm).elim |
          exact (hr.2.2.2.2.2 h).elim | exact (hr.2.2.2.2.2 h.symm).elim
      rw [hi]
    · have hd := Finset.disjoint_left.mp (hMdisj _ (hc_mem j₁) _ (hc_mem j₂) (hc_inj.ne hj))
      have hm1 : sub (i₁, j₁) ∈ colSet G b₀ (centre j₁) T :=
        mem_colSet_iff.mpr ⟨i₁, rfl⟩
      have hm2 : sub (i₁, j₁) ∈ colSet G b₀ (centre j₂) T :=
        mem_colSet_iff.mpr ⟨i₂, h.symm⟩
      exact (hd hm1 hm2).elim
  exact hS3 ⟨base, centre, sub, hb_inj, hc_inj, hsub_inj,
    fun i j h => (hadj i j).1 h.symm,
    fun i j => rCol_adj_right (hadj i j),
    fun i j => rCol_adj_left (hadj i j)⟩

private lemma fact1_hit_set {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (thr : ℕ) (b₀ : B) (T : A × A × A) (m : ℕ)
    (hm : MaxPackAtMost G thr b₀ T m) :
    ∃ F : Finset B, F.card ≤ 3 * m ∧
      ∀ u ∈ rainbowNbrs G thr b₀ T, ¬ Disjoint (colSet G b₀ u T) F := by
  classical
  let packs := (rainbowNbrs G thr b₀ T).powerset.filter (IsPacking G thr b₀ T)
  have hne : packs.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨empty_subset _, by simp⟩⟩⟩
  obtain ⟨M, hMp, hMmax⟩ := Finset.exists_max_image packs Finset.card hne
  have hMpack : IsPacking G thr b₀ T M := (mem_filter.mp hMp).2
  let F := M.biUnion (fun u => colSet G b₀ u T)
  refine ⟨F, ?_, ?_⟩
  · calc F.card ≤ ∑ u ∈ M, (colSet G b₀ u T).card := card_biUnion_le
      _ ≤ ∑ _u ∈ M, 3 := sum_le_sum fun u _ => card_colSet_le G b₀ u T
      _ = M.card * 3 := by rw [sum_const, smul_eq_mul]
      _ ≤ 3 * m := by have := hm M hMpack; omega
  · intro u hu hdisj
    have huM : u ∉ M := by
      intro hmem
      have hc : rCol G b₀ u T.1 ∈ colSet G b₀ u T := by simp [colSet]
      exact Finset.disjoint_left.mp hdisj hc (mem_biUnion.mpr ⟨u, hmem, hc⟩)
    have hins : IsPacking G thr b₀ T (insert u M) := by
      refine ⟨insert_subset hu hMpack.1, ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact hdisj.mono_right (subset_biUnion_of_mem (fun w => colSet G b₀ w T) hy')
      · exact (hdisj.mono_right (subset_biUnion_of_mem (fun w => colSet G b₀ w T) hx')).symm
      · exact hMpack.2 x hx' y hy' hxy
    have hle := hMmax (insert u M) (mem_filter.mpr ⟨mem_powerset.mpr hins.1, hins⟩)
    rw [card_insert_of_notMem huM] at hle
    omega

private lemma exists_pinned_col {A B : Type*} [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (b₀ : B) (T : A × A × A) (S : Finset A) (F : Finset B)
    (hS : S.Nonempty) (hhit : ∀ u ∈ S, ¬ Disjoint (colSet G b₀ u T) F) :
    ∃ (j : Fin 3) (t : B), t ∈ F ∧
      S.card ≤ 3 * F.card * (S.filter (fun u => rCol G b₀ u (tAt T j) = t)).card := by
  classical
  have hcover : S ⊆ ((univ : Finset (Fin 3)) ×ˢ F).biUnion
      (fun p => S.filter (fun u => rCol G b₀ u (tAt T p.1) = p.2)) := by
    intro u hu
    obtain ⟨t, ht1, ht2⟩ := Finset.not_disjoint_iff.mp (hhit u hu)
    obtain ⟨j, hj⟩ := mem_colSet_iff.mp ht1
    exact mem_biUnion.mpr ⟨(j, t), mem_product.mpr ⟨mem_univ _, ht2⟩, mem_filter.mpr ⟨hu, hj⟩⟩
  have hFne : F.Nonempty := by
    obtain ⟨u, hu⟩ := hS
    obtain ⟨t, _, ht2⟩ := Finset.not_disjoint_iff.mp (hhit u hu)
    exact ⟨t, ht2⟩
  let P := (univ : Finset (Fin 3)) ×ˢ F
  have hPcard : P.card = 3 * F.card := by simp [P]
  obtain ⟨t₀, ht₀⟩ := hFne
  have hPne : P.Nonempty := ⟨(0, t₀), mem_product.mpr ⟨mem_univ _, ht₀⟩⟩
  have hsum : ∑ _p ∈ P, S.card ≤
      ∑ p ∈ P, P.card * (S.filter (fun u => rCol G b₀ u (tAt T p.1) = p.2)).card := by
    rw [sum_const, smul_eq_mul, ← mul_sum]
    exact Nat.mul_le_mul_left _ (le_trans (card_le_card hcover) card_biUnion_le)
  obtain ⟨⟨j, t⟩, hjt, hle⟩ := Finset.exists_le_of_sum_le hPne hsum
  exact ⟨j, t, (mem_product.mp hjt).2, by rwa [hPcard] at hle⟩

private lemma fact2_hit_set {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (thr : ℕ) (b₀ : B) (T : A × A × A) (m : ℕ)
    (hlight : isLight3 G thr T) (hm : MaxPackAtMost G thr b₀ T m) :
    ∃ F : Finset B, F.card ≤ 3 * m + 3 * (thr - 1) ∧
      ∀ u ∈ rNbr G thr T.1 ∩ rNbr G thr T.2.1 ∩ rNbr G thr T.2.2,
        ¬ Disjoint (colSet G b₀ u T) F := by
  classical
  obtain ⟨F₀, hF₀c, hF₀⟩ := fact1_hit_set G thr b₀ T m hm
  let F := F₀ ∪ commonNbrs G T.1 T.2.1 ∪ commonNbrs G T.1 T.2.2 ∪ commonNbrs G T.2.1 T.2.2
  have hc1 : (commonNbrs G T.1 T.2.1).card ≤ thr - 1 := by
    have := hlight.2.1; simp only [heavyAdj] at this; omega
  have hc2 : (commonNbrs G T.1 T.2.2).card ≤ thr - 1 := by
    have := hlight.2.2.1; simp only [heavyAdj] at this; omega
  have hc3 : (commonNbrs G T.2.1 T.2.2).card ≤ thr - 1 := by
    have := hlight.2.2.2; simp only [heavyAdj] at this; omega
  refine ⟨F, ?_, ?_⟩
  · have u1 := card_union_le (F₀ ∪ commonNbrs G T.1 T.2.1 ∪ commonNbrs G T.1 T.2.2) (commonNbrs G T.2.1 T.2.2)
    have u2 := card_union_le (F₀ ∪ commonNbrs G T.1 T.2.1) (commonNbrs G T.1 T.2.2)
    have u3 := card_union_le F₀ (commonNbrs G T.1 T.2.1)
    dsimp only [F]; omega
  · intro u hu
    simp only [mem_inter, mem_rNbr] at hu
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu
    have h1' := rAdj_symm h1; have h2' := rAdj_symm h2; have h3' := rAdj_symm h3
    by_cases e12 : rCol G b₀ u T.1 = rCol G b₀ u T.2.1
    · refine Finset.not_disjoint_iff.mpr ⟨rCol G b₀ u T.1, by simp [colSet], ?_⟩
      apply mem_union_left; apply mem_union_left; apply mem_union_right
      exact mem_commonNbrs.mpr ⟨rCol_adj_right h1', e12 ▸ rCol_adj_right h2'⟩
    · by_cases e13 : rCol G b₀ u T.1 = rCol G b₀ u T.2.2
      · refine Finset.not_disjoint_iff.mpr ⟨rCol G b₀ u T.1, by simp [colSet], ?_⟩
        apply mem_union_left; apply mem_union_right
        exact mem_commonNbrs.mpr ⟨rCol_adj_right h1', e13 ▸ rCol_adj_right h3'⟩
      · by_cases e23 : rCol G b₀ u T.2.1 = rCol G b₀ u T.2.2
        · refine Finset.not_disjoint_iff.mpr ⟨rCol G b₀ u T.2.1, by simp [colSet], ?_⟩
          apply mem_union_right
          exact mem_commonNbrs.mpr ⟨rCol_adj_right h2', e23 ▸ rCol_adj_right h3'⟩
        · have hur : u ∈ rainbowNbrs G thr b₀ T :=
            mem_rainbowNbrs.mpr ⟨h1', h2', h3', e12, e13, e23⟩
          exact fun hd => hF₀ u hur (hd.mono_right (subset_union_left.trans
            (subset_union_left.trans subset_union_left)))

private lemma fact2_common_card {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (thr D_B : ℕ) (b₀ : B) (T : A × A × A) (m : ℕ)
    (hB : ∀ t, (nbrB G t).card ≤ D_B)
    (hlight : isLight3 G thr T) (hm : MaxPackAtMost G thr b₀ T m) :
    (rNbr G thr T.1 ∩ rNbr G thr T.2.1 ∩ rNbr G thr T.2.2).card ≤
      (3 * m + 3 * (thr - 1)) * D_B := by
  obtain ⟨F, hFc, hF⟩ := fact2_hit_set G thr b₀ T m hlight hm
  have hsub : rNbr G thr T.1 ∩ rNbr G thr T.2.1 ∩ rNbr G thr T.2.2 ⊆ F.biUnion (nbrB G) := by
    intro u hu
    obtain ⟨t, ht1, ht2⟩ := Finset.not_disjoint_iff.mp (hF u hu)
    obtain ⟨j, hj⟩ := mem_colSet_iff.mp ht1
    simp only [mem_inter, mem_rNbr] at hu
    have hadj : rAdj G thr u (tAt T j) := by
      fin_cases j
      · exact rAdj_symm hu.1.1
      · exact rAdj_symm hu.1.2
      · exact rAdj_symm hu.2
    exact mem_biUnion.mpr ⟨t, ht2, mem_nbrB.mpr (hj ▸ rCol_adj_left hadj)⟩
  calc _ ≤ (F.biUnion (nbrB G)).card := card_le_card hsub
    _ ≤ ∑ t ∈ F, (nbrB G t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ F, D_B := sum_le_sum fun t _ => hB t
    _ = F.card * D_B := by rw [sum_const, smul_eq_mul]
    _ ≤ (3 * m + 3 * (thr - 1)) * D_B := Nat.mul_le_mul_right D_B hFc

private lemma p1_bound {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (thr D_A k_ram : ℕ) (hk : 2 ≤ k_ram)
    (hA : ∀ a, (nbrA G a).card ≤ D_A)
    (hfree : ¬ HasClique (heavyAdj G thr) univ k_ram) :
    ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) ≤
      k_ram * D_A * Fintype.card A + k_ram ^ 2 * (thr - 1) * ∑ u : A, (rNbr G thr u).card := by
  classical
  have hpt : ∀ t : B, (nbrB G t).card * ((nbrB G t).card - 1) ≤
      k_ram * (nbrB G t).card + k_ram ^ 2 * (lightPairs (heavyAdj G thr) (nbrB G t)).card := by
    intro t
    exact falling_pairs_le_light (heavyAdj G thr) k_ram hk (nbrB G t)
      (fun ⟨C, hCt, hCc, hCcl⟩ => hfree ⟨C, subset_univ _, hCc, hCcl⟩)
  have hsum1 : ∑ t : B, (nbrB G t).card ≤ D_A * Fintype.card A := by
    rw [← sum_card_nbrA_eq_nbrB]
    calc ∑ a : A, (nbrA G a).card ≤ ∑ _a : A, D_A := sum_le_sum fun a _ => hA a
      _ = Fintype.card A * D_A := by rw [sum_const, card_univ, smul_eq_mul]
      _ = D_A * Fintype.card A := mul_comm _ _
  let redPairs : Finset (A × A) := univ.filter (fun p => rAdj G thr p.1 p.2)
  have hsum2 : ∑ t : B, (lightPairs (heavyAdj G thr) (nbrB G t)).card ≤
      (thr - 1) * ∑ u : A, (rNbr G thr u).card := by
    have hsub : ∀ t : B, lightPairs (heavyAdj G thr) (nbrB G t) ⊆
        redPairs.filter (fun p => t ∈ commonNbrs G p.1 p.2) := by
      intro t ⟨u, v⟩ hp
      obtain ⟨hprod, hne, hnh⟩ := mem_filter.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp hprod
      have hcomm : G.adj u t ∧ G.adj v t := ⟨mem_nbrB.mp hu, mem_nbrB.mp hv⟩
      have hlt : (commonNbrs G u v).card < thr := by simp only [heavyAdj] at hnh; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne,
        Finset.card_pos.mpr ⟨t, mem_commonNbrs.mpr hcomm⟩, hlt⟩, mem_commonNbrs.mpr hcomm⟩
    calc ∑ t : B, (lightPairs (heavyAdj G thr) (nbrB G t)).card
        ≤ ∑ t : B, (redPairs.filter (fun p => t ∈ commonNbrs G p.1 p.2)).card :=
          sum_le_sum fun t _ => card_le_card (hsub t)
      _ = ∑ p ∈ redPairs, (commonNbrs G p.1 p.2).card := by
          simp only [Finset.card_filter]; rw [sum_comm]
          exact sum_congr rfl fun p _ => by simp only [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ _p ∈ redPairs, (thr - 1) := sum_le_sum fun p hp => by
          have := (mem_filter.mp hp).2.2.2; omega
      _ = redPairs.card * (thr - 1) := by rw [sum_const, smul_eq_mul]
      _ = (thr - 1) * ∑ u : A, (rNbr G thr u).card := by
          rw [mul_comm]; congr 1
          simp only [redPairs, Finset.card_filter, ← univ_product_univ, sum_product]
          refine sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          exact congrArg Finset.card (by ext v; simp)
  calc ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1)
      ≤ ∑ t : B, (k_ram * (nbrB G t).card +
          k_ram ^ 2 * (lightPairs (heavyAdj G thr) (nbrB G t)).card) := sum_le_sum fun t _ => hpt t
    _ = k_ram * ∑ t : B, (nbrB G t).card +
          k_ram ^ 2 * ∑ t : B, (lightPairs (heavyAdj G thr) (nbrB G t)).card := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ k_ram * (D_A * Fintype.card A) +
          k_ram ^ 2 * ((thr - 1) * ∑ u : A, (rNbr G thr u).card) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hsum1) (Nat.mul_le_mul_left _ hsum2)
    _ = _ := by ring

private lemma greedy_rainbow_lower {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (thr D_B : ℕ) (b₀ : B)
    (hB : ∀ t, (nbrB G t).card ≤ D_B)
    (hE : 8 * D_B * Fintype.card A ≤ ∑ u : A, (rNbr G thr u).card) :
    (∑ u : A, (rNbr G thr u).card) ^ 3 ≤
      32 * Fintype.card A ^ 2 * ∑ T ∈ distTriples A, rcount G thr b₀ T := by
  classical
  let E := ∑ u : A, (rNbr G thr u).card
  let f : A → ℕ := fun u => if 4 * D_B ≤ (rNbr G thr u).card then (rNbr G thr u).card else 0
  have hsum_f : E ≤ ∑ u : A, f u + 4 * D_B * Fintype.card A := by
    have hpt : ∀ u : A, (rNbr G thr u).card ≤ f u + 4 * D_B := fun u => by
      simp only [f]; split_ifs with h <;> omega
    calc E ≤ ∑ u : A, (f u + 4 * D_B) := sum_le_sum fun u _ => hpt u
      _ = ∑ u : A, f u + Fintype.card A * (4 * D_B) := by
          rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
      _ = ∑ u : A, f u + 4 * D_B * Fintype.card A := by ring
  have hE2 : E ≤ 2 * ∑ u : A, f u := by
    have h48 : 8 * D_B * Fintype.card A = 2 * (4 * D_B * Fintype.card A) := by ring
    dsimp only [E] at hsum_f ⊢; linarith only [hE, hsum_f, h48]
  have hW_eq : ∑ T ∈ distTriples A, rcount G thr b₀ T =
      ∑ u : A, ((distTriples A).filter (fun T => isRainbow G thr b₀ T u)).card := by
    simp only [rcount, rainbowNbrs, Finset.card_filter]; exact sum_comm
  have hpt_cube : ∀ u : A, f u ^ 3 ≤
      4 * ((distTriples A).filter (fun T => isRainbow G thr b₀ T u)).card := by
    intro u
    simp only [f]
    split_ifs with hu
    · set k := (rNbr G thr u).card
      set Nu := rNbr G thr u
      let good := (Nu ×ˢ Nu ×ˢ Nu).filter (fun T =>
        rCol G b₀ u T.1 ≠ rCol G b₀ u T.2.1 ∧
        rCol G b₀ u T.1 ≠ rCol G b₀ u T.2.2 ∧
        rCol G b₀ u T.2.1 ≠ rCol G b₀ u T.2.2)
      have hsub : good ⊆ (distTriples A).filter (fun T => isRainbow G thr b₀ T u) := by
        intro ⟨x, y, z⟩ hT
        obtain ⟨hprod, c12, c13, c23⟩ := mem_filter.mp hT
        obtain ⟨hx, hprod2⟩ := mem_product.mp hprod
        obtain ⟨hy, hz⟩ := mem_product.mp hprod2
        exact mem_filter.mpr ⟨mem_distTriples.mpr
          ⟨fun h => c12 (h ▸ rfl), fun h => c13 (h ▸ rfl), fun h => c23 (h ▸ rfl)⟩,
          mem_rNbr.mp hx, mem_rNbr.mp hy, mem_rNbr.mp hz, c12, c13, c23⟩
      have hgood_eq : good.card =
          ∑ x ∈ Nu, ∑ y ∈ Nu.filter (fun y => rCol G b₀ u x ≠ rCol G b₀ u y),
            (Nu.filter (fun z => rCol G b₀ u x ≠ rCol G b₀ u z ∧
              rCol G b₀ u y ≠ rCol G b₀ u z)).card := by
        simp only [good, Finset.card_filter, sum_product]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        by_cases hxy : rCol G b₀ u x ≠ rCol G b₀ u y <;> simp [hxy]
      have hgood_ge : k * (k - D_B) * (k - 2 * D_B) ≤ good.card := by
        rw [hgood_eq]
        calc k * (k - D_B) * (k - 2 * D_B)
            = ∑ _x ∈ Nu, (k - D_B) * (k - 2 * D_B) := by rw [sum_const, smul_eq_mul, mul_assoc]
          _ ≤ _ := by
              refine sum_le_sum fun x _ => ?_
              have hy_card : k - D_B ≤ (Nu.filter (fun y => rCol G b₀ u x ≠ rCol G b₀ u y)).card := by
                have htot := Finset.card_filter_add_card_filter_not (s := Nu)
                  (fun y => rCol G b₀ u y = rCol G b₀ u x)
                have hle := card_rNbr_col_le G thr D_B b₀ hB u (rCol G b₀ u x)
                have heq : Nu.filter (fun y => rCol G b₀ u x ≠ rCol G b₀ u y) =
                    Nu.filter (fun y => ¬ rCol G b₀ u y = rCol G b₀ u x) := by
                  ext y; simp [ne_comm]
                rw [heq]; dsimp only [k, Nu] at htot hle ⊢; omega
              calc (k - D_B) * (k - 2 * D_B)
                  ≤ (Nu.filter (fun y => rCol G b₀ u x ≠ rCol G b₀ u y)).card * (k - 2 * D_B) :=
                    Nat.mul_le_mul_right _ hy_card
                _ = ∑ _y ∈ Nu.filter (fun y => rCol G b₀ u x ≠ rCol G b₀ u y), (k - 2 * D_B) := by
                    rw [sum_const, smul_eq_mul]
                _ ≤ _ := by
                    refine sum_le_sum fun y _ => ?_
                    let bx := Nu.filter (fun z => rCol G b₀ u z = rCol G b₀ u x)
                    let by' := Nu.filter (fun z => rCol G b₀ u z = rCol G b₀ u y)
                    let ok := Nu.filter (fun z => rCol G b₀ u x ≠ rCol G b₀ u z ∧
                      rCol G b₀ u y ≠ rCol G b₀ u z)
                    have hcov : Nu ⊆ ok ∪ (bx ∪ by') := by
                      intro z hz
                      simp only [ok, bx, by', mem_union, mem_filter]
                      by_cases h1 : rCol G b₀ u z = rCol G b₀ u x
                      · exact Or.inr (Or.inl ⟨hz, h1⟩)
                      · by_cases h2 : rCol G b₀ u z = rCol G b₀ u y
                        · exact Or.inr (Or.inr ⟨hz, h2⟩)
                        · exact Or.inl ⟨hz, Ne.symm h1, Ne.symm h2⟩
                    have h1 := card_le_card hcov
                    have h2 := card_union_le ok (bx ∪ by')
                    have h3 := card_union_le bx by'
                    have h4 := card_rNbr_col_le G thr D_B b₀ hB u (rCol G b₀ u x)
                    have h5 := card_rNbr_col_le G thr D_B b₀ hB u (rCol G b₀ u y)
                    dsimp only [ok, bx, by', k, Nu] at h1 h2 h3 h4 h5 ⊢
                    omega
      have hk_ge : k ^ 3 ≤ 4 * (k * (k - D_B) * (k - 2 * D_B)) := by
        have h1 : k ≤ 2 * (k - D_B) := by omega
        have h2 : k ≤ 2 * (k - 2 * D_B) := by omega
        have h3 : k * k ≤ (2 * (k - D_B)) * (2 * (k - 2 * D_B)) := Nat.mul_le_mul h1 h2
        calc k ^ 3 = k * (k * k) := by ring
          _ ≤ k * ((2 * (k - D_B)) * (2 * (k - 2 * D_B))) := Nat.mul_le_mul_left k h3
          _ = 4 * (k * (k - D_B) * (k - 2 * D_B)) := by ring
      have hsc := card_le_card hsub
      omega
    · simp
  have hcs := cube_sum_le_nat (univ : Finset A) f
  rw [card_univ] at hcs
  have hsum_cube : ∑ u : A, f u ^ 3 ≤ 4 * ∑ T ∈ distTriples A, rcount G thr b₀ T := by
    rw [hW_eq, mul_sum]; exact sum_le_sum fun u _ => hpt_cube u
  calc E ^ 3 ≤ (2 * ∑ u : A, f u) ^ 3 := Nat.pow_le_pow_left hE2 3
    _ = 8 * (∑ u : A, f u) ^ 3 := by ring
    _ ≤ 8 * (Fintype.card A ^ 2 * ∑ u : A, f u ^ 3) := Nat.mul_le_mul_left 8 hcs
    _ ≤ 8 * (Fintype.card A ^ 2 * (4 * ∑ T ∈ distTriples A, rcount G thr b₀ T)) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hsum_cube)
    _ = _ := by ring

private lemma third_moment_filtered {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (thr D_B m C_tri R₀ : ℕ) (b₀ : B)
    (hm1 : 1 ≤ m) (hB : ∀ t, (nbrB G t).card ≤ D_B)
    (GoodT : A × A × A → Prop) [DecidablePred GoodT]
    (hGood_pack : ∀ T, GoodT T → MaxPackAtMost G thr b₀ T m)
    (hGood_tri : ∀ t : B, ∀ S ⊆ nbrB G t, R₀ ≤ S.card →
      S.card ^ 3 ≤ C_tri * ((light3 G thr S).filter GoodT).card) :
    let K_pin := 9 * m
    let K_com := 3 * m + 3 * (thr - 1)
    let r0 := max 1 (K_pin * R₀)
    ∑ T ∈ (distTriples A).filter GoodT, (rcount G thr b₀ T) ^ 3 ≤
      r0 ^ 2 * (∑ T ∈ (distTriples A).filter GoodT, rcount G thr b₀ T) +
      (C_tri * K_pin ^ 3 * 3 * K_com ^ 2 * 2) * D_B ^ 4 *
        ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
  classical
  intro K_pin K_com r0
  let All := (distTriples A).filter GoodT
  let Small := All.filter (fun T => rcount G thr b₀ T < r0)
  let Big := All.filter (fun T => r0 ≤ rcount G thr b₀ T)
  have hsplit : ∑ T ∈ All, (rcount G thr b₀ T) ^ 3 =
      ∑ T ∈ Small, (rcount G thr b₀ T) ^ 3 + ∑ T ∈ Big, (rcount G thr b₀ T) ^ 3 := by
    have hd : Disjoint Small Big := by
      rw [disjoint_left]; intro T h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hu : Small ∪ Big = All := by
      ext T; simp only [Small, Big, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h => by
        by_cases hc : rcount G thr b₀ T < r0
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, by omega⟩⟩
    rw [← sum_union hd, hu]
  have hSmall : ∑ T ∈ Small, (rcount G thr b₀ T) ^ 3 ≤
      r0 ^ 2 * ∑ T ∈ All, rcount G thr b₀ T := by
    rw [mul_sum]
    calc ∑ T ∈ Small, (rcount G thr b₀ T) ^ 3
        ≤ ∑ T ∈ Small, r0 ^ 2 * rcount G thr b₀ T := sum_le_sum fun T hT => by
          have hlt : rcount G thr b₀ T ≤ r0 := le_of_lt (mem_filter.mp hT).2
          have hsq : rcount G thr b₀ T ^ 2 ≤ r0 ^ 2 := Nat.pow_le_pow_left hlt 2
          calc rcount G thr b₀ T ^ 3 = rcount G thr b₀ T ^ 2 * rcount G thr b₀ T := by ring
            _ ≤ r0 ^ 2 * rcount G thr b₀ T := Nat.mul_le_mul_right _ hsq
      _ ≤ ∑ T ∈ All, r0 ^ 2 * rcount G thr b₀ T := sum_le_sum_of_subset (filter_subset _ _)
  have hex_pin : ∀ T ∈ Big, ∃ (j : Fin 3) (t : B),
      let S := (rainbowNbrs G thr b₀ T).filter (fun u => rCol G b₀ u (tAt T j) = t)
      rcount G thr b₀ T ≤ K_pin * S.card := by
    intro T hT
    have hTall := (mem_filter.mp hT).1
    have hrg : GoodT T := (mem_filter.mp hTall).2
    have hne : (rainbowNbrs G thr b₀ T).Nonempty := Finset.card_pos.mp (by
      have := (mem_filter.mp hT).2; simp only [rcount, r0] at this; omega)
    obtain ⟨F, hFc, hF⟩ := fact1_hit_set G thr b₀ T m (hGood_pack T hrg)
    obtain ⟨j, t, _, hle⟩ := exists_pinned_col G b₀ T (rainbowNbrs G thr b₀ T) F hne hF
    refine ⟨j, t, le_trans hle (Nat.mul_le_mul_right _ (by omega))⟩
  let jOf (T : A × A × A) : Fin 3 := if h : T ∈ Big then (hex_pin T h).choose else 0
  let tOf (T : A × A × A) : B := if h : T ∈ Big then (hex_pin T h).choose_spec.choose else b₀
  let sOf (T : A × A × A) : Finset A :=
    (rainbowNbrs G thr b₀ T).filter (fun u => rCol G b₀ u (tAt T (jOf T)) = tOf T)
  have hjts : ∀ T ∈ Big, rcount G thr b₀ T ≤ K_pin * (sOf T).card := fun T hT => by
    simpa only [sOf, jOf, tOf, hT, ↓reduceDIte] using (hex_pin T hT).choose_spec.choose_spec
  let lOf (T : A × A × A) : Finset (A × A × A) := (light3 G thr (sOf T)).filter GoodT
  have hBig_le : ∑ T ∈ Big, (rcount G thr b₀ T) ^ 3 ≤
      C_tri * K_pin ^ 3 * ∑ T ∈ Big, (lOf T).card := by
    rw [mul_sum]
    refine sum_le_sum fun T hT => ?_
    have hle := hjts T hT
    have hSsub : sOf T ⊆ nbrB G (tOf T) := by
      intro u hu
      obtain ⟨hur, hcol⟩ := mem_filter.mp hu
      exact mem_nbrB.mpr (hcol ▸ rCol_adj_left (isRainbow_tAt (mem_rainbowNbrs.mp hur) (jOf T)))
    have hR0 : R₀ ≤ (sOf T).card := by
      have hr := (mem_filter.mp hT).2
      have h1 : K_pin * R₀ ≤ K_pin * (sOf T).card := by omega
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have htri := hGood_tri (tOf T) (sOf T) hSsub hR0
    calc (rcount G thr b₀ T) ^ 3 ≤ (K_pin * (sOf T).card) ^ 3 := Nat.pow_le_pow_left hle 3
      _ = K_pin ^ 3 * (sOf T).card ^ 3 := by ring
      _ ≤ K_pin ^ 3 * (C_tri * (lOf T).card) := Nat.mul_le_mul_left _ htri
      _ = C_tri * K_pin ^ 3 * (lOf T).card := by ring
  let LHS := Big.sigma lOf
  have hLHS_card : ∑ T ∈ Big, (lOf T).card = LHS.card := (card_sigma _ _).symm
  let com (I : A × A × A) := rNbr G thr I.1 ∩ rNbr G thr I.2.1 ∩ rNbr G thr I.2.2
  let T2 := (univ : Finset B).filter (fun t => 2 ≤ (nbrB G t).card)
  let RHS := ((univ : Finset (Fin 3)) ×ˢ T2).sigma fun p : Fin 3 × B =>
    ((light3 G thr (nbrB G p.2)).filter GoodT).sigma fun I =>
      nbrB G p.2 ×ˢ com I ×ˢ com I
  have hLHS_le_RHS : LHS.card ≤ RHS.card := by
    refine card_le_card_of_injOn
      (fun p => ⟨(jOf p.1, tOf p.1), ⟨p.2, (tAt p.1 (jOf p.1),
        tOth1 p.1 (jOf p.1), tOth2 p.1 (jOf p.1))⟩⟩) ?_ ?_
    · rintro ⟨T, I⟩ hp
      obtain ⟨hT, hI⟩ := mem_sigma.mp (mem_coe.mp hp)
      have hSsub : sOf T ⊆ nbrB G (tOf T) := by
        intro u hu
        obtain ⟨hur, hcol⟩ := mem_filter.mp hu
        exact mem_nbrB.mpr (hcol ▸ rCol_adj_left (isRainbow_tAt (mem_rainbowNbrs.mp hur) (jOf T)))
      have hSne : (sOf T).Nonempty := Finset.card_pos.mp (by
        have h1 := hjts T hT
        have h2 : 1 ≤ rcount G thr b₀ T := le_trans (le_max_left _ _) (mem_filter.mp hT).2
        by_contra h0
        have heq0 : (sOf T).card = 0 := by omega
        rw [heq0, mul_zero] at h1; omega)
      obtain ⟨u₀, hu₀⟩ := hSne
      obtain ⟨hu₀r, hu₀c⟩ := mem_filter.mp hu₀
      have hu₀a : rAdj G thr u₀ (tAt T (jOf T)) := isRainbow_tAt (mem_rainbowNbrs.mp hu₀r) (jOf T)
      have ha_mem : tAt T (jOf T) ∈ nbrB G (tOf T) :=
        mem_nbrB.mpr (hu₀c ▸ rCol_adj_right hu₀a)
      have h2_bt : 2 ≤ (nbrB G (tOf T)).card := by
        have hpair : ({u₀, tAt T (jOf T)} : Finset A) ⊆ nbrB G (tOf T) :=
          insert_subset (hSsub hu₀) (singleton_subset_iff.mpr ha_mem)
        have hc := card_le_card hpair
        rwa [card_pair hu₀a.1] at hc
      obtain ⟨hIl, hIg⟩ := mem_filter.mp hI
      obtain ⟨hI1, hI2, hI3, hIlight⟩ := mem_light3.mp hIl
      have hoth : ∀ u ∈ sOf T,
          rAdj G thr u (tOth1 T (jOf T)) ∧ rAdj G thr u (tOth2 T (jOf T)) := fun u hu =>
        isRainbow_tOth (mem_rainbowNbrs.mp (mem_filter.mp hu).1) (jOf T)
      exact mem_coe.mpr (mem_sigma.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h2_bt⟩⟩,
        mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_light3.mpr ⟨hSsub hI1, hSsub hI2, hSsub hI3, hIlight⟩, hIg⟩,
          mem_product.mpr ⟨ha_mem, mem_product.mpr
            ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨mem_rNbr.mpr (hoth _ hI1).1, mem_rNbr.mpr (hoth _ hI2).1⟩,
                mem_rNbr.mpr (hoth _ hI3).1⟩,
             mem_inter.mpr ⟨mem_inter.mpr ⟨mem_rNbr.mpr (hoth _ hI1).2, mem_rNbr.mpr (hoth _ hI2).2⟩,
                mem_rNbr.mpr (hoth _ hI3).2⟩⟩⟩⟩⟩)
    · rintro ⟨T₁, I₁⟩ _ ⟨T₂, I₂⟩ _ heq
      have hval := congrArg (fun x : Σ _ : Fin 3 × B, Σ _ : A × A × A, A × A × A =>
        (x.1.1, x.2.2.1, x.2.1, x.2.2.2.1, x.2.2.2.2)) heq
      dsimp only at hval
      rcases Prod.mk.inj hval with ⟨hj, hrest⟩
      rcases Prod.mk.inj hrest with ⟨ha, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hI, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hb₁, hb₂⟩
      refine Sigma.ext ?_ (heq_of_eq hI)
      rw [← mkTriple_tAt (jOf T₁) T₁, ← mkTriple_tAt (jOf T₂) T₂, ha, hb₁, hb₂, hj]
  have hRHS_card : RHS.card ≤
      3 * K_com ^ 2 * 2 * D_B ^ 4 * ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
    simp only [RHS, card_sigma, card_product]
    rw [sum_product]; dsimp only
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hinner : ∑ t ∈ T2, ∑ I ∈ (light3 G thr (nbrB G t)).filter GoodT,
          (nbrB G t).card * ((com I).card * (com I).card) ≤
        K_com ^ 2 * 2 * D_B ^ 4 * ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
      rw [mul_sum]
      refine le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset (filter_subset _ _))
      have h2 : 2 ≤ (nbrB G t).card := (mem_filter.mp ht).2
      set kt := (nbrB G t).card
      have hktB : kt ≤ D_B := hB t
      have hI_le : ((light3 G thr (nbrB G t)).filter GoodT).card ≤ kt ^ 3 := by
        calc _ ≤ (light3 G thr (nbrB G t)).card := card_filter_le _ _
          _ ≤ (nbrB G t ×ˢ nbrB G t ×ˢ nbrB G t).card := card_le_card fun _ h => by
                obtain ⟨a, b, c, _⟩ := mem_light3.mp h
                exact mem_product.mpr ⟨a, mem_product.mpr ⟨b, c⟩⟩
          _ = kt ^ 3 := by simp only [card_product, kt]; ring
      have hsumI : ∑ I ∈ (light3 G thr (nbrB G t)).filter GoodT, (com I).card * (com I).card ≤
          kt ^ 3 * (K_com * D_B) ^ 2 := by
        calc _ ≤ ∑ _I ∈ (light3 G thr (nbrB G t)).filter GoodT, (K_com * D_B) ^ 2 :=
              sum_le_sum fun I hI => by
                obtain ⟨hIl, hIg⟩ := mem_filter.mp hI
                rw [sq]
                have hc := fact2_common_card G thr D_B b₀ I m hB (mem_light3.mp hIl).2.2.2
                  (hGood_pack I hIg)
                exact Nat.mul_le_mul hc hc
          _ = ((light3 G thr (nbrB G t)).filter GoodT).card * (K_com * D_B) ^ 2 := by
              rw [sum_const, smul_eq_mul]
          _ ≤ kt ^ 3 * (K_com * D_B) ^ 2 := Nat.mul_le_mul_right _ hI_le
      have hkt4 : kt ^ 4 ≤ 2 * D_B ^ 2 * (kt * (kt - 1)) := by
        have ha : kt ≤ 2 * (kt - 1) := by omega
        have hb : kt ^ 2 ≤ D_B ^ 2 := Nat.pow_le_pow_left hktB 2
        calc kt ^ 4 = kt ^ 2 * (kt * kt) := by ring
          _ ≤ D_B ^ 2 * (kt * (2 * (kt - 1))) := Nat.mul_le_mul hb (Nat.mul_le_mul_left kt ha)
          _ = 2 * D_B ^ 2 * (kt * (kt - 1)) := by ring
      rw [← mul_sum]
      calc kt * ∑ I ∈ (light3 G thr (nbrB G t)).filter GoodT, (com I).card * (com I).card
          ≤ kt * (kt ^ 3 * (K_com * D_B) ^ 2) := Nat.mul_le_mul_left kt hsumI
        _ = kt ^ 4 * (K_com * D_B) ^ 2 := by ring
        _ ≤ (2 * D_B ^ 2 * (kt * (kt - 1))) * (K_com * D_B) ^ 2 := Nat.mul_le_mul_right _ hkt4
        _ = K_com ^ 2 * 2 * D_B ^ 4 * (kt * (kt - 1)) := by ring
    calc 3 * _ ≤ 3 * (K_com ^ 2 * 2 * D_B ^ 4 * ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1)) :=
          Nat.mul_le_mul_left 3 hinner
      _ = _ := by ring
  have hBig : ∑ T ∈ Big, (rcount G thr b₀ T) ^ 3 ≤
      (C_tri * K_pin ^ 3 * 3 * K_com ^ 2 * 2) * D_B ^ 4 *
        ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
    calc ∑ T ∈ Big, (rcount G thr b₀ T) ^ 3
        ≤ C_tri * K_pin ^ 3 * RHS.card := by
          rw [hLHS_card] at hBig_le; exact le_trans hBig_le (Nat.mul_le_mul_left _ hLHS_le_RHS)
      _ ≤ C_tri * K_pin ^ 3 *
            (3 * K_com ^ 2 * 2 * D_B ^ 4 * ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1)) :=
          Nat.mul_le_mul_left _ hRHS_card
      _ = _ := by ring
  linarith only [hsplit, hSmall, hBig]

private lemma no_heavy_clique6_of_S3Free {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (hS3 : OrientedS3Free G) :
    ¬ HasClique (heavyAdj G 9) univ 6 := by
  rintro ⟨T, _, hTc, hTcl⟩
  have hfin := Finset.equivFinOfCardEq hTc
  let v : Fin 6 → A := fun i => (hfin.symm i).1
  have hv_inj : Function.Injective v := fun i j h => hfin.symm.injective (Subtype.ext h)
  let base : Fin 3 → A := fun i => v ⟨i.1, by have := i.isLt; omega⟩
  let centre : Fin 3 → A := fun j => v ⟨3 + j.1, by have := j.isLt; omega⟩
  let S : Fin 9 → Finset B := fun r =>
    commonNbrs G (base ⟨r.1 / 3, by have := r.isLt; omega⟩)
      (centre ⟨r.1 % 3, by have := r.isLt; omega⟩)
  have hS : ∀ r : Fin 9, 9 ≤ (S r).card := fun r => by
    refine hTcl _ (hfin.symm _).2 _ (hfin.symm _).2 (hv_inj.ne ?_)
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  obtain ⟨pick, hpick_inj, hpick_mem⟩ := greedy_distinct_pick 9 S hS
  let sub : Fin 3 × Fin 3 → B := fun p => pick ⟨3 * p.1.1 + p.2.1, by
    have := p.1.isLt; have := p.2.isLt; omega⟩
  refine hS3 ⟨base, centre, sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h; have := congrArg Fin.val (hv_inj h); exact Fin.ext this
  · intro i j h; have := congrArg Fin.val (hv_inj h); dsimp only at this; exact Fin.ext (by omega)
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hv : 3 * i₁.1 + j₁.1 = 3 * i₂.1 + j₂.1 := congrArg Fin.val (hpick_inj h)
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · intro i j h; have hv : i.1 = 3 + j.1 := congrArg Fin.val (hv_inj h); have := i.isLt; omega
  · intro i j
    have hm := mem_commonNbrs.mp (hpick_mem ⟨3 * i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩)
    have h1 : (⟨(3 * i.1 + j.1) / 3, by have := i.isLt; have := j.isLt; omega⟩ : Fin 3) = i :=
      Fin.ext (by dsimp only; have := j.isLt; omega)
    simpa only [S, h1] using hm.1
  · intro i j
    have hm := mem_commonNbrs.mp (hpick_mem ⟨3 * i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩)
    have h2 : (⟨(3 * i.1 + j.1) % 3, by have := i.isLt; have := j.isLt; omega⟩ : Fin 3) = j :=
      Fin.ext (by dsimp only; have := j.isLt; omega)
    simpa only [S, h2] using hm.2

private lemma local_p1 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (D_A : ℕ) (hS3 : OrientedS3Free G)
    (hA : ∀ a, (nbrA G a).card ≤ D_A) :
    ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) ≤
      6 * D_A * Fintype.card A + 288 * ∑ u : A, (rNbr G 9 u).card := by
  have := p1_bound G 9 D_A 6 (by norm_num) hA (no_heavy_clique6_of_S3Free G hS3)
  simpa using this

private lemma local_p2 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (D_B : ℕ) (b₀ : B) (hS3 : OrientedS3Free G)
    (hB : ∀ t, (nbrB G t).card ≤ D_B) :
    ∑ T ∈ distTriples A, (rcount G 9 b₀ T) ^ 3 ≤
      378 ^ 2 * (∑ T ∈ distTriples A, rcount G 9 b₀ T) +
      (5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2) * D_B ^ 4 *
        ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
  classical
  have hcl := no_heavy_clique6_of_S3Free G hS3
  have h := third_moment_filtered G 9 D_B 2 (5 * 21 ^ 3) 21 b₀ (by norm_num) hB
    (fun T => isDist3 T)
    (fun T hT => maxPack_two_of_S3Free G 9 b₀ hS3 hT)
    (fun t S _ hSc => by
      have hram : ramseyBound 6 = 21 := by decide
      have hlt := card_light3_ge G 9 6 (by norm_num) S
        (fun ⟨C, _, hc, hcl'⟩ => hcl ⟨C, subset_univ _, hc, hcl'⟩) (hram ▸ hSc)
      rw [hram] at hlt
      have heq : (light3 G 9 S).filter isDist3 = light3 G 9 S := by
        ext T; simp only [mem_filter, and_iff_left_iff_imp]; intro hI; exact (mem_light3.mp hI).2.2.2.1
      rwa [heq])
  have heq : (distTriples A).filter isDist3 = distTriples A := by
    ext T; simp only [mem_filter, and_iff_left_iff_imp]; intro hT; exact mem_distTriples.mp hT
  rw [heq] at h; simpa using h

private lemma local_incidence_bound :
    ∃ K_loc : ℝ, 0 < K_loc ∧
      ∀ {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (G : BipGraph A B) (D_A D_B : ℕ),
        OrientedS3Free G →
        (∀ a, (nbrA G a).card ≤ D_A) →
        (∀ b, (nbrB G b).card ≤ D_B) →
        D_B ≤ D_A →
        ((∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) : ℕ) : ℝ) ≤
          K_loc * ((D_A : ℝ) * (Fintype.card A : ℝ) +
            (Fintype.card A : ℝ) ^ ((5 : ℝ) / 3) +
            (D_B : ℝ) ^ ((1 : ℝ) / 2) * (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2)) := by
  let C₁ : ℝ := 378 ^ 2
  let C₂ : ℝ := 5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2
  let C₃ : ℝ := 289 * C₂
  let K : ℝ := 1 + (6 + 288 * 12) + 289 * (2048 * C₁) ^ ((1 : ℝ) / 6) +
    289 * (65536 * C₃) ^ ((1 : ℝ) / 8)
  have hC₁ : 0 < C₁ := by norm_num [C₁]
  have hC₃ : 0 < C₃ := by norm_num [C₃, C₂]
  have hK : 0 < K := by
    have a := Real.rpow_pos_of_pos (show 0 < 2048 * C₁ by linarith) ((1 : ℝ) / 6)
    have b := Real.rpow_pos_of_pos (show 0 < 65536 * C₃ by linarith) ((1 : ℝ) / 8)
    dsimp only [K]; linarith only [a, b]
  refine ⟨K, hK, ?_⟩
  intro A B _ _ _ _ G D_A D_B hS3 hA hB hBA
  set h : ℕ := Fintype.card A
  set P : ℕ := ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1)
  have ht1 : 0 ≤ (D_A : ℝ) * (h : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht2 : 0 ≤ (h : ℝ) ^ ((5 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht3 : 0 ≤ (D_B : ℝ) ^ ((1 : ℝ) / 2) * (h : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases hBne : Nonempty B
  · obtain ⟨b₀⟩ := hBne
    set E : ℕ := ∑ u : A, (rNbr G 9 u).card
    have hp1 : P ≤ 6 * D_A * h + 288 * E := local_p1 G D_A hS3 hA
    by_cases hEsmall : E ≤ 12 * D_A * h
    · have hPR : (P : ℝ) ≤ (6 + 288 * 12) * ((D_A : ℝ) * (h : ℝ)) := by
        have : P ≤ (6 + 288 * 12) * (D_A * h) := by nlinarith only [hp1, hEsmall]
        exact_mod_cast this
      have hK0 : (6 + 288 * 12 : ℝ) ≤ K := by
        have a := Real.rpow_nonneg (show 0 ≤ 2048 * C₁ by linarith only [hC₁]) ((1 : ℝ) / 6)
        have b := Real.rpow_nonneg (show 0 ≤ 65536 * C₃ by linarith only [hC₃]) ((1 : ℝ) / 8)
        dsimp only [K]; linarith only [a, b]
      nlinarith only [hPR, hK0, hK, ht1, ht2, ht3]
    · have hEbig : 12 * D_A * h < E := by omega
      have hEpos : 1 ≤ E := by omega
      have hP_le_E : P ≤ 289 * E := by
        have h1 : 6 * D_A * h ≤ 12 * D_A * h := Nat.mul_le_mul_right h (Nat.mul_le_mul_right D_A (by norm_num))
        omega
      have h8 : 8 * D_B * h ≤ E := by nlinarith only [hEbig, hBA]
      set W : ℕ := ∑ T ∈ distTriples A, rcount G 9 b₀ T
      have hgreedy : E ^ 3 ≤ 32 * h ^ 2 * W := greedy_rainbow_lower G 9 D_B b₀ hB h8
      have hWpos : 1 ≤ W := by
        by_contra h0
        have hW0 : W = 0 := by omega
        rw [hW0] at hgreedy; simp at hgreedy; omega
      have hhpos : 1 ≤ h := by
        by_contra h0
        have hh0 : h = 0 := by omega
        rw [hh0] at hgreedy; simp at hgreedy; omega
      have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hhpos
      have hER : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hEpos
      have hWR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
      have hD_B_nn : (0 : ℝ) ≤ (D_B : ℝ) := Nat.cast_nonneg _
      have hholder : W ^ 3 ≤ h ^ 6 * ∑ T ∈ distTriples A, (rcount G 9 b₀ T) ^ 3 := by
        have hcs := cube_sum_le_nat (distTriples A) (rcount G 9 b₀)
        have hd3 : (distTriples A).card ≤ h ^ 3 := by
          calc (distTriples A).card ≤ (univ : Finset (A × A × A)).card := card_le_univ _
            _ = h ^ 3 := by simp only [card_univ, Fintype.card_prod, h]; ring
        have hd6 : (distTriples A).card ^ 2 ≤ h ^ 6 := by
          calc _ ≤ (h ^ 3) ^ 2 := Nat.pow_le_pow_left hd3 2
            _ = h ^ 6 := by ring
        exact le_trans hcs (Nat.mul_le_mul_right _ hd6)
      have hp2 := local_p2 G D_B b₀ hS3 hB
      have hp2R : ((∑ T ∈ distTriples A, (rcount G 9 b₀ T) ^ 3 : ℕ) : ℝ) ≤
          C₁ * (W : ℝ) + C₃ * (D_B : ℝ) ^ 4 * (E : ℝ) := by
        have h1 : ((∑ T ∈ distTriples A, (rcount G 9 b₀ T) ^ 3 : ℕ) : ℝ) ≤
            C₁ * (W : ℝ) + C₂ * (D_B : ℝ) ^ 4 * (P : ℝ) := by
          simp only [C₁, C₂, W, P]; exact_mod_cast hp2
        have h2 : (P : ℝ) ≤ 289 * (E : ℝ) := by exact_mod_cast hP_le_E
        have hdb4 : 0 ≤ C₂ * (D_B : ℝ) ^ 4 :=
          mul_nonneg (by norm_num [C₂]) (pow_nonneg hD_B_nn 4)
        have h3 := mul_le_mul_of_nonneg_left h2 hdb4
        simp only [C₃]; linarith
      have hW3 : (W : ℝ) ^ 3 ≤ (h : ℝ) ^ 6 * (C₁ * (W : ℝ) + C₃ * (D_B : ℝ) ^ 4 * (E : ℝ)) := by
        have hhR' : (W : ℝ) ^ 3 ≤ (h : ℝ) ^ 6 * ((∑ T ∈ distTriples A, (rcount G 9 b₀ T) ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast hholder
        exact le_trans hhR' (mul_le_mul_of_nonneg_left hp2R (pow_nonneg hhR.le 6))
      have hE3 : (E : ℝ) ^ 3 ≤ 32 * (h : ℝ) ^ 2 * (W : ℝ) := by exact_mod_cast hgreedy
      have hPR : (P : ℝ) ≤ 289 * (E : ℝ) := by exact_mod_cast hP_le_E
      by_cases hcase : C₃ * (D_B : ℝ) ^ 4 * (E : ℝ) ≤ C₁ * (W : ℝ)
      · have hW2 : (W : ℝ) ^ 2 ≤ 2 * C₁ * (h : ℝ) ^ 6 := by
          have : (W : ℝ) ^ 2 * (W : ℝ) ≤ (2 * C₁ * (h : ℝ) ^ 6) * (W : ℝ) := by
            have := mul_le_mul_of_nonneg_left (show C₁ * (W : ℝ) + C₃ * (D_B : ℝ) ^ 4 * (E : ℝ) ≤
              2 * C₁ * (W : ℝ) by linarith) (pow_nonneg hhR.le 6)
            linarith
          exact le_of_mul_le_mul_right this hWR
        have hE6 : (E : ℝ) ^ 6 ≤ (2048 * C₁) * (h : ℝ) ^ 10 := by
          have a : ((E : ℝ) ^ 3) ^ 2 ≤ (32 * (h : ℝ) ^ 2 * (W : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hER.le 3) hE3 2
          have b := mul_le_mul_of_nonneg_left hW2 (show 0 ≤ 1024 * (h : ℝ) ^ 4 by nlinarith [sq_nonneg ((h : ℝ) ^ 2)])
          linarith
        have hE_le : (E : ℝ) ≤ (2048 * C₁) ^ ((1 : ℝ) / 6) * (h : ℝ) ^ ((5 : ℝ) / 3) := by
          have hp : (E : ℝ) ^ (6 : ℝ) ≤ (2048 * C₁) * (h : ℝ) ^ (10 : ℝ) := by
            simpa only [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
              show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hE6
          have hr := rpow_le_of_pow_le hER.le (by norm_num) hp
          rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hhR.le _),
            ← Real.rpow_mul hhR.le] at hr
          norm_num at hr ⊢; exact hr
        have hK1 : 289 * (2048 * C₁) ^ ((1 : ℝ) / 6) ≤ K := by
          have b := Real.rpow_nonneg (show 0 ≤ 65536 * C₃ by linarith only [hC₃]) ((1 : ℝ) / 8)
          dsimp only [K]; linarith only [b]
        nlinarith only [hPR, hE_le, hK1, hK, ht1, ht2, ht3]
      · have hE9 : (E : ℝ) ^ 9 ≤ (65536 * C₃) * (D_B : ℝ) ^ 4 * (h : ℝ) ^ 12 * (E : ℝ) := by
          have a : ((E : ℝ) ^ 3) ^ 3 ≤ (32 * (h : ℝ) ^ 2 * (W : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (pow_nonneg hER.le 3) hE3 3
          have b : (W : ℝ) ^ 3 ≤ 2 * C₃ * (h : ℝ) ^ 6 * (D_B : ℝ) ^ 4 * (E : ℝ) := by
            have := mul_le_mul_of_nonneg_left (show C₁ * (W : ℝ) + C₃ * (D_B : ℝ) ^ 4 * (E : ℝ) ≤
              2 * C₃ * (D_B : ℝ) ^ 4 * (E : ℝ) by linarith) (pow_nonneg hhR.le 6)
            linarith
          have c := mul_le_mul_of_nonneg_left b (show 0 ≤ 32768 * (h : ℝ) ^ 6 by
            exact mul_nonneg (by norm_num) (pow_nonneg hhR.le 6))
          linarith
        have hE8 : (E : ℝ) ^ 8 ≤ (65536 * C₃) * (D_B : ℝ) ^ 4 * (h : ℝ) ^ 12 :=
          le_of_mul_le_mul_right (by linarith) hER
        have hE_le : (E : ℝ) ≤ (65536 * C₃) ^ ((1 : ℝ) / 8) *
            ((D_B : ℝ) ^ ((1 : ℝ) / 2) * (h : ℝ) ^ ((3 : ℝ) / 2)) := by
          have hp : (E : ℝ) ^ (8 : ℝ) ≤ (65536 * C₃) * ((D_B : ℝ) ^ (4 : ℝ) * (h : ℝ) ^ (12 : ℝ)) := by
            simpa only [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
              show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
              show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc] using hE8
          have hr := rpow_le_of_pow_le hER.le (by norm_num) hp
          rw [Real.mul_rpow (by linarith) (mul_nonneg (Real.rpow_nonneg hD_B_nn _) (Real.rpow_nonneg hhR.le _)),
            Real.mul_rpow (Real.rpow_nonneg hD_B_nn _) (Real.rpow_nonneg hhR.le _),
            ← Real.rpow_mul hD_B_nn, ← Real.rpow_mul hhR.le] at hr
          norm_num at hr ⊢; exact hr
        have hK2 : 289 * (65536 * C₃) ^ ((1 : ℝ) / 8) ≤ K := by
          have a := Real.rpow_nonneg (show 0 ≤ 2048 * C₁ by linarith only [hC₁]) ((1 : ℝ) / 6)
          dsimp only [K]; linarith only [a]
        nlinarith only [hPR, hE_le, hK2, hK, ht1, ht2, ht3]
  · have hP0 : P = 0 := Finset.sum_eq_zero fun t _ => (hBne ⟨t⟩).elim
    rw [hP0, Nat.cast_zero]
    exact mul_nonneg hK.le (by linarith)

private lemma sum_biUnion_le_nat {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (g : α → ℕ) :
    ∑ a ∈ s.biUnion f, g a ≤ ∑ i ∈ s, ∑ a ∈ f i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      rw [biUnion_insert, sum_insert his]
      calc ∑ a ∈ f i ∪ s.biUnion f, g a
          ≤ ∑ a ∈ f i, g a + ∑ a ∈ s.biUnion f, g a := by
            have := Finset.sum_union_inter (s₁ := f i) (s₂ := s.biUnion f) (f := g); omega
        _ ≤ _ := Nat.add_le_add_left ih _

private lemma dyadic_tail_bound :
    ∃ K_tail : ℝ, 0 < K_tail ∧
      ∀ {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (G : BipGraph A B) (D_A : ℕ) (U : Finset A) (D : ℝ),
        OrientedS3Free G →
        (∀ a, (nbrA G a).card ≤ D_A) →
        (∀ b, (nbrB G b).card ≤ D_A) →
        2 ≤ D →
        ((∑ t ∈ univ.filter (fun t : B => D ≤ ((nbrB G t ∩ U).card : ℝ)),
            (nbrB G t ∩ U).card : ℕ) : ℝ) ≤
          K_tail * (((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3)) / D +
            (U.card : ℝ) ^ ((3 : ℝ) / 2) / D ^ ((1 : ℝ) / 2)) := by
  classical
  obtain ⟨K_loc, hK_loc, hloc⟩ := local_incidence_bound
  refine ⟨16 * K_loc, by linarith, ?_⟩
  intro A B _ _ _ _ G D_A U D hS3 hA hB hD
  have hD0 : 0 < D := by linarith
  have hDhalf : 0 < D ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hD0 _
  let Bi (i : ℕ) : Finset B := univ.filter (fun t =>
    D * (2 : ℝ) ^ i ≤ ((nbrB G t ∩ U).card : ℝ) ∧
    ((nbrB G t ∩ U).card : ℝ) < D * (2 : ℝ) ^ (i + 1))
  let Big := univ.filter (fun t : B => D ≤ ((nbrB G t ∩ U).card : ℝ))
  have hcov : Big ⊆ (range (D_A + 1)).biUnion Bi := by
    intro t ht
    have hkt : D ≤ ((nbrB G t ∩ U).card : ℝ) := (mem_filter.mp ht).2
    have hle : (nbrB G t ∩ U).card ≤ D_A := le_trans (card_le_card inter_subset_left) (hB t)
    obtain ⟨i, hi, hlo, hhi⟩ := exists_dyadic_nat (nbrB G t ∩ U).card hD hkt
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by have := mem_range.mp hi; omega),
      mem_filter.mpr ⟨mem_univ _, hlo, hhi⟩⟩
  have hsum_nat : ∑ t ∈ Big, (nbrB G t ∩ U).card ≤
      ∑ i ∈ range (D_A + 1), ∑ t ∈ Bi i, (nbrB G t ∩ U).card := by
    calc ∑ t ∈ Big, (nbrB G t ∩ U).card
        ≤ ∑ t ∈ (range (D_A + 1)).biUnion Bi, (nbrB G t ∩ U).card := sum_le_sum_of_subset hcov
      _ ≤ _ := sum_biUnion_le_nat _ _ _
  have hslice : ∀ i ∈ range (D_A + 1),
      ((∑ t ∈ Bi i, (nbrB G t ∩ U).card : ℕ) : ℝ) ≤
        2 * K_loc * (((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3)) / D *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i +
          2 * ((U.card : ℝ) ^ ((3 : ℝ) / 2) / D ^ ((1 : ℝ) / 2)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i) := by
    intro i _
    set b : ℝ := D * (2 : ℝ) ^ i
    have hb2 : 2 ≤ b := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have hb0 : 0 < b := by linarith
    have hb_half : 0 < b ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hb0 _
    let A' := {a : A // a ∈ U}
    let B' := {t : B // t ∈ Bi i}
    let G' : BipGraph A' B' := ⟨fun a t => G.adj a.1 t.1⟩
    set D_B := min (Nat.floor (2 * b)) D_A
    have hS3' : OrientedS3Free G' := by
      rintro ⟨base, centre, sub, hb, hc, hs, hbc, hab, hac⟩
      exact hS3 ⟨fun j => (base j).1, fun j => (centre j).1, fun p => (sub p).1,
        fun x y h => hb (Subtype.ext h), fun x y h => hc (Subtype.ext h),
        fun x y h => hs (Subtype.ext h), fun x y h => hbc x y (Subtype.ext h), hab, hac⟩
    have hA' : ∀ a : A', (nbrA G' a).card ≤ D_A := fun a => by
      refine le_trans ?_ (hA a.1)
      exact card_le_card_of_injOn Subtype.val
        (fun t ht => mem_coe.mpr ((mem_nbrA (G := G)).mpr ((mem_nbrA (G := G')).mp (mem_coe.mp ht))))
        (fun _ _ _ _ h => Subtype.ext h)
    have hB'eq : ∀ t : B', (nbrB G' t).card = (nbrB G t.1 ∩ U).card := fun t => by
      refine card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha; exact mem_inter.mpr ⟨(mem_nbrB (G := G)).mpr ((mem_nbrB (G := G')).mp ha), a.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro a ha; obtain ⟨h1, h2⟩ := mem_inter.mp ha
        exact ⟨⟨a, h2⟩, (mem_nbrB (G := G')).mpr ((mem_nbrB (G := G)).mp h1), rfl⟩
    have hB' : ∀ t : B', (nbrB G' t).card ≤ D_B := fun t => by
      rw [hB'eq]
      refine le_min ?_ (le_trans (card_le_card inter_subset_left) (hB t.1))
      have hhi := (mem_filter.mp t.2).2.2
      exact Nat.le_floor (by rw [pow_succ] at hhi; linarith)
    have hloc' := hloc G' D_A D_B hS3' hA' hB' (min_le_right _ _)
    rw [Fintype.card_coe] at hloc'
    have hP_eq : ∑ t : B', (nbrB G' t).card * ((nbrB G' t).card - 1) =
        ∑ t ∈ Bi i, (nbrB G t ∩ U).card * ((nbrB G t ∩ U).card - 1) := by
      rw [← sum_coe_sort (Bi i)]
      exact sum_congr rfl fun t _ => by rw [hB'eq]
    have hP_lo : (b / 2) * ((∑ t ∈ Bi i, (nbrB G t ∩ U).card : ℕ) : ℝ) ≤
        ((∑ t ∈ Bi i, (nbrB G t ∩ U).card * ((nbrB G t ∩ U).card - 1) : ℕ) : ℝ) := by
      push_cast; rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have hlo : b ≤ ((nbrB G t ∩ U).card : ℝ) := (mem_filter.mp ht).2.1
      have h2k : 2 ≤ (nbrB G t ∩ U).card := by
        have : (2 : ℝ) ≤ ((nbrB G t ∩ U).card : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith
    have hDB_le : (D_B : ℝ) ≤ 2 * b :=
      le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by linarith))
    have hDB_half : (D_B : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * b ^ ((1 : ℝ) / 2) := by
      calc (D_B : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (2 * b) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hDB_le (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) := Real.mul_rpow (by norm_num) hb0.le
        _ ≤ 2 * b ^ ((1 : ℝ) / 2) := by
            have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            have hpos := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)
            nlinarith
    have hu_nn : 0 ≤ (D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hu32_nn : 0 ≤ (U.card : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hinv1 : b⁻¹ = D⁻¹ * ((2 : ℝ) ^ (-(1 : ℝ))) ^ i := by
      simp only [b, mul_inv]
      congr 1
      rw [← inv_pow, ← Real.rpow_neg_one]
    have hinv2 : (b ^ ((1 : ℝ) / 2))⁻¹ = (D ^ ((1 : ℝ) / 2))⁻¹ * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i := by
      simp only [b]
      rw [Real.mul_rpow hD0.le (pow_nonneg (by norm_num) i), mul_inv]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hq_le : ((2 : ℝ) ^ (-(1 : ℝ))) ^ i ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) i
    have hstep : ((∑ t ∈ Bi i, (nbrB G t ∩ U).card : ℕ) : ℝ) ≤
        2 * K_loc * (((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3)) / b +
          2 * (U.card : ℝ) ^ ((3 : ℝ) / 2) / b ^ ((1 : ℝ) / 2)) := by
      rw [hP_eq] at hloc'
      have h1 : (b / 2) * ((∑ t ∈ Bi i, (nbrB G t ∩ U).card : ℕ) : ℝ) ≤
          K_loc * ((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3) +
            2 * b ^ ((1 : ℝ) / 2) * (U.card : ℝ) ^ ((3 : ℝ) / 2)) := by
        nlinarith only [hP_lo, hloc', hK_loc, mul_le_mul_of_nonneg_right hDB_half hu32_nn]
      set s := b ^ ((1 : ℝ) / 2)
      have hsq : s * s = b := by simp only [s]; rw [← Real.rpow_add hb0]; norm_num
      have ha : b * (((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3)) / b) =
          (D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3) := mul_div_cancel₀ _ hb0.ne'
      have hb' : b * (2 * (U.card : ℝ) ^ ((3 : ℝ) / 2) / s) =
          2 * s * (U.card : ℝ) ^ ((3 : ℝ) / 2) := by
        calc b * (2 * (U.card : ℝ) ^ ((3 : ℝ) / 2) / s)
            = (s * s) * (2 * (U.card : ℝ) ^ ((3 : ℝ) / 2) / s) := by rw [hsq]
          _ = 2 * s * (U.card : ℝ) ^ ((3 : ℝ) / 2) * (s / s) := by ring
          _ = 2 * s * (U.card : ℝ) ^ ((3 : ℝ) / 2) := by rw [div_self hb_half.ne', mul_one]
      have h2 : (b / 2) * (2 * K_loc * (((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3)) / b +
          2 * (U.card : ℝ) ^ ((3 : ℝ) / 2) / s)) =
          K_loc * ((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3) +
            2 * s * (U.card : ℝ) ^ ((3 : ℝ) / 2)) := by
        calc _ = K_loc * (b * (((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3)) / b) +
              b * (2 * (U.card : ℝ) ^ ((3 : ℝ) / 2) / s)) := by ring
          _ = _ := by rw [ha, hb']
      exact le_of_mul_le_mul_left (h2.symm ▸ h1) (by linarith only [hb0])
    refine le_trans hstep (mul_le_mul_of_nonneg_left ?_ (by linarith))
    apply add_le_add
    · rw [div_eq_mul_inv, hinv1, ← mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hq_le (div_nonneg hu_nn hD0.le)
    · rw [div_eq_mul_inv, hinv2, div_eq_mul_inv]; ring_nf; exact le_rfl
  have hsum_R : ((∑ t ∈ Big, (nbrB G t ∩ U).card : ℕ) : ℝ) ≤
      ∑ i ∈ range (D_A + 1), ((∑ t ∈ Bi i, (nbrB G t ∩ U).card : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  refine le_trans hsum_R (le_trans (sum_le_sum hslice) ?_)
  set X₁ := ((D_A : ℝ) * (U.card : ℝ) + (U.card : ℝ) ^ ((5 : ℝ) / 3)) / D
  set X₂ := (U.card : ℝ) ^ ((3 : ℝ) / 2) / D ^ ((1 : ℝ) / 2)
  have hX₁ : 0 ≤ X₁ := div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hD0.le
  have hX₂ : 0 ≤ X₂ := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hDhalf.le
  have hgeom := sum_geom_inv_sqrt2 (D_A + 1)
  rw [← mul_sum]
  have hfac : ∑ i ∈ range (D_A + 1),
      (X₁ * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i + 2 * X₂ * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i) =
      (X₁ + 2 * X₂) * ∑ i ∈ range (D_A + 1), ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
  rw [hfac]
  nlinarith [mul_le_mul_of_nonneg_left hgeom (show 0 ≤ X₁ + 2 * X₂ by linarith)]

private lemma reg_part_bounds {A B : Type*} [Fintype A] [Fintype B]
    (G : BipGraph A B) (C_reg d : ℕ) (hd : 1 ≤ d)
    (hA : ∀ a, d ≤ (nbrA G a).card ∧ (nbrA G a).card ≤ C_reg * d)
    (hB : ∀ b, d ≤ (nbrB G b).card ∧ (nbrB G b).card ≤ C_reg * d) :
    Fintype.card A + Fintype.card B ≤ (C_reg + 1) * Fintype.card B ∧
    Fintype.card A + Fintype.card B ≤ (C_reg + 1) * Fintype.card A := by
  have heq := sum_card_nbrA_eq_nbrB G
  have ha_lo : d * Fintype.card A ≤ ∑ a : A, (nbrA G a).card := by
    calc d * Fintype.card A = ∑ _a : A, d := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun a _ => (hA a).1
  have hb_hi : ∑ b : B, (nbrB G b).card ≤ C_reg * d * Fintype.card B := by
    calc _ ≤ ∑ _b : B, C_reg * d := sum_le_sum fun b _ => (hB b).2
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hb_lo : d * Fintype.card B ≤ ∑ b : B, (nbrB G b).card := by
    calc d * Fintype.card B = ∑ _b : B, d := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun b _ => (hB b).1
  have ha_hi : ∑ a : A, (nbrA G a).card ≤ C_reg * d * Fintype.card A := by
    calc _ ≤ ∑ _a : A, C_reg * d := sum_le_sum fun a _ => (hA a).2
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hAB : Fintype.card A ≤ C_reg * Fintype.card B :=
    Nat.le_of_mul_le_mul_left (by nlinarith) hd
  have hBA : Fintype.card B ≤ C_reg * Fintype.card A :=
    Nat.le_of_mul_le_mul_left (by nlinarith) hd
  constructor <;> nlinarith

private lemma ex_from_reg_K {α : ℝ} (hα : 0 < α)
    (P : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B],
      BipGraph A B → Prop)
    (P_graph : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (hP_hered : ∀ {n : ℕ} {G₀ H : SimpleGraph (Fin n)} (_ : H ≤ G₀)
      {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (Gb : BipGraph A B) (f : A ⊕ B → Fin n),
      Function.Injective f →
      (∀ u v, Gb.toSimpleGraph.Adj u v → H.Adj (f u) (f v)) →
      P_graph G₀ → P Gb)
    (hreg : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ D₀ : ℕ,
      ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (Gb : BipGraph A B) (d : ℕ),
        Nonempty A → Nonempty B → D₀ ≤ d → OrientedS3Free Gb → P Gb →
        (∀ a, d ≤ (nbrA Gb a).card ∧ (nbrA Gb a).card ≤ regConst α * d) →
        (∀ b, d ≤ (nbrB Gb b).card ∧ (nbrB Gb b).card ≤ regConst α * d) →
        (d : ℝ) ≤ C₀ * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((sSup { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree graphK G ∧ P_graph G ∧
          G.edgeSet.ncard = m } : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 + α) := by
  obtain ⟨C₀, hC₀, D₀, hbound⟩ := hreg
  let c : ℝ := max (4 * C₀ + 4) (4 * (D₀ : ℝ) + 4)
  have hc : 0 < c := by have := le_max_left (4 * C₀ + 4) (4 * (D₀ : ℝ) + 4); linarith
  refine ⟨(2 : ℝ) ^ 17 * c, by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 17 by norm_num], ?_⟩
  intro n
  have hB : 0 ≤ (2 : ℝ) ^ 17 * c * (n : ℝ) ^ (1 + α) :=
    mul_nonneg (mul_nonneg (by norm_num) hc.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine cast_sSup_le_of_bound hB ?_
  rintro m ⟨G, hK, hPG, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0
    have he0 : G.edgeSet.ncard = 0 := by
      have : sdirE G univ = 0 := by simp [sdirE]
      rw [sdirE_univ] at this; omega
    simpa [he0] using hB
  · have hVne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨H, part, hHG, hHp, hHe, hHS3⟩ := reduce_K_free_to_oriented_S3_free G hK
    have hHeR : c * (Fintype.card (Fin n) : ℝ) ^ (1 + α) ≤ (H.edgeSet.ncard : ℝ) := by
      rw [Fintype.card_fin]
      have h1 : (G.edgeSet.ncard : ℝ) ≤ (2 : ℝ) ^ 17 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hHe
      nlinarith
    obtain ⟨A, B, _, _, _, _, Gb, f, d, hfinj, hfmap, hpf, hAne, hBne, _, hd, hdegA, hdegB⟩ :=
      extract_regular_bip hα H part hHp hc hVne hHeR
    have hN1 : (1 : ℝ) ≤ ((Fintype.card A + Fintype.card B : ℕ) : ℝ) := by
      have := Fintype.card_pos_iff.mpr hAne
      exact_mod_cast show 1 ≤ Fintype.card A + Fintype.card B by omega
    have hNpow : (1 : ℝ) ≤ ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ α :=
      Real.one_le_rpow hN1 hα.le
    have hD0 : D₀ ≤ d := by
      have hc2 : 4 * (D₀ : ℝ) + 4 ≤ c := le_max_right _ _
      have : (D₀ : ℝ) ≤ (d : ℝ) := by nlinarith
      exact_mod_cast this
    have hS3 : OrientedS3Free Gb := orientedS3Free_of_emb part f hfinj hfmap hpf hHS3
    have hPGb : P Gb := hP_hered hHG Gb f hfinj hfmap hPG
    have hle := hbound A B Gb d hAne hBne hD0 hS3 hPGb hdegA hdegB
    have hc1 : 4 * C₀ + 4 ≤ c := le_max_left _ _
    nlinarith

/-- Individual upper bound `ex(n, K) = O(n^{4/3})`. -/
theorem ex_K_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n graphK : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
  rw [← h43]
  obtain ⟨K_loc, hK_loc, hloc⟩ := local_incidence_bound
  set Cr := regConst ((1 : ℝ) / 3)
  have hCr : 1 ≤ Cr := regConst_pos _
  let M : ℝ := 2 * ((Cr : ℝ) + 1) * K_loc
  let K₁ : ℝ := 3 * M * (Cr : ℝ)
  let K₂ : ℝ := 3 * M
  let K₃ : ℝ := 3 * M * (Cr : ℝ) ^ ((1 : ℝ) / 2)
  let C₀ : ℝ := max 1 (max K₁ (max (K₂ ^ ((1 : ℝ) / 2)) (K₃ ^ ((2 : ℝ) / 3))))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hres := ex_from_reg_K (α := (1 : ℝ) / 3) (by norm_num)
    (fun {_ _ _ _ _ _} _ => True) (fun {_} _ => True)
    (fun {_ _ _} _ {_ _ _ _ _ _} _ _ _ _ _ => trivial)
    ⟨C₀, hC₀, 2, fun A B _ _ _ _ G d hAne _ hd2 hS3 _ hA hB => by
      set N : ℕ := Fintype.card A + Fintype.card B
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        have := Fintype.card_pos_iff.mpr hAne; exact_mod_cast show 1 ≤ N by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hpart := (reg_part_bounds G Cr d (by omega) hA hB).1
      have hP_lo_nat : N * d ^ 2 ≤
          2 * (Cr + 1) * ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
        have h1 : Fintype.card B * (d * (d - 1)) ≤
            ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
          calc Fintype.card B * (d * (d - 1)) = ∑ _t : B, d * (d - 1) := by
                rw [sum_const, card_univ, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun t _ =>
                Nat.mul_le_mul (hB t).1 (Nat.sub_le_sub_right (hB t).1 1)
        have h2 : d ≤ 2 * (d - 1) := by omega
        calc N * d ^ 2 ≤ ((Cr + 1) * Fintype.card B) * (d * (2 * (d - 1))) :=
              Nat.mul_le_mul hpart (by nlinarith)
          _ = 2 * (Cr + 1) * (Fintype.card B * (d * (d - 1))) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h1
      have hP_hi := hloc G (Cr * d) (Cr * d) hS3 (fun a => (hA a).2) (fun b => (hB b).2) le_rfl
      have hAleN : (Fintype.card A : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast show Fintype.card A ≤ N by omega
      have hcomb : (N : ℝ) * (d : ℝ) ^ 2 ≤
          M * (Cr : ℝ) * (d : ℝ) * (N : ℝ) + M * (N : ℝ) ^ ((5 : ℝ) / 3) +
          M * (Cr : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 2) := by
        have h1 : (N : ℝ) * (d : ℝ) ^ 2 ≤
            2 * ((Cr : ℝ) + 1) * ((∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) : ℕ) : ℝ) := by
          exact_mod_cast hP_lo_nat
        have hCr_nn : (0 : ℝ) ≤ (Cr : ℝ) := Nat.cast_nonneg _
        have hM_nn : 0 ≤ M := mul_nonneg (by linarith only [hCr_nn]) hK_loc.le
        have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hP_hi (by linarith only [hCr_nn]))
        have ha1 : (Cr * d : ℝ) * (Fintype.card A : ℝ) ≤ (Cr * d : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hAleN (mul_nonneg hCr_nn hd_pos.le)
        have ha2 : (Fintype.card A : ℝ) ^ ((5 : ℝ) / 3) ≤ (N : ℝ) ^ ((5 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hAleN (by norm_num)
        have ha3 : ((Cr * d : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2) ≤
            (Cr : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) hd_pos.le]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hAleN (by norm_num))
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hd_pos.le _))
        have ha3' : ((Cr * d : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
            (Cr : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Nat.cast_mul, Real.mul_rpow hCr_nn hd_pos.le]
        rw [ha3', Nat.cast_mul] at h2
        have ha3'' : (Cr : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) * (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2) ≤
            (Cr : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hAleN (by norm_num : (0 : ℝ) ≤ 3 / 2))
            (mul_nonneg (Real.rpow_nonneg hCr_nn _) (Real.rpow_nonneg hd_pos.le _))
        have h3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha1 ha2) ha3'') hM_nn
        dsimp only [M] at h3 ⊢
        linarith only [h2, h3, ha3]
      by_cases c1 : (N : ℝ) * (d : ℝ) ^ 2 ≤ K₁ * (d : ℝ) * (N : ℝ)
      · have hdle : (d : ℝ) ≤ K₁ :=
          le_of_mul_le_mul_right (le_of_mul_le_mul_left (by linarith) hNpos) hd_pos
        have h1N : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hN1 (by norm_num)
        have hKC : K₁ ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
        nlinarith
      · by_cases c2 : (N : ℝ) * (d : ℝ) ^ 2 ≤ K₂ * (N : ℝ) ^ ((5 : ℝ) / 3)
        · have hd2' : (d : ℝ) ^ (2 : ℝ) ≤ K₂ * (N : ℝ) ^ ((2 : ℝ) / 3) := by
            have h1 : (N : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) * (K₂ * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
              have hN5 : (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ ((5 : ℝ) / 3) := by
                calc (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)
                    = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
                  _ = (N : ℝ) ^ ((1 : ℝ) + 2 / 3) := (Real.rpow_add hNpos _ _).symm
                  _ = (N : ℝ) ^ ((5 : ℝ) / 3) := by norm_num
              rw [show (N : ℝ) * (K₂ * (N : ℝ) ^ ((2 : ℝ) / 3)) = K₂ * ((N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) by ring, hN5]
              exact c2
            have := le_of_mul_le_mul_left h1 hNpos
            simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using this
          have hr := rpow_le_of_pow_le hd_pos.le (by norm_num) hd2'
          have hK2_nn : 0 ≤ K₂ := mul_nonneg (by norm_num) (mul_nonneg (by
            have : (0 : ℝ) ≤ (Cr : ℝ) := Nat.cast_nonneg _; linarith) hK_loc.le)
          rw [Real.mul_rpow hK2_nn (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le] at hr
          norm_num at hr
          have hKC : K₂ ^ ((1 : ℝ) / 2) ≤ C₀ :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          exact le_trans hr (mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg hNpos.le _))
        · have c3 : (N : ℝ) * (d : ℝ) ^ 2 ≤ K₃ * (d : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 2) := by
            simp only [K₁, K₂, K₃] at c1 c2 ⊢; linarith
          have hd32 : (d : ℝ) ^ ((3 : ℝ) / 2) ≤ K₃ * (N : ℝ) ^ ((1 : ℝ) / 2) := by
            have hfac := mul_pos hNpos (Real.rpow_pos_of_pos hd_pos ((1 : ℝ) / 2))
            refine le_of_mul_le_mul_left ?_ hfac
            have hdl : (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) ^ 2 := by
              rw [← Real.rpow_add hd_pos, show (1 : ℝ) / 2 + 3 / 2 = ((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
            have hnl : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 2) := by
              calc (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)
                  = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
                _ = (N : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hNpos _ _).symm
                _ = (N : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
            calc (N : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((3 : ℝ) / 2)
                = (N : ℝ) * (d : ℝ) ^ 2 := by rw [mul_assoc, hdl]
              _ ≤ K₃ * (d : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 2) := c3
              _ = (N : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 2) * (K₃ * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
                  rw [← hnl]; ring
          have hr := rpow_le_of_pow_le hd_pos.le (by norm_num) hd32
          have hK3_nn : 0 ≤ K₃ := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by
            have : (0 : ℝ) ≤ (Cr : ℝ) := Nat.cast_nonneg _; linarith) hK_loc.le))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          rw [Real.mul_rpow hK3_nn (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le] at hr
          norm_num at hr
          have hKC : K₃ ^ ((2 : ℝ) / 3) ≤ C₀ :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          exact le_trans hr (mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg hNpos.le _))⟩
  obtain ⟨C, hC, hbound⟩ := hres
  refine ⟨C, hC, fun n => ?_⟩
  simpa only [extremalNumber, true_and] using hbound n

end Rainbow

/-! ### Shared `J`-embedding from two disjoint `S_2` copies, and `ex(n, J) = O(n^{4/3})` -/

section IndividualJ

private noncomputable def copyJ_of_two_S2 {A B : Type*} [DecidableEq A] [DecidableEq B] [Fintype B]
    {G : BipGraph A B} {thr : ℕ} {b₀ : B}
    {x₀ x₁ y z u₀ v₀ u₁ v₁ : A} {lam : B}
    (hxy : x₀ ≠ y) (hxz : x₀ ≠ z) (hx'y : x₁ ≠ y) (hx'z : x₁ ≠ z) (hyz : y ≠ z)
    (hu₀ : isRainbow G thr b₀ (x₀, y, z) u₀) (hv₀ : isRainbow G thr b₀ (x₀, y, z) v₀)
    (huv₀ : u₀ ≠ v₀) (hd0 : Disjoint (colSet G b₀ u₀ (x₀, y, z)) (colSet G b₀ v₀ (x₀, y, z)))
    (hu₁ : isRainbow G thr b₀ (x₁, y, z) u₁) (hv₁ : isRainbow G thr b₀ (x₁, y, z) v₁)
    (huv₁ : u₁ ≠ v₁) (hd1 : Disjoint (colSet G b₀ u₁ (x₁, y, z)) (colSet G b₀ v₁ (x₁, y, z)))
    (hdA : Disjoint ({x₀, u₀, v₀} : Finset A) ({x₁, u₁, v₁} : Finset A))
    (hdB : Disjoint (colSet G b₀ u₀ (x₀, y, z) ∪ colSet G b₀ v₀ (x₀, y, z))
      (colSet G b₀ u₁ (x₁, y, z) ∪ colSet G b₀ v₁ (x₁, y, z)))
    (hlam0 : lam ∉ colSet G b₀ u₀ (x₀, y, z) ∪ colSet G b₀ v₀ (x₀, y, z))
    (hlam1 : lam ∉ colSet G b₀ u₁ (x₁, y, z) ∪ colSet G b₀ v₁ (x₁, y, z))
    (hadj0 : G.adj x₀ lam) (hadj1 : G.adj x₁ lam) :
    graphJ.Copy G.toSimpleGraph := by
  let c₀ : Fin 2 → A := fun | 0 => u₀ | 1 => v₀
  let c₁ : Fin 2 → A := fun | 0 => u₁ | 1 => v₁
  let s₀ : Fin 3 → Fin 2 → B := fun b c => rCol G b₀ (c₀ c) (tAt (x₀, y, z) b)
  let s₁ : Fin 3 → Fin 2 → B := fun b c => rCol G b₀ (c₁ c) (tAt (x₁, y, z) b)
  have hdA_ne : ∀ a ∈ ({x₀, u₀, v₀} : Finset A), ∀ b ∈ ({x₁, u₁, v₁} : Finset A), a ≠ b :=
    fun a ha b hb h => Finset.disjoint_left.mp hdA ha (h ▸ hb)
  have gA_inj : Function.Injective (fun
      | (0 : Fin 8) => x₀ | 1 => x₁ | 2 => y | 3 => z
      | 4 => c₀ 0 | 5 => c₀ 1 | 6 => c₁ 0 | 7 => c₁ 1) := by
    let S : Finset A := {x₀, x₁, y, z, u₀, v₀, u₁, v₁}
    have hcard : S.card = 8 := by
      simp only [S]
      rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨hdA_ne x₀ (by simp) x₁ (by simp), hxy, hxz, hu₀.1.1.symm, hv₀.1.1.symm,
            hdA_ne x₀ (by simp) u₁ (by simp), hdA_ne x₀ (by simp) v₁ (by simp)⟩),
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨hx'y, hx'z, (hdA_ne u₀ (by simp) x₁ (by simp)).symm,
            (hdA_ne v₀ (by simp) x₁ (by simp)).symm, hu₁.1.1.symm, hv₁.1.1.symm⟩),
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨hyz, hu₀.2.1.1.symm, hv₀.2.1.1.symm, hu₁.2.1.1.symm, hv₁.2.1.1.symm⟩),
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨hu₀.2.2.1.1.symm, hv₀.2.2.1.1.symm, hu₁.2.2.1.1.symm, hv₁.2.2.1.1.symm⟩),
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨huv₀, hdA_ne u₀ (by simp) u₁ (by simp), hdA_ne u₀ (by simp) v₁ (by simp)⟩),
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton]; push Not
          exact ⟨hdA_ne v₀ (by simp) u₁ (by simp), hdA_ne v₀ (by simp) v₁ (by simp)⟩),
        card_pair huv₁]
    let gA : Fin 8 → A := fun
      | 0 => x₀ | 1 => x₁ | 2 => y | 3 => z
      | 4 => c₀ 0 | 5 => c₀ 1 | 6 => c₁ 0 | 7 => c₁ 1
    have himg : univ.image gA = S := by
      ext a; simp only [mem_image, mem_univ, true_and, S, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [gA, c₀, c₁]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
    have hinj := Finset.injOn_of_card_image_eq (f := gA) (s := univ) (by
      rw [himg, hcard, card_univ, Fintype.card_fin])
    exact fun i j h => hinj (mem_univ i) (mem_univ j) h
  have hs0_mem : ∀ b c, s₀ b c ∈ colSet G b₀ u₀ (x₀, y, z) ∪ colSet G b₀ v₀ (x₀, y, z) := fun b c => by
    fin_cases c
    · exact mem_union_left _ (mem_colSet_iff.mpr ⟨b, rfl⟩)
    · exact mem_union_right _ (mem_colSet_iff.mpr ⟨b, rfl⟩)
  have hs1_mem : ∀ b c, s₁ b c ∈ colSet G b₀ u₁ (x₁, y, z) ∪ colSet G b₀ v₁ (x₁, y, z) := fun b c => by
    fin_cases c
    · exact mem_union_left _ (mem_colSet_iff.mpr ⟨b, rfl⟩)
    · exact mem_union_right _ (mem_colSet_iff.mpr ⟨b, rfl⟩)
  have hrain_inj : ∀ {x u v : A}, isRainbow G thr b₀ (x, y, z) u → isRainbow G thr b₀ (x, y, z) v →
      Disjoint (colSet G b₀ u (x, y, z)) (colSet G b₀ v (x, y, z)) →
      Function.Injective (fun p : Fin 3 × Fin 2 =>
        rCol G b₀ (if p.2 = 0 then u else v) (tAt (x, y, z) p.1)) := by
    intro x u v hu hv hduv ⟨b₁, c₁'⟩ ⟨b₂, c₂'⟩ heq
    dsimp only at heq
    fin_cases c₁' <;> fin_cases c₂' <;> simp at heq
    · have hb : b₁ = b₂ := by
        fin_cases b₁ <;> fin_cases b₂ <;> simp only [tAt] at heq
        all_goals first | rfl | exact (hu.2.2.2.1 heq).elim | exact (hu.2.2.2.1 heq.symm).elim |
          exact (hu.2.2.2.2.1 heq).elim | exact (hu.2.2.2.2.1 heq.symm).elim |
          exact (hu.2.2.2.2.2 heq).elim | exact (hu.2.2.2.2.2 heq.symm).elim
      rw [hb]
    · exact (Finset.disjoint_left.mp hduv (mem_colSet_iff.mpr ⟨b₁, rfl⟩)
        (mem_colSet_iff.mpr ⟨b₂, heq.symm⟩)).elim
    · exact (Finset.disjoint_left.mp hduv (mem_colSet_iff.mpr ⟨b₂, heq.symm⟩)
        (mem_colSet_iff.mpr ⟨b₁, rfl⟩)).elim
    · have hb : b₁ = b₂ := by
        fin_cases b₁ <;> fin_cases b₂ <;> simp only [tAt] at heq
        all_goals first | rfl | exact (hv.2.2.2.1 heq).elim | exact (hv.2.2.2.1 heq.symm).elim |
          exact (hv.2.2.2.2.1 heq).elim | exact (hv.2.2.2.2.1 heq.symm).elim |
          exact (hv.2.2.2.2.2 heq).elim | exact (hv.2.2.2.2.2 heq.symm).elim
      rw [hb]
  have hs0_eq : (fun p : Fin 3 × Fin 2 => s₀ p.1 p.2) =
      (fun p : Fin 3 × Fin 2 => rCol G b₀ (if p.2 = 0 then u₀ else v₀) (tAt (x₀, y, z) p.1)) := by
    funext ⟨b, c⟩; fin_cases c <;> rfl
  have hs1_eq : (fun p : Fin 3 × Fin 2 => s₁ p.1 p.2) =
      (fun p : Fin 3 × Fin 2 => rCol G b₀ (if p.2 = 0 then u₁ else v₁) (tAt (x₁, y, z) p.1)) := by
    funext ⟨b, c⟩; fin_cases c <;> rfl
  refine copyJOfParts x₀ x₁ y z c₀ c₁ lam s₀ s₁ gA_inj
    (fun b c => ⟨fun h => hlam0 (h ▸ hs0_mem b c), fun h => hlam1 (h ▸ hs1_mem b c)⟩)
    (hs0_eq ▸ hrain_inj hu₀ hv₀ hd0)
    (hs1_eq ▸ hrain_inj hu₁ hv₁ hd1)
    (fun b₀' c₀' b₁' c₁' h => Finset.disjoint_left.mp hdB (hs0_mem b₀' c₀') (h ▸ hs1_mem b₁' c₁'))
    hadj0 hadj1
    (fun b c => by fin_cases c <;> fin_cases b <;>
      first | exact rCol_adj_left hu₀.1 | exact rCol_adj_left hu₀.2.1 | exact rCol_adj_left hu₀.2.2.1 |
        exact rCol_adj_left hv₀.1 | exact rCol_adj_left hv₀.2.1 | exact rCol_adj_left hv₀.2.2.1)
    (fun b c => by fin_cases c <;> fin_cases b <;>
      first | exact rCol_adj_left hu₁.1 | exact rCol_adj_left hu₁.2.1 | exact rCol_adj_left hu₁.2.2.1 |
        exact rCol_adj_left hv₁.1 | exact rCol_adj_left hv₁.2.1 | exact rCol_adj_left hv₁.2.2.1)
    (fun c => match c with
      | 0 => ⟨rCol_adj_right hu₀.1, rCol_adj_right hu₀.2.1, rCol_adj_right hu₀.2.2.1⟩
      | 1 => ⟨rCol_adj_right hv₀.1, rCol_adj_right hv₀.2.1, rCol_adj_right hv₀.2.2.1⟩)
    (fun c => match c with
      | 0 => ⟨rCol_adj_right hu₁.1, rCol_adj_right hu₁.2.1, rCol_adj_right hu₁.2.2.1⟩
      | 1 => ⟨rCol_adj_right hv₁.1, rCol_adj_right hv₁.2.1, rCol_adj_right hv₁.2.2.1⟩)

private lemma no_heavy_clique8_of_JFree {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (hJ : IsHFree graphJ G.toSimpleGraph) :
    ¬ HasClique (heavyAdj G 13) univ 8 := by
  rintro ⟨T, _, hTc, hTcl⟩
  have hfin := Finset.equivFinOfCardEq hTc
  let v : Fin 8 → A := fun i => (hfin.symm i).1
  have hv_inj : Function.Injective v := fun i j h => hfin.symm.injective (Subtype.ext h)
  let pairs : Fin 13 → Fin 8 × Fin 8 := fun
    | 0 => (0, 1)
    | 1 => (0, 4) | 2 => (2, 4) | 3 => (3, 4)
    | 4 => (0, 5) | 5 => (2, 5) | 6 => (3, 5)
    | 7 => (1, 6) | 8 => (2, 6) | 9 => (3, 6)
    | 10 => (1, 7) | 11 => (2, 7) | 12 => (3, 7)
  have hp_ne : ∀ r : Fin 13, (pairs r).1 ≠ (pairs r).2 := by intro r; fin_cases r <;> decide
  obtain ⟨pick, hp_inj, hp_mem⟩ := greedy_distinct_pick 13
    (fun r => commonNbrs G (v (pairs r).1) (v (pairs r).2))
    (fun r => hTcl _ (hfin.symm _).2 _ (hfin.symm _).2 (hv_inj.ne (hp_ne r)))
  let idx0 (b : Fin 3) (c : Fin 2) : Fin 13 :=
    ⟨1 + b.1 + 3 * c.1, by have := b.isLt; have := c.isLt; omega⟩
  let idx1 (b : Fin 3) (c : Fin 2) : Fin 13 :=
    ⟨7 + b.1 + 3 * c.1, by have := b.isLt; have := c.isLt; omega⟩
  let c₀ : Fin 2 → A := fun | 0 => v 4 | 1 => v 5
  let c₁ : Fin 2 → A := fun | 0 => v 6 | 1 => v 7
  have hgA : (fun
      | (0 : Fin 8) => v 0 | 1 => v 1 | 2 => v 2 | 3 => v 3
      | 4 => c₀ 0 | 5 => c₀ 1 | 6 => c₁ 0 | 7 => c₁ 1) = v := by
    funext i; fin_cases i <;> rfl
  refine hJ.false (copyJOfParts (v 0) (v 1) (v 2) (v 3) c₀ c₁ (pick 0)
    (fun b c => pick (idx0 b c)) (fun b c => pick (idx1 b c))
    (hgA ▸ hv_inj)
    (fun b c => ⟨hp_inj.ne (fun h => by have := congrArg Fin.val h; dsimp only [idx0] at this; omega),
      hp_inj.ne (fun h => by have := congrArg Fin.val h; dsimp only [idx1] at this; omega)⟩)
    (fun ⟨b₁, c₁'⟩ ⟨b₂, c₂'⟩ h => by
      have hv : 1 + b₁.1 + 3 * c₁'.1 = 1 + b₂.1 + 3 * c₂'.1 := congrArg Fin.val (hp_inj h)
      have hb₁ := b₁.isLt; have hb₂ := b₂.isLt; have hc₁ := c₁'.isLt; have hc₂ := c₂'.isLt
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    (fun ⟨b₁, c₁'⟩ ⟨b₂, c₂'⟩ h => by
      have hv : 7 + b₁.1 + 3 * c₁'.1 = 7 + b₂.1 + 3 * c₂'.1 := congrArg Fin.val (hp_inj h)
      have hb₁ := b₁.isLt; have hb₂ := b₂.isLt; have hc₁ := c₁'.isLt; have hc₂ := c₂'.isLt
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    (fun b₀' c₀' b₁' c₁' h => by
      have hv : 1 + b₀'.1 + 3 * c₀'.1 = 7 + b₁'.1 + 3 * c₁'.1 := congrArg Fin.val (hp_inj h)
      have hb₀ := b₀'.isLt; have hc₀ := c₀'.isLt; omega)
    (mem_commonNbrs.mp (hp_mem 0)).1
    (mem_commonNbrs.mp (hp_mem 0)).2
    (fun b c => match b, c with
      | 0, 0 => (mem_commonNbrs.mp (hp_mem 1)).2
      | 1, 0 => (mem_commonNbrs.mp (hp_mem 2)).2
      | 2, 0 => (mem_commonNbrs.mp (hp_mem 3)).2
      | 0, 1 => (mem_commonNbrs.mp (hp_mem 4)).2
      | 1, 1 => (mem_commonNbrs.mp (hp_mem 5)).2
      | 2, 1 => (mem_commonNbrs.mp (hp_mem 6)).2)
    (fun b c => match b, c with
      | 0, 0 => (mem_commonNbrs.mp (hp_mem 7)).2
      | 1, 0 => (mem_commonNbrs.mp (hp_mem 8)).2
      | 2, 0 => (mem_commonNbrs.mp (hp_mem 9)).2
      | 0, 1 => (mem_commonNbrs.mp (hp_mem 10)).2
      | 1, 1 => (mem_commonNbrs.mp (hp_mem 11)).2
      | 2, 1 => (mem_commonNbrs.mp (hp_mem 12)).2)
    (fun c => match c with
      | 0 => ⟨(mem_commonNbrs.mp (hp_mem 1)).1, (mem_commonNbrs.mp (hp_mem 2)).1, (mem_commonNbrs.mp (hp_mem 3)).1⟩
      | 1 => ⟨(mem_commonNbrs.mp (hp_mem 4)).1, (mem_commonNbrs.mp (hp_mem 5)).1, (mem_commonNbrs.mp (hp_mem 6)).1⟩)
    (fun c => match c with
      | 0 => ⟨(mem_commonNbrs.mp (hp_mem 7)).1, (mem_commonNbrs.mp (hp_mem 8)).1, (mem_commonNbrs.mp (hp_mem 9)).1⟩
      | 1 => ⟨(mem_commonNbrs.mp (hp_mem 10)).1, (mem_commonNbrs.mp (hp_mem 11)).1, (mem_commonNbrs.mp (hp_mem 12)).1⟩))

private def IsRobust {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : BipGraph A B) (b₀ : B) (T : A × A × A) : Prop :=
  isDist3 T ∧ ∃ M : Finset A, IsPacking G 13 b₀ T M ∧ 20 ≤ M.card

private lemma card_filter_hit_le {A B : Type*} [DecidableEq A] [DecidableEq B]
    (M : Finset A) (f : A → Finset B) (F : Finset B)
    (hd : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → Disjoint (f u) (f v)) :
    (M.filter (fun u => ¬ Disjoint (f u) F)).card ≤ F.card := by
  have hsub : M.filter (fun u => ¬ Disjoint (f u) F) ⊆
      F.biUnion (fun b => M.filter (fun u => b ∈ f u)) := by
    intro u hu
    obtain ⟨huM, hnd⟩ := mem_filter.mp hu
    obtain ⟨b, hbf, hbF⟩ := Finset.not_disjoint_iff.mp hnd
    exact mem_biUnion.mpr ⟨b, hbF, mem_filter.mpr ⟨huM, hbf⟩⟩
  calc _ ≤ ∑ b ∈ F, (M.filter (fun u => b ∈ f u)).card :=
        le_trans (card_le_card hsub) card_biUnion_le
    _ ≤ ∑ _b ∈ F, 1 := sum_le_sum fun b _ => Finset.card_le_one.mpr fun u hu v hv => by
        obtain ⟨huM, hbu⟩ := mem_filter.mp hu
        obtain ⟨hvM, hbv⟩ := mem_filter.mp hv
        by_contra hne
        exact Finset.disjoint_left.mp (hd u huM v hvM hne) hbu hbv
    _ = F.card := by rw [sum_const, smul_eq_mul, mul_one]

private lemma robust_unique_in_block {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (b₀ : B) (hJ : IsHFree graphJ G.toSimpleGraph)
    (y z : A) (t : B) {x₀ x₁ : A}
    (hx₀ : x₀ ∈ nbrB G t) (hx₁ : x₁ ∈ nbrB G t)
    (hr₀ : IsRobust G b₀ (x₀, y, z)) (hr₁ : IsRobust G b₀ (x₁, y, z)) :
    x₀ = x₁ := by
  by_contra hne
  obtain ⟨hd₀, M₀, hM₀p, hM₀c⟩ := hr₀
  obtain ⟨hd₁, M₁, hM₁p, hM₁c⟩ := hr₁
  let bad₀ := M₀.filter (fun u => u = x₁ ∨ ¬ Disjoint (colSet G b₀ u (x₀, y, z)) {t})
  have hbad₀ : bad₀.card ≤ 2 := by
    have hsub : bad₀ ⊆ M₀.filter (fun u => u = x₁) ∪
        M₀.filter (fun u => ¬ Disjoint (colSet G b₀ u (x₀, y, z)) {t}) := by
      intro u hu; obtain ⟨h1, h2 | h2⟩ := mem_filter.mp hu
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1, h2⟩)
    have h1 : (M₀.filter (fun u => u = x₁)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have h2 := card_filter_hit_le M₀ (fun u => colSet G b₀ u (x₀, y, z)) {t} hM₀p.2
    rw [card_singleton] at h2
    linarith [card_le_card hsub, card_union_le (M₀.filter (fun u => u = x₁))
      (M₀.filter (fun u => ¬ Disjoint (colSet G b₀ u (x₀, y, z)) {t}))]
  let ok₀ := M₀ \ bad₀
  have hok₀ : 1 < ok₀.card := by
    have h1 := card_sdiff_add_card_inter M₀ bad₀
    have h2 := card_le_card (inter_subset_right (s₁ := M₀) (s₂ := bad₀))
    dsimp only [ok₀]; omega
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp hok₀
  obtain ⟨hu₀M, hu₀b⟩ := mem_sdiff.mp hu₀
  obtain ⟨hv₀M, hv₀b⟩ := mem_sdiff.mp hv₀
  have hu₀_ok : u₀ ≠ x₁ ∧ Disjoint (colSet G b₀ u₀ (x₀, y, z)) {t} := by
    by_contra h; push Not at h; exact hu₀b (mem_filter.mpr ⟨hu₀M, or_iff_not_imp_left.mpr h⟩)
  have hv₀_ok : v₀ ≠ x₁ ∧ Disjoint (colSet G b₀ v₀ (x₀, y, z)) {t} := by
    by_contra h; push Not at h; exact hv₀b (mem_filter.mpr ⟨hv₀M, or_iff_not_imp_left.mpr h⟩)
  let F_A : Finset A := {x₀, u₀, v₀}
  let F_B : Finset B := insert t (colSet G b₀ u₀ (x₀, y, z) ∪ colSet G b₀ v₀ (x₀, y, z))
  have hFB_card : F_B.card ≤ 7 := by
    have h1 := card_insert_le t (colSet G b₀ u₀ (x₀, y, z) ∪ colSet G b₀ v₀ (x₀, y, z))
    have h2 := card_union_le (colSet G b₀ u₀ (x₀, y, z)) (colSet G b₀ v₀ (x₀, y, z))
    have h3 := card_colSet_le G b₀ u₀ (x₀, y, z)
    have h4 := card_colSet_le G b₀ v₀ (x₀, y, z)
    dsimp only [F_B]; omega
  have hFA_card : F_A.card ≤ 3 := by
    have h1 := card_insert_le x₀ {u₀, v₀}; have h2 := card_insert_le u₀ {v₀}
    simp only [F_A, card_singleton] at h1 h2 ⊢; omega
  let bad₁ := M₁.filter (fun u => u ∈ F_A ∨ ¬ Disjoint (colSet G b₀ u (x₁, y, z)) F_B)
  have hbad₁ : bad₁.card ≤ 10 := by
    have hsub : bad₁ ⊆ M₁.filter (fun u => u ∈ F_A) ∪
        M₁.filter (fun u => ¬ Disjoint (colSet G b₀ u (x₁, y, z)) F_B) := by
      intro u hu; obtain ⟨h1, h2 | h2⟩ := mem_filter.mp hu
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1, h2⟩)
    have h1 : (M₁.filter (fun u => u ∈ F_A)).card ≤ 3 :=
      le_trans (card_le_card fun u hu => (mem_filter.mp hu).2) hFA_card
    have h2 := le_trans (card_filter_hit_le M₁ (fun u => colSet G b₀ u (x₁, y, z)) F_B hM₁p.2) hFB_card
    linarith [card_le_card hsub, card_union_le (M₁.filter (fun u => u ∈ F_A))
      (M₁.filter (fun u => ¬ Disjoint (colSet G b₀ u (x₁, y, z)) F_B))]
  let ok₁ := M₁ \ bad₁
  have hok₁ : 1 < ok₁.card := by
    have h1 := card_sdiff_add_card_inter M₁ bad₁
    have h2 := card_le_card (inter_subset_right (s₁ := M₁) (s₂ := bad₁))
    dsimp only [ok₁]; omega
  obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := Finset.one_lt_card.mp hok₁
  obtain ⟨hu₁M, hu₁b⟩ := mem_sdiff.mp hu₁
  obtain ⟨hv₁M, hv₁b⟩ := mem_sdiff.mp hv₁
  have hu₁_ok : u₁ ∉ F_A ∧ Disjoint (colSet G b₀ u₁ (x₁, y, z)) F_B := by
    by_contra h; push Not at h; exact hu₁b (mem_filter.mpr ⟨hu₁M, or_iff_not_imp_left.mpr h⟩)
  have hv₁_ok : v₁ ∉ F_A ∧ Disjoint (colSet G b₀ v₁ (x₁, y, z)) F_B := by
    by_contra h; push Not at h; exact hv₁b (mem_filter.mpr ⟨hv₁M, or_iff_not_imp_left.mpr h⟩)
  refine hJ.false (copyJ_of_two_S2 hd₀.1 hd₀.2.1 hd₁.1 hd₁.2.1 hd₀.2.2
    (mem_rainbowNbrs.mp (hM₀p.1 hu₀M)) (mem_rainbowNbrs.mp (hM₀p.1 hv₀M))
    huv₀ (hM₀p.2 u₀ hu₀M v₀ hv₀M huv₀)
    (mem_rainbowNbrs.mp (hM₁p.1 hu₁M)) (mem_rainbowNbrs.mp (hM₁p.1 hv₁M))
    huv₁ (hM₁p.2 u₁ hu₁M v₁ hv₁M huv₁)
    ?_ ?_ ?_ ?_ (mem_nbrB.mp hx₀) (mem_nbrB.mp hx₁))
  · rw [Finset.disjoint_right]
    intro a ha ha0
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · simp only [mem_insert, mem_singleton] at ha0
      rcases ha0 with h | h | h
      · exact hne h.symm
      · exact hu₀_ok.1 h.symm
      · exact hv₀_ok.1 h.symm
    · exact hu₁_ok.1 ha0
    · exact hv₁_ok.1 ha0
  · exact (disjoint_union_left.mpr
      ⟨hu₁_ok.2.mono_right (subset_insert t _), hv₁_ok.2.mono_right (subset_insert t _)⟩).symm
  · intro ht
    rcases mem_union.mp ht with ht | ht
    · exact Finset.disjoint_left.mp hu₀_ok.2 ht (mem_singleton_self t)
    · exact Finset.disjoint_left.mp hv₀_ok.2 ht (mem_singleton_self t)
  · intro ht
    rcases mem_union.mp ht with ht | ht
    · exact Finset.disjoint_left.mp hu₁_ok.2 ht (mem_insert_self t _)
    · exact Finset.disjoint_left.mp hv₁_ok.2 ht (mem_insert_self t _)

/-- Individual upper bound `ex(n, J) = O(n^{4/3})` (Section 7 of `compactness.tex`). -/
theorem ex_J_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n graphJ : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  classical
  have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
  set α : ℝ := 1 / 3
  have hα : 0 < α := by norm_num [α]
  set Cr := regConst α
  have hCr1 : 1 ≤ Cr := regConst_pos α
  -- Constants for the regularized bound `d ≤ C₀ * N^{1/3}`
  let cE_den : ℕ := 3072 * (Cr + 1)
  let cW_den : ℕ := 32 * cE_den ^ 3
  let D₀ : ℕ := max 2 (max (32 * Cr * (Cr + 1)) (max (8 * Cr * cE_den) (2 * Cr ^ 5 * cW_den)))
  let R₀ : ℕ := 10 * 36 ^ 3
  let r0 : ℕ := max 1 (171 * R₀)
  let K_tm : ℝ := ((r0 ^ 2 * Cr ^ 6 + 10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2 * Cr ^ 6 : ℕ) : ℝ)
  let K_d : ℝ := ((2 * cW_den : ℕ) : ℝ) ^ 3 * K_tm
  let C₀ : ℝ := max 1 (K_d ^ ((1 : ℝ) / 12))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := max (4 * C₀ + 4) (4 * (D₀ : ℝ) + 4)
  have hc : 0 < c := by have := le_max_left (4 * C₀ + 4) (4 * (D₀ : ℝ) + 4); linarith only [hC₀, this]
  refine ⟨2 * c, by linarith only [hc], fun n => ?_⟩
  rw [← h43]
  have hB : 0 ≤ 2 * c * (n : ℝ) ^ (1 + α) :=
    mul_nonneg (by linarith only [hc]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine cast_sSup_le_of_bound hB ?_
  rintro m ⟨G₀, hJ₀, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0
    have he0 : G₀.edgeSet.ncard = 0 := by
      have : sdirE G₀ univ = 0 := by simp [sdirE]
      rw [sdirE_univ] at this; omega
    simpa [he0] using hB
  · have hVne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨H, part, hHG, hHp, hHe⟩ := bipartite_cut G₀
    have hHeR : c * (Fintype.card (Fin n) : ℝ) ^ (1 + α) ≤ (H.edgeSet.ncard : ℝ) := by
      rw [Fintype.card_fin]
      have h1 : (G₀.edgeSet.ncard : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hHe
      linarith only [hgt, h1]
    obtain ⟨A, B, _, _, _, _, G, f, d, hfinj, hfmap, _, hAne, hBne, _, hd_reg, hA, hB⟩ :=
      extract_regular_bip hα H part hHp hc hVne hHeR
    obtain ⟨b₀⟩ := hBne
    set N : ℕ := Fintype.card A + Fintype.card B
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have := Fintype.card_pos_iff.mpr hAne; exact_mod_cast show 1 ≤ N by omega
    have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1 hα.le
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hN1]
    have hdD0 : D₀ ≤ d := by
      have hc2 : 4 * (D₀ : ℝ) + 4 ≤ c := le_max_right _ _
      have : (D₀ : ℝ) ≤ (d : ℝ) := by nlinarith only [hd_reg, hc2, hNpow]
      exact_mod_cast this
    have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hdD0
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hJ : IsHFree graphJ G.toSimpleGraph :=
      ⟨fun φ => hJ₀.false ⟨⟨f ∘ φ, fun {u v} huv => hHG (hfmap _ _ (φ.toHom.map_rel huv))⟩,
        hfinj.comp φ.injective⟩⟩
    have hcl8 := no_heavy_clique8_of_JFree G hJ
    have hpartB := (reg_part_bounds G Cr d (by omega) hA hB).1
    have hAleN : Fintype.card A ≤ N := by omega
    have hBleN : Fintype.card B ≤ N := by omega
    set M := Cr * d
    set P := ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1)
    set E := ∑ u : A, (rNbr G 13 u).card
    have hp1 : P ≤ 8 * M * Fintype.card A + 768 * E := by
      have := p1_bound G 13 M 8 (by norm_num) (fun a => (hA a).2) hcl8
      simpa using this
    have hP_lo : N * d ^ 2 ≤ 2 * (Cr + 1) * P := by
      have h1 : Fintype.card B * (d * (d - 1)) ≤ P := by
        calc _ = ∑ _t : B, d * (d - 1) := by rw [sum_const, card_univ, smul_eq_mul]
          _ ≤ _ := sum_le_sum fun t _ => Nat.mul_le_mul (hB t).1 (Nat.sub_le_sub_right (hB t).1 1)
      have h2 : d ≤ 2 * (d - 1) := by omega
      calc N * d ^ 2 ≤ ((Cr + 1) * Fintype.card B) * (d * (2 * (d - 1))) :=
            Nat.mul_le_mul hpartB (by nlinarith only [h2])
        _ = 2 * (Cr + 1) * (Fintype.card B * (d * (d - 1))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hE_lo : N * d ^ 2 ≤ cE_den * E := by
      have hd_a : 32 * Cr * (Cr + 1) ≤ d :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hdD0)
      have h1 : 2 * (Cr + 1) * (8 * M * Fintype.card A) * 2 ≤ N * d ^ 2 := by
        calc _ = 32 * Cr * (Cr + 1) * d * Fintype.card A := by simp only [M]; ring
          _ ≤ d * d * N := Nat.mul_le_mul (Nat.mul_le_mul_right d hd_a) hAleN
          _ = N * d ^ 2 := by ring
      have h2 : N * d ^ 2 ≤ 2 * (Cr + 1) * (8 * M * Fintype.card A) + 1536 * (Cr + 1) * E := by
        have := Nat.mul_le_mul_left (2 * (Cr + 1)) hp1
        linarith only [hP_lo, this, show 2 * (Cr + 1) * (8 * M * Fintype.card A + 768 * E) =
          2 * (Cr + 1) * (8 * M * Fintype.card A) + 1536 * (Cr + 1) * E by ring]
      have h3 : 2 * (1536 * (Cr + 1) * E) = cE_den * E := by simp only [cE_den]; ring
      linarith only [h1, h2, h3]
    have h8M : 8 * M * Fintype.card A ≤ E := by
      have hd_b : 8 * Cr * cE_den ≤ d :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdD0))
      have h1 : cE_den * (8 * M * Fintype.card A) ≤ cE_den * E := by
        calc _ = (8 * Cr * cE_den) * d * Fintype.card A := by simp only [M]; ring
          _ ≤ d * d * N := Nat.mul_le_mul (Nat.mul_le_mul_right d hd_b) hAleN
          _ = N * d ^ 2 := by ring
          _ ≤ cE_den * E := hE_lo
      exact Nat.le_of_mul_le_mul_left h1 (by simp only [cE_den]; omega)
    have hgreedy := greedy_rainbow_lower G 13 M b₀ (fun b => (hB b).2) h8M
    set W := ∑ T ∈ distTriples A, rcount G 13 b₀ T
    have hW_lo : N * d ^ 6 ≤ cW_den * W := by
      have hNpos_nat : 0 < N := by have := Fintype.card_pos_iff.mpr hAne; omega
      have hN2pos : 0 < N ^ 2 := pow_pos hNpos_nat 2
      refine Nat.le_of_mul_le_mul_left ?_ hN2pos
      calc N ^ 2 * (N * d ^ 6) = (N * d ^ 2) ^ 3 := by ring
        _ ≤ (cE_den * E) ^ 3 := Nat.pow_le_pow_left hE_lo 3
        _ = cE_den ^ 3 * E ^ 3 := by ring
        _ ≤ cE_den ^ 3 * (32 * Fintype.card A ^ 2 * W) := Nat.mul_le_mul_left _ hgreedy
        _ ≤ cE_den ^ 3 * (32 * N ^ 2 * W) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hAleN 2)))
        _ = N ^ 2 * (cW_den * W) := by simp only [cW_den]; ring
    have hrdeg : ∀ u : A, (rNbr G 13 u).card ≤ M ^ 2 := fun u => by
      simpa only [sq] using rNbr_card_le G 13 M M (fun a => (hA a).2) (fun b => (hB b).2) u
    have hW_hi : W ≤ N * M ^ 6 := by
      have hswap : W = ∑ u : A, ((distTriples A).filter (fun T => isRainbow G 13 b₀ T u)).card := by
        simp only [W, rcount, rainbowNbrs, Finset.card_filter]; exact sum_comm
      rw [hswap]
      calc _ ≤ ∑ u : A, (rNbr G 13 u ×ˢ rNbr G 13 u ×ˢ rNbr G 13 u).card :=
            sum_le_sum fun u _ => card_le_card fun ⟨x, y, z⟩ hT => by
              have hr := (mem_filter.mp hT).2
              exact mem_product.mpr ⟨mem_rNbr.mpr hr.1, mem_product.mpr ⟨mem_rNbr.mpr hr.2.1, mem_rNbr.mpr hr.2.2.1⟩⟩
        _ ≤ ∑ _u : A, M ^ 6 := sum_le_sum fun u _ => by
            simp only [card_product]
            have h1 := hrdeg u
            calc _ ≤ M ^ 2 * (M ^ 2 * M ^ 2) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
              _ = M ^ 6 := by ring
        _ = Fintype.card A * M ^ 6 := by rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ N * M ^ 6 := Nat.mul_le_mul_right _ hAleN
    -- Bound robust contribution to W
    let Rob := (distTriples A).filter (IsRobust G b₀)
    let NRob := (distTriples A).filter (fun T => ¬ IsRobust G b₀ T)
    have hRob_hi : ∑ T ∈ Rob, rcount G 13 b₀ T ≤ N * M ^ 5 := by
      have hswap : ∑ T ∈ Rob, rcount G 13 b₀ T =
          ∑ u : A, (Rob.filter (fun T => isRainbow G 13 b₀ T u)).card := by
        simp only [rcount, rainbowNbrs, Finset.card_filter]; exact sum_comm
      rw [hswap]
      calc _ ≤ ∑ _u : A, M ^ 5 := sum_le_sum fun u _ => by
            let Nu := rNbr G 13 u
            have hsub : Rob.filter (fun T => isRainbow G 13 b₀ T u) ⊆
                ((Nu ×ˢ Nu).sigma fun p => Nu.filter (fun x => IsRobust G b₀ (x, p.1, p.2))).map
                  ⟨fun q => (q.2, q.1.1, q.1.2), fun ⟨⟨y₁, z₁⟩, x₁⟩ ⟨⟨y₂, z₂⟩, x₂⟩ h => by
                    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩ := by
              rintro ⟨x, y, z⟩ hT
              obtain ⟨hTr, hrain⟩ := mem_filter.mp hT
              exact mem_map.mpr ⟨⟨(y, z), x⟩, mem_sigma.mpr
                ⟨mem_product.mpr ⟨mem_rNbr.mpr hrain.2.1, mem_rNbr.mpr hrain.2.2.1⟩,
                  mem_filter.mpr ⟨mem_rNbr.mpr hrain.1, (mem_filter.mp hTr).2⟩⟩, rfl⟩
            calc _ ≤ ∑ p ∈ Nu ×ˢ Nu, (Nu.filter (fun x => IsRobust G b₀ (x, p.1, p.2))).card := by
                  have := card_le_card hsub; simpa using this
              _ ≤ ∑ _p ∈ Nu ×ˢ Nu, M := sum_le_sum fun ⟨y, z⟩ _ => by
                  have hcov : Nu.filter (fun x => IsRobust G b₀ (x, y, z)) ⊆
                      (nbrA G u).biUnion (fun t => (nbrB G t).filter (fun x => IsRobust G b₀ (x, y, z))) := by
                    intro x hx
                    obtain ⟨hxu, hxr⟩ := mem_filter.mp hx
                    have hadj := mem_rNbr.mp hxu
                    exact mem_biUnion.mpr ⟨rCol G b₀ u x, mem_nbrA.mpr (rCol_adj_left hadj),
                      mem_filter.mpr ⟨mem_nbrB.mpr (rCol_adj_right hadj), hxr⟩⟩
                  calc _ ≤ ∑ t ∈ nbrA G u, ((nbrB G t).filter (fun x => IsRobust G b₀ (x, y, z))).card :=
                        le_trans (card_le_card hcov) card_biUnion_le
                    _ ≤ ∑ _t ∈ nbrA G u, 1 := sum_le_sum fun t _ =>
                        Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
                          robust_unique_in_block G b₀ hJ y z t (mem_filter.mp hx₁).1 (mem_filter.mp hx₂).1
                            (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2
                    _ = (nbrA G u).card := by rw [sum_const, smul_eq_mul, mul_one]
                    _ ≤ M := (hA u).2
              _ = Nu.card * Nu.card * M := by simp [sum_const, card_product]
              _ ≤ M ^ 2 * M ^ 2 * M := Nat.mul_le_mul_right M (Nat.mul_le_mul (hrdeg u) (hrdeg u))
              _ = M ^ 5 := by ring
        _ = Fintype.card A * M ^ 5 := by rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ N * M ^ 5 := Nat.mul_le_mul_right _ hAleN
    set Wnr := ∑ T ∈ NRob, rcount G 13 b₀ T
    have hW_split : W = ∑ T ∈ Rob, rcount G 13 b₀ T + Wnr := by
      have hd : Disjoint Rob NRob := by
        rw [disjoint_left]; intro T h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : Rob ∪ NRob = distTriples A := by
        ext T; simp only [Rob, NRob, mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (em _).elim (fun r => Or.inl ⟨h, r⟩) (fun r => Or.inr ⟨h, r⟩)⟩
      rw [← sum_union hd, hu]
    have hWnr_lo : N * d ^ 6 ≤ 2 * cW_den * Wnr := by
      have hd_c : 2 * Cr ^ 5 * cW_den ≤ d :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdD0))
      have h1 : 2 * cW_den * (N * M ^ 5) ≤ N * d ^ 6 := by
        calc 2 * cW_den * (N * M ^ 5) = (2 * Cr ^ 5 * cW_den) * (N * d ^ 5) := by simp only [M]; ring
          _ ≤ d * (N * d ^ 5) := Nat.mul_le_mul_right _ hd_c
          _ = N * d ^ 6 := by ring
      have h2 := Nat.mul_le_mul_left (2 * cW_den) hRob_hi
      have h3 : 2 * cW_den * W = 2 * cW_den * ∑ T ∈ Rob, rcount G 13 b₀ T + 2 * cW_den * Wnr := by
        rw [hW_split, mul_add]
      linarith only [hW_lo, h3, h1, h2]
    -- Third moment on nonrobust triples
    have htm := third_moment_filtered G 13 M 19 (10 * 36 ^ 3) R₀ b₀ (by norm_num) (fun b => (hB b).2)
      (fun T => ¬ IsRobust G b₀ T)
      (fun T hnr M' hM'p => by
        by_contra hgt'
        by_cases hdT : isDist3 T
        · exact hnr ⟨hdT, M', hM'p, by omega⟩
        · have hne : M'.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨u, hu⟩ := hne
          have hr := mem_rainbowNbrs.mp (hM'p.1 hu)
          exact hdT ⟨fun h => hr.2.2.2.1 (h ▸ rfl), fun h => hr.2.2.2.2.1 (h ▸ rfl),
            fun h => hr.2.2.2.2.2 (h ▸ rfl)⟩)
      (fun t S hSt hSc => by
        have hram : ramseyBound 8 = 36 := by decide
        have hlt := card_light3_ge G 13 8 (by norm_num) S
          (fun ⟨C, _, hc, hcl'⟩ => hcl8 ⟨C, subset_univ _, hc, hcl'⟩) (by rw [hram]; simp only [R₀] at hSc; omega)
        rw [hram] at hlt
        have hrobS : ((light3 G 13 S).filter (IsRobust G b₀)).card ≤ S.card ^ 2 := by
          have hsub : (light3 G 13 S).filter (IsRobust G b₀) ⊆
              ((S ×ˢ S).sigma fun p => S.filter (fun x => IsRobust G b₀ (x, p.1, p.2))).map
                ⟨fun q => (q.2, q.1.1, q.1.2), fun ⟨⟨y₁, z₁⟩, x₁⟩ ⟨⟨y₂, z₂⟩, x₂⟩ h => by
                  simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩ := by
            rintro ⟨x, y, z⟩ hT
            obtain ⟨hTl, hTr⟩ := mem_filter.mp hT
            obtain ⟨hx, hy, hz, _⟩ := mem_light3.mp hTl
            exact mem_map.mpr ⟨⟨(y, z), x⟩, mem_sigma.mpr
              ⟨mem_product.mpr ⟨hy, hz⟩, mem_filter.mpr ⟨hx, hTr⟩⟩, rfl⟩
          calc _ ≤ ∑ p ∈ S ×ˢ S, (S.filter (fun x => IsRobust G b₀ (x, p.1, p.2))).card := by
                have := card_le_card hsub; simpa using this
            _ ≤ ∑ _p ∈ S ×ˢ S, 1 := sum_le_sum fun ⟨y, z⟩ _ =>
                Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
                  robust_unique_in_block G b₀ hJ y z t (hSt (mem_filter.mp hx₁).1)
                    (hSt (mem_filter.mp hx₂).1) (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2
            _ = S.card ^ 2 := by simp only [sum_const, card_product, smul_eq_mul, mul_one, sq]
        have hsplitS := Finset.card_filter_add_card_filter_not (s := light3 G 13 S) (IsRobust G b₀)
        have hS2 : 10 * 36 ^ 3 * S.card ^ 2 ≤ S.card ^ 3 := by
          calc _ ≤ S.card * S.card ^ 2 := Nat.mul_le_mul_right _ hSc
            _ = S.card ^ 3 := by ring
        omega)
    have hP_hi : P ≤ N * M ^ 2 := by
      calc P ≤ ∑ t : B, (nbrB G t).card * (nbrB G t).card :=
            sum_le_sum fun t _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ ∑ _t : B, M ^ 2 := sum_le_sum fun t _ => by
            have := (hB t).2; rw [sq]; exact Nat.mul_le_mul this this
        _ = Fintype.card B * M ^ 2 := by rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ N * M ^ 2 := Nat.mul_le_mul_right _ hBleN
    have hWnr_le_W : Wnr ≤ N * M ^ 6 := by omega
    have htm_hi : ∑ T ∈ NRob, (rcount G 13 b₀ T) ^ 3 ≤
        (r0 ^ 2 * Cr ^ 6 + 10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2 * Cr ^ 6) * (N * d ^ 6) := by
      have hM6 : N * M ^ 6 = Cr ^ 6 * (N * d ^ 6) := by simp only [M]; ring
      have hM42 : M ^ 4 * (N * M ^ 2) = Cr ^ 6 * (N * d ^ 6) := by simp only [M]; ring
      dsimp only at htm
      have h1 : 9 * 19 = 171 := by norm_num
      have h2 : 3 * 19 + 3 * (13 - 1) = 93 := by norm_num
      rw [h1, h2] at htm
      change ∑ T ∈ NRob, (rcount G 13 b₀ T) ^ 3 ≤
        r0 ^ 2 * Wnr + (10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2) * M ^ 4 * P at htm
      have ha : r0 ^ 2 * Wnr ≤ r0 ^ 2 * (Cr ^ 6 * (N * d ^ 6)) :=
        hM6 ▸ Nat.mul_le_mul_left _ hWnr_le_W
      have hb : (10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2) * M ^ 4 * P ≤
          (10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2) * (Cr ^ 6 * (N * d ^ 6)) := by
        rw [mul_assoc, ← hM42]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP_hi)
      linarith only [htm, ha, hb]
    have hholder : Wnr ^ 3 ≤ N ^ 6 * ∑ T ∈ NRob, (rcount G 13 b₀ T) ^ 3 := by
      have hcs := cube_sum_le_nat NRob (rcount G 13 b₀)
      have hc1 : NRob.card ≤ N ^ 3 := by
        calc NRob.card ≤ (distTriples A).card := card_filter_le _ _
          _ ≤ (univ : Finset (A × A × A)).card := card_filter_le _ _
          _ = Fintype.card A ^ 3 := by simp only [card_univ, Fintype.card_prod]; ring
          _ ≤ N ^ 3 := Nat.pow_le_pow_left hAleN 3
      have hc2 : NRob.card ^ 2 ≤ N ^ 6 := by
        calc _ ≤ (N ^ 3) ^ 2 := Nat.pow_le_pow_left hc1 2
          _ = N ^ 6 := by ring
      exact le_trans hcs (Nat.mul_le_mul_right _ hc2)
    have hd12 : (d : ℝ) ^ (12 : ℝ) ≤ K_d * (N : ℝ) ^ (4 : ℝ) := by
      have hnat : (N * d ^ 6) ^ 3 ≤
          (2 * cW_den) ^ 3 * (N ^ 6 *
            ((r0 ^ 2 * Cr ^ 6 + 10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2 * Cr ^ 6) * (N * d ^ 6))) := by
        calc (N * d ^ 6) ^ 3 ≤ (2 * cW_den * Wnr) ^ 3 := Nat.pow_le_pow_left hWnr_lo 3
          _ = (2 * cW_den) ^ 3 * Wnr ^ 3 := by ring
          _ ≤ (2 * cW_den) ^ 3 * (N ^ 6 * ∑ T ∈ NRob, (rcount G 13 b₀ T) ^ 3) :=
              Nat.mul_le_mul_left _ hholder
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htm_hi)
      have hR : (N : ℝ) ^ 3 * (d : ℝ) ^ 6 * (d : ℝ) ^ 12 ≤
          (N : ℝ) ^ 3 * (d : ℝ) ^ 6 * (K_d * (N : ℝ) ^ 4) := by
        have hcast : ((N : ℝ) * (d : ℝ) ^ 6) ^ 3 ≤
            K_d * ((N : ℝ) ^ 6 * ((N : ℝ) * (d : ℝ) ^ 6)) := by
          simp only [K_d, K_tm]; exact_mod_cast (by linarith only [hnat,
            show (2 * cW_den) ^ 3 * (N ^ 6 * ((r0 ^ 2 * Cr ^ 6 + 10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2 * Cr ^ 6) * (N * d ^ 6))) =
              (2 * cW_den) ^ 3 * (r0 ^ 2 * Cr ^ 6 + 10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2 * Cr ^ 6) * (N ^ 6 * (N * d ^ 6)) by ring] :
            (N * d ^ 6) ^ 3 ≤ (2 * cW_den) ^ 3 * (r0 ^ 2 * Cr ^ 6 + 10 * 36 ^ 3 * 171 ^ 3 * 3 * 93 ^ 2 * 2 * Cr ^ 6) * (N ^ 6 * (N * d ^ 6)))
        linarith only [hcast,
          show ((N : ℝ) * (d : ℝ) ^ 6) ^ 3 = (N : ℝ) ^ 3 * (d : ℝ) ^ 6 * (d : ℝ) ^ 12 by ring,
          show K_d * ((N : ℝ) ^ 6 * ((N : ℝ) * (d : ℝ) ^ 6)) = (N : ℝ) ^ 3 * (d : ℝ) ^ 6 * (K_d * (N : ℝ) ^ 4) by ring]
      have hfac := mul_pos (pow_pos hNpos 3) (pow_pos hd_pos 6)
      have h12 := le_of_mul_le_mul_left hR hfac
      simpa only [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h12
    have hroot := rpow_le_of_pow_le hd_pos.le (by norm_num) hd12
    have hKd_nn : 0 ≤ K_d := by
      simp only [K_d, K_tm]; exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Nat.cast_nonneg _)
    rw [Real.mul_rpow hKd_nn (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le] at hroot
    have h124 : (4 : ℝ) * (12 : ℝ)⁻¹ = (3 : ℝ)⁻¹ := by norm_num
    rw [h124] at hroot
    have hKC : K_d ^ ((12 : ℝ)⁻¹) ≤ C₀ := by
      rw [← one_div]; exact le_max_right 1 _
    have hc1 : 4 * C₀ + 4 ≤ c := le_max_left _ _
    have hd_hi : (d : ℝ) ≤ C₀ * (N : ℝ) ^ (3 : ℝ)⁻¹ :=
      le_trans hroot (mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg hNpos.le _))
    simp only [α, one_div] at hd_reg hNpow
    nlinarith only [hd_reg, hc1, hd_hi, hNpow]

end IndividualJ

/-! ### Sections 4–6: Block second count, many `S_2` copies, gluing, and `ex(n, {J, K})` -/

section PairUpperProof

private noncomputable def blkInter {A B : Type*} [Fintype A] [DecidableEq A]
    (G : BipGraph A B) (t s : B) : ℕ :=
  (nbrB G t ∩ nbrB G s).card

private lemma blkInter_symm {A B : Type*} [Fintype A] [DecidableEq A]
    (G : BipGraph A B) (t s : B) :
    blkInter G t s = blkInter G s t := by
  simp only [blkInter, inter_comm]

private noncomputable def pLink {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (t : B) (v : A) : ℕ :=
  (nbrB G t ∩ rNbr G 9 v).card

private noncomputable def qLink {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (t : B) (v w : A) : ℕ :=
  (nbrB G t ∩ rNbr G 9 v ∩ rNbr G 9 w).card

private lemma p6_bound {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (M : ℕ) (hS3 : OrientedS3Free G)
    (hA : ∀ a, (nbrA G a).card ≤ M) (hB : ∀ b, (nbrB G b).card ≤ M) (t : B) :
    ∑ s : B, blkInter G t s ^ 2 ≤ 295 * M ^ 2 := by
  classical
  let U := nbrB G t
  let G' : BipGraph {a : A // a ∈ U} B := ⟨fun a s => G.adj a.1 s⟩
  have hS3' : OrientedS3Free G' := by
    rintro ⟨base, centre, sub, hb, hc, hs, hbc, hab, hac⟩
    exact hS3 ⟨fun i => (base i).1, fun j => (centre j).1, sub,
      fun x y h => hb (Subtype.ext h), fun x y h => hc (Subtype.ext h), hs,
      fun x y h => hbc x y (Subtype.ext h), hab, hac⟩
  have hA' : ∀ a : {a : A // a ∈ U}, (nbrA G' a).card ≤ M := fun a => by
    have : nbrA G' a = nbrA G a.1 := by ext s; simp [G']
    rw [this]; exact hA a.1
  have hBeq : ∀ s : B, (nbrB G' s).card = blkInter G t s := fun s => by
    refine card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha; exact mem_inter.mpr ⟨a.2, (mem_nbrB (G := G)).mpr ((mem_nbrB (G := G')).mp ha)⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro a ha; obtain ⟨h1, h2⟩ := mem_inter.mp ha
      exact ⟨⟨a, h1⟩, (mem_nbrB (G := G')).mpr ((mem_nbrB (G := G)).mp h2), rfl⟩
  have hp1 := local_p1 G' M hS3' hA'
  rw [Fintype.card_coe] at hp1
  have hE' : ∑ u : {a : A // a ∈ U}, (rNbr G' 9 u).card ≤ M ^ 2 := by
    calc _ ≤ ∑ _u : {a : A // a ∈ U}, U.card := sum_le_sum fun u _ => by
          calc (rNbr G' 9 u).card ≤ (univ : Finset {a : A // a ∈ U}).card := card_le_univ _
            _ = U.card := by rw [card_univ, Fintype.card_coe]
      _ = U.card * U.card := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul (hB t) (hB t)
  have hlin : ∑ s : B, blkInter G t s ≤ M ^ 2 := by
    calc ∑ s : B, blkInter G t s = ∑ s : B, (nbrB G' s).card :=
          sum_congr rfl fun s _ => (hBeq s).symm
      _ = ∑ a : {a : A // a ∈ U}, (nbrA G' a).card := (sum_card_nbrA_eq_nbrB G').symm
      _ ≤ ∑ _a : {a : A // a ∈ U}, M := sum_le_sum fun a _ => hA' a
      _ = U.card * M := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M (hB t)
  have hsq : ∑ s : B, blkInter G t s ^ 2 =
      ∑ s : B, blkInter G t s * (blkInter G t s - 1) + ∑ s : B, blkInter G t s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    cases blkInter G t s with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hfall : ∑ s : B, blkInter G t s * (blkInter G t s - 1) ≤ 6 * M ^ 2 + 288 * M ^ 2 := by
    have heq : ∑ s : B, (nbrB G' s).card * ((nbrB G' s).card - 1) =
        ∑ s : B, blkInter G t s * (blkInter G t s - 1) :=
      sum_congr rfl fun s _ => by rw [hBeq]
    rw [heq] at hp1
    have hUM : 6 * M * U.card ≤ 6 * M ^ 2 := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_left _ (hB t)
    linarith only [hp1, hUM, hE']
  linarith only [hsq, hfall, hlin]

private lemma sum_cube_subset_block {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (hS3 : OrientedS3Free G) (t : B)
    (F : ι → Finset A) (hF : ∀ i, F i ⊆ nbrB G t) :
    ∑ i : ι, (F i).card ^ 3 ≤
      441 * ∑ i : ι, (F i).card +
      5 * 21 ^ 3 * ∑ I ∈ light3 G 9 (nbrB G t),
        (univ.filter (fun i : ι => I.1 ∈ F i ∧ I.2.1 ∈ F i ∧ I.2.2 ∈ F i)).card := by
  classical
  have hcl6 := no_heavy_clique6_of_S3Free G hS3
  have hpt : ∀ i : ι, (F i).card ^ 3 ≤
      441 * (F i).card + 5 * 21 ^ 3 * (light3 G 9 (F i)).card := by
    intro i
    by_cases h21 : 21 ≤ (F i).card
    · have hram : ramseyBound 6 = 21 := by decide
      have hlt := card_light3_ge G 9 6 (by norm_num) (F i)
        (fun ⟨C, _, hc, hcl'⟩ => hcl6 ⟨C, subset_univ _, hc, hcl'⟩) (hram ▸ h21)
      rw [hram] at hlt
      omega
    · have h1 : (F i).card ^ 2 ≤ 441 := by nlinarith only [h21]
      have h2 : (F i).card ^ 3 ≤ 441 * (F i).card := by
        calc (F i).card ^ 3 = (F i).card ^ 2 * (F i).card := by ring
          _ ≤ 441 * (F i).card := Nat.mul_le_mul_right _ h1
      omega
  have hswap : ∑ i : ι, (light3 G 9 (F i)).card =
      ∑ I ∈ light3 G 9 (nbrB G t),
        (univ.filter (fun i : ι => I.1 ∈ F i ∧ I.2.1 ∈ F i ∧ I.2.2 ∈ F i)).card := by
    have h1 : ∀ i : ι, (light3 G 9 (F i)).card =
        ((light3 G 9 (nbrB G t)).filter (fun I => I.1 ∈ F i ∧ I.2.1 ∈ F i ∧ I.2.2 ∈ F i)).card := by
      intro i; congr 1; ext I; simp only [mem_light3, mem_filter]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨hF i a, hF i b, hF i c, d⟩, a, b, c⟩,
        fun ⟨⟨_, _, _, d⟩, a, b, c⟩ => ⟨a, b, c, d⟩⟩
    simp_rw [h1, Finset.card_filter]
    exact sum_comm
  calc ∑ i : ι, (F i).card ^ 3
      ≤ ∑ i : ι, (441 * (F i).card + 5 * 21 ^ 3 * (light3 G 9 (F i)).card) :=
        sum_le_sum fun i _ => hpt i
    _ = 441 * ∑ i : ι, (F i).card + 5 * 21 ^ 3 * ∑ i : ι, (light3 G 9 (F i)).card := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = _ := by rw [hswap]

private lemma sum_pLink_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (M : ℕ)
    (hA : ∀ a, (nbrA G a).card ≤ M) (hB : ∀ b, (nbrB G b).card ≤ M) (t : B) :
    ∑ v : A, pLink G t v ≤ M ^ 3 := by
  classical
  have hswap : ∑ v : A, pLink G t v = ∑ u ∈ nbrB G t, (rNbr G 9 u).card := by
    have h1 : ∀ v : A, pLink G t v = ((nbrB G t).filter (fun u => rAdj G 9 u v)).card := fun v => by
      simp only [pLink]; congr 1; ext u; simp only [mem_inter, mem_rNbr, mem_filter]
      exact ⟨fun ⟨a, b⟩ => ⟨a, rAdj_symm b⟩, fun ⟨a, b⟩ => ⟨a, rAdj_symm b⟩⟩
    simp_rw [h1, Finset.card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => by rw [← Finset.card_filter]; rfl
  rw [hswap]
  calc _ ≤ ∑ _u ∈ nbrB G t, M * M := sum_le_sum fun u _ => rNbr_card_le G 9 M M hA hB u
    _ = (nbrB G t).card * (M * M) := by rw [sum_const, smul_eq_mul]
    _ ≤ M * (M * M) := Nat.mul_le_mul_right _ (hB t)
    _ = M ^ 3 := by ring

private lemma p7_bounds {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (M : ℕ) (b₀ : B) (hM1 : 1 ≤ M) (hS3 : OrientedS3Free G)
    (hA : ∀ a, (nbrA G a).card ≤ M) (hB : ∀ b, (nbrB G b).card ≤ M) (t : B) :
    ∑ v : A, pLink G t v ^ 3 ≤ (441 + 5 * 21 ^ 3 * 30) * M ^ 4 ∧
    ∑ p : A × A, qLink G t p.1 p.2 ^ 3 ≤ (441 + 5 * 21 ^ 3 * 900) * M ^ 5 := by
  classical
  have hIcard : (light3 G 9 (nbrB G t)).card ≤ M ^ 3 := by
    calc _ ≤ (nbrB G t ×ˢ nbrB G t ×ˢ nbrB G t).card := card_filter_le _ _
      _ = (nbrB G t).card ^ 3 := by simp only [card_product]; ring
      _ ≤ M ^ 3 := Nat.pow_le_pow_left (hB t) 3
  have hcom : ∀ I ∈ light3 G 9 (nbrB G t),
      (rNbr G 9 I.1 ∩ rNbr G 9 I.2.1 ∩ rNbr G 9 I.2.2).card ≤ 30 * M := fun I hI => by
    have hl := (mem_light3.mp hI).2.2.2
    have := fact2_common_card G 9 M b₀ I 2 hB hl (maxPack_two_of_S3Free G 9 b₀ hS3 hl.1)
    simpa using this
  constructor
  · have h1 := sum_cube_subset_block G hS3 t (fun v => nbrB G t ∩ rNbr G 9 v)
      (fun _ => inter_subset_left)
    have hlin := sum_pLink_le G M hA hB t
    have hM34 : M ^ 3 ≤ M ^ 4 := by
      calc M ^ 3 = 1 * M ^ 3 := (one_mul _).symm
        _ ≤ M * M ^ 3 := Nat.mul_le_mul_right _ hM1
        _ = M ^ 4 := by ring
    have htri : ∑ I ∈ light3 G 9 (nbrB G t),
          (univ.filter (fun v : A => I.1 ∈ nbrB G t ∩ rNbr G 9 v ∧
            I.2.1 ∈ nbrB G t ∩ rNbr G 9 v ∧ I.2.2 ∈ nbrB G t ∩ rNbr G 9 v)).card ≤ 30 * M ^ 4 := by
      calc _ ≤ ∑ I ∈ light3 G 9 (nbrB G t), (rNbr G 9 I.1 ∩ rNbr G 9 I.2.1 ∩ rNbr G 9 I.2.2).card :=
            sum_le_sum fun I _ => card_le_card fun v hv => by
              simp only [mem_filter, mem_inter, mem_rNbr] at hv ⊢
              exact ⟨⟨rAdj_symm hv.2.1.2, rAdj_symm hv.2.2.1.2⟩, rAdj_symm hv.2.2.2.2⟩
        _ ≤ ∑ _I ∈ light3 G 9 (nbrB G t), 30 * M := sum_le_sum hcom
        _ = (light3 G 9 (nbrB G t)).card * (30 * M) := by rw [sum_const, smul_eq_mul]
        _ ≤ M ^ 3 * (30 * M) := Nat.mul_le_mul_right _ hIcard
        _ = 30 * M ^ 4 := by ring
    change ∑ v : A, pLink G t v ^ 3 ≤ 441 * ∑ v : A, pLink G t v + _ at h1
    nlinarith only [h1, hlin, hM34, htri]
  · have h1 := sum_cube_subset_block G hS3 t (fun p : A × A => nbrB G t ∩ rNbr G 9 p.1 ∩ rNbr G 9 p.2)
      (fun _ => inter_subset_left.trans inter_subset_left)
    have hlin : ∑ p : A × A, qLink G t p.1 p.2 ≤ M ^ 5 := by
      have hswap : ∑ p : A × A, qLink G t p.1 p.2 = ∑ u ∈ nbrB G t, (rNbr G 9 u).card ^ 2 := by
        have hp : ∀ p : A × A, qLink G t p.1 p.2 =
            ((nbrB G t).filter (fun u => rAdj G 9 u p.1 ∧ rAdj G 9 u p.2)).card := fun p => by
          simp only [qLink]; congr 1; ext u; simp only [mem_inter, mem_rNbr, mem_filter]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, rAdj_symm b, rAdj_symm c⟩,
            fun ⟨a, b, c⟩ => ⟨⟨a, rAdj_symm b⟩, rAdj_symm c⟩⟩
        simp_rw [hp, Finset.card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [← univ_product_univ, sum_product]
        have : ∑ v : A, ∑ w : A, (if rAdj G 9 u v ∧ rAdj G 9 u w then 1 else 0) =
            (rNbr G 9 u).card * (rNbr G 9 u).card := by
          calc _ = ∑ v : A, (if rAdj G 9 u v then ∑ w : A, (if rAdj G 9 u w then 1 else 0) else 0) :=
                sum_congr rfl fun v _ => by by_cases h : rAdj G 9 u v <;> simp [h]
            _ = ∑ v : A, (if rAdj G 9 u v then (rNbr G 9 u).card else 0) :=
                sum_congr rfl fun v _ => by
                  rw [← Finset.card_filter]
                  have : univ.filter (rAdj G 9 u) = rNbr G 9 u := by ext w; simp
                  rw [this]
            _ = (rNbr G 9 u).card * (rNbr G 9 u).card := by
                rw [← sum_filter, sum_const, smul_eq_mul]
                exact congrArg (fun s : Finset A => s.card * _) (by ext v; simp)
        rw [this, sq]
      rw [hswap]
      calc _ ≤ ∑ _u ∈ nbrB G t, (M * M) ^ 2 :=
            sum_le_sum fun u _ => Nat.pow_le_pow_left (rNbr_card_le G 9 M M hA hB u) 2
        _ = (nbrB G t).card * (M * M) ^ 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ M * (M * M) ^ 2 := Nat.mul_le_mul_right _ (hB t)
        _ = M ^ 5 := by ring
    have htri : ∑ I ∈ light3 G 9 (nbrB G t),
          (univ.filter (fun p : A × A =>
            I.1 ∈ nbrB G t ∩ rNbr G 9 p.1 ∩ rNbr G 9 p.2 ∧
            I.2.1 ∈ nbrB G t ∩ rNbr G 9 p.1 ∩ rNbr G 9 p.2 ∧
            I.2.2 ∈ nbrB G t ∩ rNbr G 9 p.1 ∩ rNbr G 9 p.2)).card ≤ 900 * M ^ 5 := by
      calc _ ≤ ∑ I ∈ light3 G 9 (nbrB G t),
            ((rNbr G 9 I.1 ∩ rNbr G 9 I.2.1 ∩ rNbr G 9 I.2.2) ×ˢ
             (rNbr G 9 I.1 ∩ rNbr G 9 I.2.1 ∩ rNbr G 9 I.2.2)).card :=
            sum_le_sum fun I _ => card_le_card fun ⟨v, w⟩ hp => by
              simp only [mem_filter, mem_inter, mem_rNbr, mem_product] at hp ⊢
              exact ⟨⟨⟨rAdj_symm hp.2.1.1.2, rAdj_symm hp.2.2.1.1.2⟩, rAdj_symm hp.2.2.2.1.2⟩,
                ⟨⟨rAdj_symm hp.2.1.2, rAdj_symm hp.2.2.1.2⟩, rAdj_symm hp.2.2.2.2⟩⟩
        _ ≤ ∑ _I ∈ light3 G 9 (nbrB G t), (30 * M) * (30 * M) :=
            sum_le_sum fun I hI => by rw [card_product]; exact Nat.mul_le_mul (hcom I hI) (hcom I hI)
        _ = (light3 G 9 (nbrB G t)).card * ((30 * M) * (30 * M)) := by rw [sum_const, smul_eq_mul]
        _ ≤ M ^ 3 * ((30 * M) * (30 * M)) := Nat.mul_le_mul_right _ hIcard
        _ = 900 * M ^ 5 := by ring
    change ∑ p : A × A, qLink G t p.1 p.2 ^ 3 ≤ 441 * ∑ p : A × A, qLink G t p.1 p.2 + _ at h1
    nlinarith only [h1, hlin, htri]

open Classical in
private noncomputable def uStar {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (b₀ : B) (L : ℝ) (t : B) (v : A) : Finset A :=
  (nbrB G t ∩ rNbr G 9 v).filter (fun u => (blkInter G t (rCol G b₀ u v) : ℝ) ≤ L)

private lemma mem_uStar {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {G : BipGraph A B} {b₀ : B} {L : ℝ} {t : B} {v u : A} :
    u ∈ uStar G b₀ L t v ↔
      u ∈ nbrB G t ∧ rAdj G 9 v u ∧ (blkInter G t (rCol G b₀ u v) : ℝ) ≤ L := by
  classical simp [uStar, and_assoc]

private noncomputable def pStar {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (b₀ : B) (L : ℝ) (t : B) (v : A) : ℕ :=
  (uStar G b₀ L t v).card

open Classical in
private noncomputable def bLink {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (b₀ : B) (L : ℝ) (t : B) (I : A × A × A) : ℕ :=
  (univ.filter (fun v : A =>
    I.1 ∈ uStar G b₀ L t v ∧ I.2.1 ∈ uStar G b₀ L t v ∧ I.2.2 ∈ uStar G b₀ L t v)).card

private noncomputable def isGood {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (b₀ : B) (L : ℝ) (T : A × A × A) (u : A) : Prop :=
  isRainbow G 9 b₀ T u ∧
  (blkInter G (rCol G b₀ u T.1) (rCol G b₀ u T.2.1) : ℝ) ≤ L ∧
  (blkInter G (rCol G b₀ u T.1) (rCol G b₀ u T.2.2) : ℝ) ≤ L ∧
  (blkInter G (rCol G b₀ u T.2.1) (rCol G b₀ u T.2.2) : ℝ) ≤ L

open Classical in
private noncomputable def goodNbrs {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (b₀ : B) (L : ℝ) (T : A × A × A) : Finset A :=
  (rainbowNbrs G 9 b₀ T).filter (isGood G b₀ L T)

private lemma mem_goodNbrs {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {G : BipGraph A B} {b₀ : B} {L : ℝ} {T : A × A × A} {u : A} :
    u ∈ goodNbrs G b₀ L T ↔ isGood G b₀ L T u := by
  classical simp only [goodNbrs, mem_filter, mem_rainbowNbrs, and_iff_right_iff_imp]; exact And.left

private noncomputable def gcount {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : BipGraph A B) (b₀ : B) (L : ℝ) (T : A × A × A) : ℕ :=
  (goodNbrs G b₀ L T).card

private lemma sum_div_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp_rw [div_eq_mul_inv]; exact Finset.sum_mul s f c⁻¹

private lemma p8_bounds {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (Cr d : ℕ) (b₀ : B) (hCr : 1 ≤ Cr) (hd : 1 ≤ d)
    (hS3 : OrientedS3Free G)
    (hA : ∀ a, (nbrA G a).card ≤ Cr * d) (hB : ∀ b, (nbrB G b).card ≤ Cr * d) :
    let L : ℝ := (d : ℝ) ^ ((8 : ℝ) / 23)
    let H : ℝ := (d : ℝ) ^ ((18 : ℝ) / 23)
    let N : ℝ := ((Fintype.card A + Fintype.card B : ℕ) : ℝ)
    let Kq : ℝ := 441 + 5 * 21 ^ 3 * 900
    let Kb2 : ℝ := (Cr : ℝ) ^ 3 + 24 * 90 ^ 3 * Kq * (Cr : ℝ) ^ 5
    let Kps : ℝ := 441 * (Cr : ℝ) ^ 3 + 5 * 21 ^ 3 * Real.sqrt ((Cr : ℝ) ^ 3 * Kb2)
    (∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), (bLink G b₀ L t I : ℝ) ^ 2 ≤
      Kb2 * N * (d : ℝ) ^ 3 * H ^ 2) ∧
    (∑ t : B, ∑ v : A, (pStar G b₀ L t v : ℝ) ^ 3 ≤
      Kps * N * (d : ℝ) ^ 3 * H) := by
  classical
  intro L H N Kq Kb2 Kps
  set M := Cr * d
  have hM1 : 1 ≤ M := Nat.mul_pos hCr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hd_pos _
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hd_pos _
  have hH1 : 1 ≤ H := Real.one_le_rpow hd1 (by norm_num)
  have hH3 : H ^ 3 = L * (d : ℝ) ^ 2 := by
    simp only [H, L]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (d : ℝ) 2,
      ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos]
    norm_num
  have hBleN : (Fintype.card B : ℝ) ≤ N := by
    simp only [N]; exact_mod_cast (Nat.le_add_left (Fintype.card B) (Fintype.card A))
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hI_card : ∀ t : B, (light3 G 9 (nbrB G t)).card ≤ M ^ 3 := fun t => by
    calc _ ≤ (nbrB G t ×ˢ nbrB G t ×ˢ nbrB G t).card := card_filter_le _ _
      _ = (nbrB G t).card ^ 3 := by simp only [card_product]; ring
      _ ≤ M ^ 3 := Nat.pow_le_pow_left (hB t) 3
  -- First estimate: ∑ b_t(I)^2 ≤ Kb2 * N * d^3 * H^2
  let Idx : Finset (B × (A × A × A)) := (univ : Finset B).sigma (fun t => light3 G 9 (nbrB G t)) |>.map
    ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by cases h; rfl⟩
  have hIdx_sum : ∀ f : B × (A × A × A) → ℝ,
      ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), f (t, I) = ∑ x ∈ Idx, f x := fun f => by
    simp only [Idx, sum_map, sum_sigma]; rfl
  have hIdx_card : (Idx.card : ℝ) ≤ (Cr : ℝ) ^ 3 * N * (d : ℝ) ^ 3 := by
    have hnat : Idx.card ≤ Fintype.card B * M ^ 3 := by
      simp only [Idx, card_map, card_sigma]
      calc _ ≤ ∑ _t : B, M ^ 3 := sum_le_sum fun t _ => hI_card t
        _ = Fintype.card B * M ^ 3 := by rw [sum_const, card_univ, smul_eq_mul]
    have hR : (Idx.card : ℝ) ≤ (Fintype.card B : ℝ) * ((Cr : ℝ) * (d : ℝ)) ^ 3 := by
      exact_mod_cast hnat
    have h1 := mul_le_mul_of_nonneg_right hBleN (pow_nonneg (mul_nonneg (Nat.cast_nonneg Cr) hd_pos.le) 3)
    linarith only [hR, h1, show N * ((Cr : ℝ) * (d : ℝ)) ^ 3 = (Cr : ℝ) ^ 3 * N * (d : ℝ) ^ 3 by ring]
  let Low := Idx.filter (fun x => (bLink G b₀ L x.1 x.2 : ℝ) ≤ H)
  let High := Idx.filter (fun x => H < (bLink G b₀ L x.1 x.2 : ℝ))
  have hsplit : ∑ x ∈ Idx, (bLink G b₀ L x.1 x.2 : ℝ) ^ 2 =
      ∑ x ∈ Low, (bLink G b₀ L x.1 x.2 : ℝ) ^ 2 + ∑ x ∈ High, (bLink G b₀ L x.1 x.2 : ℝ) ^ 2 := by
    have hd' : Disjoint Low High := by
      rw [disjoint_left]; intro x h1 h2; linarith only [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
    have hu : Low ∪ High = Idx := by
      ext x; simp only [Low, High, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        (le_or_gt (bLink G b₀ L x.1 x.2 : ℝ) H).elim (fun a => Or.inl ⟨h, a⟩) (fun a => Or.inr ⟨h, a⟩)⟩
    rw [← sum_union hd', hu]
  have hLow : ∑ x ∈ Low, (bLink G b₀ L x.1 x.2 : ℝ) ^ 2 ≤ (Cr : ℝ) ^ 3 * N * (d : ℝ) ^ 3 * H ^ 2 := by
    calc _ ≤ ∑ _x ∈ Low, H ^ 2 := sum_le_sum fun x hx =>
          pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_filter.mp hx).2 2
      _ = (Low.card : ℝ) * H ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Idx.card : ℝ) * H ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg H)
      _ ≤ (Cr : ℝ) ^ 3 * N * (d : ℝ) ^ 3 * H ^ 2 := mul_le_mul_of_nonneg_right hIdx_card (sq_nonneg H)
  -- Reverse count on High
  have hIdx_mem : ∀ x ∈ Idx, x.2 ∈ light3 G 9 (nbrB G x.1) := by
    rintro ⟨t, I⟩ hx
    simp only [Idx, mem_map, mem_sigma, mem_univ, true_and] at hx
    rcases hx with ⟨⟨t', I'⟩, hI', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact hI'
  have hex_pin : ∀ x ∈ High, ∃ (j : Fin 3) (s : B),
      tAt x.2 j ∈ nbrB G s ∧ (blkInter G x.1 s : ℝ) ≤ L ∧
      bLink G b₀ L x.1 x.2 ≤ 90 * qLink G s (tOth1 x.2 j) (tOth2 x.2 j) := by
    intro ⟨t, I⟩ hx
    obtain ⟨hxI, hgt⟩ := mem_filter.mp hx
    have hI := hIdx_mem _ hxI
    have hIl := (mem_light3.mp hI).2.2.2
    let V := univ.filter (fun v : A =>
      I.1 ∈ uStar G b₀ L t v ∧ I.2.1 ∈ uStar G b₀ L t v ∧ I.2.2 ∈ uStar G b₀ L t v)
    have hVne : V.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (V.card : ℝ) := lt_trans hH_pos hgt
      exact_mod_cast this)
    obtain ⟨F, hFc, hF⟩ := fact2_hit_set G 9 b₀ I 2 hIl (maxPack_two_of_S3Free G 9 b₀ hS3 hIl.1)
    have hVhit : ∀ v ∈ V, ¬ Disjoint (colSet G b₀ v I) F := fun v hv => by
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hv).2
      exact hF v (mem_inter.mpr ⟨mem_inter.mpr ⟨mem_rNbr.mpr (rAdj_symm (mem_uStar.mp h1).2.1),
        mem_rNbr.mpr (rAdj_symm (mem_uStar.mp h2).2.1)⟩,
        mem_rNbr.mpr (rAdj_symm (mem_uStar.mp h3).2.1)⟩)
    obtain ⟨j, s, _, hpin⟩ := exists_pinned_col G b₀ I V F hVne hVhit
    have h3F : 3 * F.card ≤ 90 := by omega
    let V' := V.filter (fun v => rCol G b₀ v (tAt I j) = s)
    have hpin' : bLink G b₀ L t I ≤ 90 * V'.card :=
      le_trans hpin (Nat.mul_le_mul_right _ h3F)
    have hV'ne : V'.Nonempty := Finset.card_pos.mp (by
      have : 0 < bLink G b₀ L t I := hVne.card_pos; omega)
    obtain ⟨v₀, hv₀⟩ := hV'ne
    obtain ⟨hv₀V, hv₀s⟩ := mem_filter.mp hv₀
    have hv₀_at : tAt I j ∈ uStar G b₀ L t v₀ := by
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hv₀V).2
      fin_cases j; exact h1; exact h2; exact h3
    obtain ⟨_, hv₀a, hv₀c⟩ := mem_uStar.mp hv₀_at
    rw [rCol_symm G b₀ (tAt I j) v₀, hv₀s] at hv₀c
    have hat_s : tAt I j ∈ nbrB G s := mem_nbrB.mpr (hv₀s ▸ rCol_adj_right hv₀a)
    have hV'sub : V' ⊆ nbrB G s ∩ rNbr G 9 (tOth1 I j) ∩ rNbr G 9 (tOth2 I j) := by
      intro v hv
      obtain ⟨hvV, hvs⟩ := mem_filter.mp hv
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hvV).2
      have ha1 := (mem_uStar.mp h1).2.1
      have ha2 := (mem_uStar.mp h2).2.1
      have ha3 := (mem_uStar.mp h3).2.1
      have hat : rAdj G 9 v (tAt I j) := by fin_cases j; exact ha1; exact ha2; exact ha3
      have ho1 : rAdj G 9 (tOth1 I j) v := rAdj_symm (by fin_cases j; exact ha2; exact ha1; exact ha1)
      have ho2 : rAdj G 9 (tOth2 I j) v := rAdj_symm (by fin_cases j; exact ha3; exact ha3; exact ha2)
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_nbrB.mpr (hvs ▸ rCol_adj_left hat),
        mem_rNbr.mpr ho1⟩, mem_rNbr.mpr ho2⟩
    exact ⟨j, s, hat_s, hv₀c, le_trans hpin' (Nat.mul_le_mul_left 90 (card_le_card hV'sub))⟩
  let jOf (x : B × (A × A × A)) : Fin 3 := if h : x ∈ High then (hex_pin x h).choose else 0
  let sOf (x : B × (A × A × A)) : B := if h : x ∈ High then (hex_pin x h).choose_spec.choose else b₀
  have hjs : ∀ x ∈ High,
      tAt x.2 (jOf x) ∈ nbrB G (sOf x) ∧ (blkInter G x.1 (sOf x) : ℝ) ≤ L ∧
      bLink G b₀ L x.1 x.2 ≤ 90 * qLink G (sOf x) (tOth1 x.2 (jOf x)) (tOth2 x.2 (jOf x)) :=
    fun x hx => by simpa only [jOf, sOf, hx, ↓reduceDIte] using (hex_pin x hx).choose_spec.choose_spec
  let mapF : B × (A × A × A) → Fin 3 × B × A × A :=
    fun x => (jOf x, sOf x, tOth1 x.2 (jOf x), tOth2 x.2 (jOf x))
  let gVal : Fin 3 × B × A × A → ℝ :=
    fun y => (90 : ℝ) ^ 3 * (qLink G y.2.1 y.2.2.1 y.2.2.2 : ℝ) ^ 3 / H
  have hHigh : ∑ x ∈ High, (bLink G b₀ L x.1 x.2 : ℝ) ^ 2 ≤
      (8 * L) * ∑ y : Fin 3 × B × A × A, gVal y := by
    refine sum_le_of_fiber High univ mapF (fun x => (bLink G b₀ L x.1 x.2 : ℝ) ^ 2) gVal (8 * L)
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro x hx
      have hgt : H < (bLink G b₀ L x.1 x.2 : ℝ) := (mem_filter.mp hx).2
      have hq : (bLink G b₀ L x.1 x.2 : ℝ) ≤
          90 * (qLink G (sOf x) (tOth1 x.2 (jOf x)) (tOth2 x.2 (jOf x)) : ℝ) := by
        exact_mod_cast (hjs x hx).2.2
      have hq3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq 3
      rw [mul_pow] at hq3
      simp only [gVal, mapF]
      rw [le_div_iff₀ hH_pos]
      have hb3 : (bLink G b₀ L x.1 x.2 : ℝ) ^ 2 * H ≤ (bLink G b₀ L x.1 x.2 : ℝ) ^ 3 := by
        nlinarith only [hgt, sq_nonneg (bLink G b₀ L x.1 x.2 : ℝ)]
      linarith only [hb3, hq3]
    · intro y _; exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 3)) hH_pos.le
    · rintro ⟨j, s, w₁, w₂⟩ _
      let fib := High.filter (fun x => mapF x = (j, s, w₁, w₂))
      by_cases hfne : fib.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hfne
        obtain ⟨hx₀H, hx₀m⟩ := mem_filter.mp hx₀
        have hx₀l := (mem_light3.mp (hIdx_mem _ (mem_filter.mp hx₀H).1)).2.2.2
        simp only [mapF, Prod.mk.injEq] at hx₀m
        obtain ⟨hj₀, _, hw₁, hw₂⟩ := hx₀m
        have hnh : ¬ heavyAdj G 9 w₁ w₂ := by
          rw [← hw₁, ← hw₂]; exact (tOth_not_heavy hx₀l (jOf x₀)).2
        have hcom_card : (commonNbrs G w₁ w₂).card ≤ 8 := by simp only [heavyAdj] at hnh; omega
        let Tset := (commonNbrs G w₁ w₂).filter (fun t => (blkInter G t s : ℝ) ≤ L)
        have hsub : fib ⊆ (Tset.sigma fun t => nbrB G t ∩ nbrB G s).map
            ⟨fun q => (q.1, mkTriple j q.2 w₁ w₂), fun ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ h => by
              simp only [Prod.mk.injEq] at h
              have hu : u₁ = u₂ := by
                have := congrArg (fun T => tAt T j) h.2
                fin_cases j <;> simpa [mkTriple, tAt] using this
              rw [h.1, hu]⟩ := by
          intro ⟨t, I⟩ hx
          obtain ⟨hxH, hxm⟩ := mem_filter.mp hx
          have hIl := mem_light3.mp (hIdx_mem _ (mem_filter.mp hxH).1)
          simp only [mapF, Prod.mk.injEq] at hxm
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hxm
          have hpin := hjs (t, I) hxH
          have hmem3 : ∀ jj : Fin 3, tAt I jj ∈ nbrB G t ∧ tOth1 I jj ∈ nbrB G t ∧ tOth2 I jj ∈ nbrB G t := fun jj => by
            fin_cases jj
            · exact ⟨hIl.1, hIl.2.1, hIl.2.2.1⟩
            · exact ⟨hIl.2.1, hIl.1, hIl.2.2.1⟩
            · exact ⟨hIl.2.2.1, hIl.1, hIl.2.1⟩
          obtain ⟨hat_t, ho1_t, ho2_t⟩ := hmem3 (jOf (t, I))
          exact mem_map.mpr ⟨⟨t, tAt I (jOf (t, I))⟩, mem_sigma.mpr
            ⟨mem_filter.mpr ⟨mem_commonNbrs.mpr ⟨mem_nbrB.mp ho1_t, mem_nbrB.mp ho2_t⟩, hpin.2.1⟩,
              mem_inter.mpr ⟨hat_t, hpin.1⟩⟩, Prod.ext rfl (mkTriple_tAt _ _)⟩
        calc (fib.card : ℝ) ≤ ((∑ t ∈ Tset, blkInter G t s : ℕ) : ℝ) := by
              have := card_le_card hsub; simp only [card_map, card_sigma] at this; exact_mod_cast this
          _ = ∑ t ∈ Tset, (blkInter G t s : ℝ) := Nat.cast_sum _ _
          _ ≤ ∑ _t ∈ Tset, L := sum_le_sum fun t ht => (mem_filter.mp ht).2
          _ = (Tset.card : ℝ) * L := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 8 * L := mul_le_mul_of_nonneg_right
              (by exact_mod_cast le_trans (card_filter_le _ _) hcom_card) hL_pos.le
      · change (fib.card : ℝ) ≤ 8 * L
        rw [not_nonempty_iff_eq_empty.mp hfne, card_empty, Nat.cast_zero]
        linarith only [hL_pos]
  have hHigh_le : ∑ x ∈ High, (bLink G b₀ L x.1 x.2 : ℝ) ^ 2 ≤
      24 * 90 ^ 3 * Kq * (Cr : ℝ) ^ 5 * N * (d : ℝ) ^ 3 * H ^ 2 := by
    have hsum_q : ∑ y : Fin 3 × B × A × A, (qLink G y.2.1 y.2.2.1 y.2.2.2 : ℝ) ^ 3 ≤
        3 * Kq * N * (Cr : ℝ) ^ 5 * (d : ℝ) ^ 5 := by
      have h1 : ∑ y : Fin 3 × B × A × A, qLink G y.2.1 y.2.2.1 y.2.2.2 ^ 3 ≤
          3 * Fintype.card B * ((441 + 5 * 21 ^ 3 * 900) * M ^ 5) := by
        calc _ = ∑ _j : Fin 3, ∑ s : B, ∑ p : A × A, qLink G s p.1 p.2 ^ 3 := by
              simp only [← univ_product_univ, sum_product]
          _ ≤ ∑ _j : Fin 3, ∑ _s : B, ((441 + 5 * 21 ^ 3 * 900) * M ^ 5) :=
              sum_le_sum fun _ _ => sum_le_sum fun s _ => (p7_bounds G M b₀ hM1 hS3 hA hB s).2
          _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hR : ∑ y : Fin 3 × B × A × A, (qLink G y.2.1 y.2.2.1 y.2.2.2 : ℝ) ^ 3 ≤
          3 * (Fintype.card B : ℝ) * (Kq * ((Cr : ℝ) * (d : ℝ)) ^ 5) := by
        simp only [Kq]; exact_mod_cast h1
      have h2 := mul_le_mul_of_nonneg_right hBleN
        (mul_nonneg (by norm_num [Kq] : 0 ≤ 3 * Kq) (pow_nonneg (mul_nonneg (Nat.cast_nonneg Cr) hd_pos.le) 5))
      linarith only [hR, h2,
        show 3 * (Fintype.card B : ℝ) * (Kq * ((Cr : ℝ) * (d : ℝ)) ^ 5) =
          (Fintype.card B : ℝ) * (3 * Kq * ((Cr : ℝ) * (d : ℝ)) ^ 5) by ring,
        show N * (3 * Kq * ((Cr : ℝ) * (d : ℝ)) ^ 5) = 3 * Kq * N * (Cr : ℝ) ^ 5 * (d : ℝ) ^ 5 by ring]
    have hsum_g : ∑ y : Fin 3 × B × A × A, gVal y =
        (90 : ℝ) ^ 3 / H * ∑ y : Fin 3 × B × A × A, (qLink G y.2.1 y.2.2.1 y.2.2.2 : ℝ) ^ 3 := by
      simp only [gVal, mul_sum]; refine sum_congr rfl fun y _ => by ring
    have hstep := mul_le_mul_of_nonneg_left hsum_q (mul_nonneg (by linarith only [hL_pos])
      (div_nonneg (by norm_num : (0 : ℝ) ≤ (90 : ℝ) ^ 3) hH_pos.le))
    have halg : 8 * L * ((90 : ℝ) ^ 3 / H) * (3 * Kq * N * (Cr : ℝ) ^ 5 * (d : ℝ) ^ 5) =
        24 * 90 ^ 3 * Kq * (Cr : ℝ) ^ 5 * N * (d : ℝ) ^ 3 * H ^ 2 := by
      have hLH : L * (d : ℝ) ^ 2 / H = H ^ 2 := by
        rw [← hH3, div_eq_iff hH_pos.ne']; ring
      calc _ = 24 * 90 ^ 3 * Kq * (Cr : ℝ) ^ 5 * N * (d : ℝ) ^ 3 * (L * (d : ℝ) ^ 2 / H) := by ring
        _ = _ := by rw [hLH]
    rw [hsum_g, ← mul_assoc] at hHigh
    linarith only [hHigh, hstep, halg]
  have hb2 : ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), (bLink G b₀ L t I : ℝ) ^ 2 ≤
      Kb2 * N * (d : ℝ) ^ 3 * H ^ 2 := by
    rw [hIdx_sum (fun x => (bLink G b₀ L x.1 x.2 : ℝ) ^ 2), hsplit]
    simp only [Kb2]
    linarith only [hLow, hHigh_le]
  refine ⟨hb2, ?_⟩
  -- Second estimate via Cauchy–Schwarz on b_t(I) and sum_cube_subset_block on uStar
  have hKb2_nn : 0 ≤ Kb2 := by
    simp only [Kb2, Kq]
    exact add_nonneg (pow_nonneg (Nat.cast_nonneg Cr) 3) (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg Cr) 5))
  have hb1 : ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), (bLink G b₀ L t I : ℝ) ≤
      Real.sqrt ((Cr : ℝ) ^ 3 * Kb2) * N * (d : ℝ) ^ 3 * H := by
    rw [hIdx_sum (fun x => (bLink G b₀ L x.1 x.2 : ℝ))]
    have hcs := sq_sum_le_card_mul Idx (fun x => (bLink G b₀ L x.1 x.2 : ℝ))
    have hb2' : ∑ x ∈ Idx, (bLink G b₀ L x.1 x.2 : ℝ) ^ 2 ≤ Kb2 * N * (d : ℝ) ^ 3 * H ^ 2 := by
      rwa [← hIdx_sum (fun x => (bLink G b₀ L x.1 x.2 : ℝ) ^ 2)]
    have hsq : (∑ x ∈ Idx, (bLink G b₀ L x.1 x.2 : ℝ)) ^ 2 ≤
        (Real.sqrt ((Cr : ℝ) ^ 3 * Kb2) * N * (d : ℝ) ^ 3 * H) ^ 2 := by
      have hprod := mul_le_mul hIdx_card hb2'
        (sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg Cr) 3) hN_nn) (pow_nonneg hd_pos.le 3))
      have hsqrt : Real.sqrt ((Cr : ℝ) ^ 3 * Kb2) ^ 2 = (Cr : ℝ) ^ 3 * Kb2 :=
        Real.sq_sqrt (mul_nonneg (pow_nonneg (Nat.cast_nonneg Cr) 3) hKb2_nn)
      have heq : ((Cr : ℝ) ^ 3 * N * (d : ℝ) ^ 3) * (Kb2 * N * (d : ℝ) ^ 3 * H ^ 2) =
          (Real.sqrt ((Cr : ℝ) ^ 3 * Kb2) * N * (d : ℝ) ^ 3 * H) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hsqrt]; ring
      linarith only [hcs, hprod, heq]
    have hrhs_nn : 0 ≤ Real.sqrt ((Cr : ℝ) ^ 3 * Kb2) * N * (d : ℝ) ^ 3 * H :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN_nn) (pow_nonneg hd_pos.le 3)) hH_pos.le
    exact le_of_sq_le_sq hsq hrhs_nn
  have hps_nat : ∀ t : B, ∑ v : A, pStar G b₀ L t v ^ 3 ≤
      441 * M ^ 3 + 5 * 21 ^ 3 * ∑ I ∈ light3 G 9 (nbrB G t), bLink G b₀ L t I := fun t => by
    have h1 := sum_cube_subset_block G hS3 t (uStar G b₀ L t)
      (fun v => (filter_subset _ _).trans inter_subset_left)
    have h2 : ∑ v : A, pStar G b₀ L t v ≤ M ^ 3 :=
      le_trans (sum_le_sum fun v _ => card_filter_le _ _) (sum_pLink_le G M hA hB t)
    change ∑ v : A, pStar G b₀ L t v ^ 3 ≤
      441 * ∑ v : A, pStar G b₀ L t v + 5 * 21 ^ 3 * ∑ I ∈ light3 G 9 (nbrB G t), bLink G b₀ L t I at h1
    omega
  have hps_R : ∑ t : B, ∑ v : A, (pStar G b₀ L t v : ℝ) ^ 3 ≤
      441 * (Cr : ℝ) ^ 3 * (Fintype.card B : ℝ) * (d : ℝ) ^ 3 +
      5 * 21 ^ 3 * ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), (bLink G b₀ L t I : ℝ) := by
    have hsum := sum_le_sum fun t (_ : t ∈ univ) => hps_nat t
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hsum
    have hcast : ∑ t : B, ∑ v : A, (pStar G b₀ L t v : ℝ) ^ 3 ≤
        (Fintype.card B : ℝ) * (441 * ((Cr : ℝ) * (d : ℝ)) ^ 3) +
        5 * 21 ^ 3 * ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), (bLink G b₀ L t I : ℝ) := by
      exact_mod_cast hsum
    linarith only [hcast, show (Fintype.card B : ℝ) * (441 * ((Cr : ℝ) * (d : ℝ)) ^ 3) =
      441 * (Cr : ℝ) ^ 3 * (Fintype.card B : ℝ) * (d : ℝ) ^ 3 by ring]
  have hlin1 : 441 * (Cr : ℝ) ^ 3 * (Fintype.card B : ℝ) * (d : ℝ) ^ 3 ≤
      441 * (Cr : ℝ) ^ 3 * N * (d : ℝ) ^ 3 * H := by
    have h1 := mul_le_mul_of_nonneg_left hBleN (mul_nonneg (by norm_num : (0 : ℝ) ≤ 441) (pow_nonneg (Nat.cast_nonneg Cr) 3))
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hd_pos.le 3)
    have h3 := mul_le_mul_of_nonneg_left hH1
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 441) (pow_nonneg (Nat.cast_nonneg Cr) 3)) hN_nn)
        (pow_nonneg hd_pos.le 3))
    linarith only [h2, h3]
  simp only [Kps]
  linarith only [hps_R, hlin1, hb1]

private lemma p9_bounds {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (Cr d : ℕ) (b₀ : B) (hCr : 1 ≤ Cr) (hd : 1 ≤ d)
    (hS3 : OrientedS3Free G)
    (hA : ∀ a, (nbrA G a).card ≤ Cr * d) (hB : ∀ b, (nbrB G b).card ≤ Cr * d) :
    let L : ℝ := (d : ℝ) ^ ((8 : ℝ) / 23)
    let H : ℝ := (d : ℝ) ^ ((18 : ℝ) / 23)
    let N : ℝ := ((Fintype.card A + Fintype.card B : ℕ) : ℝ)
    let Kq : ℝ := 441 + 5 * 21 ^ 3 * 900
    let Kb2 : ℝ := (Cr : ℝ) ^ 3 + 24 * 90 ^ 3 * Kq * (Cr : ℝ) ^ 5
    (∑ T ∈ distTriples A, ((rcount G 9 b₀ T - gcount G b₀ L T : ℕ) : ℝ) ≤
      885 * (Cr : ℝ) ^ 6 * N * (d : ℝ) ^ 6 / L) ∧
    (∑ T ∈ (distTriples A).filter (fun T => 378 < gcount G b₀ L T), (gcount G b₀ L T : ℝ) ^ 3 ≤
      (5 * 21 ^ 3 * 18 ^ 3 * 3) * (Cr : ℝ) * Kb2 * N * (d : ℝ) ^ 4 * H ^ 2) := by
  classical
  intro L H N Kq Kb2
  set M := Cr * d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hd_pos _
  have hBleN : (Fintype.card B : ℝ) ≤ N := by
    simp only [N]; exact_mod_cast (Nat.le_add_left (Fintype.card B) (Fintype.card A))
  have hrdeg : ∀ u : A, (rNbr G 9 u).card ≤ M ^ 2 := fun u => by
    simpa only [sq] using rNbr_card_le G 9 M M hA hB u
  -- First bound: sum (r - g)
  let badPairs : Finset (B × B) := univ.filter (fun p => L < (blkInter G p.1 p.2 : ℝ))
  have hbad_sum : ((∑ p ∈ badPairs, blkInter G p.1 p.2 : ℕ) : ℝ) ≤
      295 * (Cr : ℝ) ^ 2 * N * (d : ℝ) ^ 2 / L := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ badPairs, (blkInter G p.1 p.2 : ℝ)
        ≤ ∑ p ∈ badPairs, (blkInter G p.1 p.2 : ℝ) ^ 2 / L := sum_le_sum fun p hp => by
          rw [le_div_iff₀ hL_pos]
          have hgt := (mem_filter.mp hp).2
          nlinarith only [hgt, Nat.cast_nonneg (α := ℝ) (blkInter G p.1 p.2)]
      _ ≤ ∑ p : B × B, (blkInter G p.1 p.2 : ℝ) ^ 2 / L :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => div_nonneg (sq_nonneg _) hL_pos.le)
      _ = (∑ t : B, ∑ s : B, (blkInter G t s : ℝ) ^ 2) / L := by
          rw [← sum_div_real, ← univ_product_univ, sum_product]
      _ ≤ 295 * (Cr : ℝ) ^ 2 * N * (d : ℝ) ^ 2 / L := by
          refine div_le_div_of_nonneg_right ?_ hL_pos.le
          have hnat : ∑ t : B, ∑ s : B, blkInter G t s ^ 2 ≤ Fintype.card B * (295 * M ^ 2) := by
            calc _ ≤ ∑ _t : B, 295 * M ^ 2 := sum_le_sum fun t _ => p6_bound G M hS3 hA hB t
              _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
          have hR : ∑ t : B, ∑ s : B, (blkInter G t s : ℝ) ^ 2 ≤
              (Fintype.card B : ℝ) * (295 * ((Cr : ℝ) * (d : ℝ)) ^ 2) := by exact_mod_cast hnat
          have h1 := mul_le_mul_of_nonneg_right hBleN
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 295) (sq_nonneg ((Cr : ℝ) * (d : ℝ))))
          linarith only [hR, h1,
            show N * (295 * ((Cr : ℝ) * (d : ℝ)) ^ 2) = 295 * (Cr : ℝ) ^ 2 * N * (d : ℝ) ^ 2 by ring]
  have hbad_quad : ∀ (f : A × A × A → A × A × A), Function.Bijective f →
      (univ.filter (fun q : A × A × A × A =>
        rAdj G 9 q.1 (f q.2).1 ∧ rAdj G 9 q.1 (f q.2).2.1 ∧ rAdj G 9 q.1 (f q.2).2.2 ∧
        L < (blkInter G (rCol G b₀ q.1 (f q.2).1) (rCol G b₀ q.1 (f q.2).2.1) : ℝ))).card ≤
      M ^ 4 * ∑ p ∈ badPairs, blkInter G p.1 p.2 := by
    intro f hf
    let S := univ.filter (fun q : A × A × A × A =>
      rAdj G 9 q.1 (f q.2).1 ∧ rAdj G 9 q.1 (f q.2).2.1 ∧ rAdj G 9 q.1 (f q.2).2.2 ∧
      L < (blkInter G (rCol G b₀ q.1 (f q.2).1) (rCol G b₀ q.1 (f q.2).2.1) : ℝ))
    let g := Function.surjInv hf.2
    have hgf : ∀ x, g (f x) = x := fun x => hf.1 (Function.surjInv_eq hf.2 (f x))
    let Tset := badPairs.sigma fun p =>
      (nbrB G p.1 ∩ nbrB G p.2) ×ˢ nbrB G p.1 ×ˢ nbrB G p.2 ×ˢ (univ : Finset A)
    refine card_le_of_fiber_nat S
      (badPairs.sigma fun p => nbrB G p.1 ∩ nbrB G p.2)
      (fun q => ⟨(rCol G b₀ q.1 (f q.2).1, rCol G b₀ q.1 (f q.2).2.1), q.1⟩)
      (fun _ => M ^ 4)
      (fun ⟨u, T⟩ hq => by
        obtain ⟨h1, h2, _, hgt⟩ := (mem_filter.mp hq).2
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgt⟩,
          mem_inter.mpr ⟨mem_nbrB.mpr (rCol_adj_left h1), mem_nbrB.mpr (rCol_adj_left h2)⟩⟩)
      (fun ⟨⟨t, s⟩, u⟩ _ => by
        refine le_trans (card_le_card_of_injOn (fun q => (f q.2)) (t := nbrB G t ×ˢ nbrB G s ×ˢ rNbr G 9 u)
          (fun ⟨u', T⟩ hq => by
            obtain ⟨hqS, hfeq⟩ := mem_filter.mp hq
            have hu : u' = u := by
              have := congrArg Sigma.snd hfeq; simpa using this
            subst hu
            have hts : (rCol G b₀ u' (f T).1, rCol G b₀ u' (f T).2.1) = (t, s) := by
              exact congrArg Sigma.fst hfeq
            rcases Prod.mk.inj hts with ⟨ht, hs⟩
            obtain ⟨h1, h2, h3, _⟩ := (mem_filter.mp hqS).2
            exact mem_product.mpr ⟨mem_nbrB.mpr (ht ▸ rCol_adj_right h1),
              mem_product.mpr ⟨mem_nbrB.mpr (hs ▸ rCol_adj_right h2), mem_rNbr.mpr h3⟩⟩)
          (fun ⟨u₁, T₁⟩ h₁ ⟨u₂, T₂⟩ h₂ heq => by
            have hu₁ : u₁ = u := by have := congrArg Sigma.snd (mem_filter.mp h₁).2; simpa using this
            have hu₂ : u₂ = u := by have := congrArg Sigma.snd (mem_filter.mp h₂).2; simpa using this
            exact Prod.ext (hu₁.trans hu₂.symm) (hf.1 heq))) ?_
        simp only [card_product]
        have := hrdeg u
        calc _ ≤ M * (M * M ^ 2) := Nat.mul_le_mul (hB t) (Nat.mul_le_mul (hB s) this)
          _ = M ^ 4 := by ring)
      |>.trans (by simp [sum_const, smul_eq_mul, mul_comm, blkInter])
  have hbad_nat : ∑ T ∈ distTriples A, (rcount G 9 b₀ T - gcount G b₀ L T) ≤
      3 * (M ^ 4 * ∑ p ∈ badPairs, blkInter G p.1 p.2) := by
    have hdiff : ∀ T, rcount G 9 b₀ T - gcount G b₀ L T =
        ((rainbowNbrs G 9 b₀ T).filter (fun u => ¬ isGood G b₀ L T u)).card := fun T => by
      have := Finset.card_filter_add_card_filter_not (s := rainbowNbrs G 9 b₀ T) (isGood G b₀ L T)
      simp only [rcount, gcount, goodNbrs]; omega
    simp_rw [hdiff]
    let Q := univ.filter (fun q : A × A × A × A =>
      q.2 ∈ distTriples A ∧ isRainbow G 9 b₀ q.2 q.1 ∧ ¬ isGood G b₀ L q.2 q.1)
    have hQ : ∑ T ∈ distTriples A,
        ((rainbowNbrs G 9 b₀ T).filter (fun u => ¬ isGood G b₀ L T u)).card = Q.card := by
      rw [← card_sigma]
      refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨T, u⟩ hp
        obtain ⟨hT, hu⟩ := mem_sigma.mp hp
        obtain ⟨hr, hng⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_univ _, hT, mem_rainbowNbrs.mp hr, hng⟩
      · rintro ⟨T₁, u₁⟩ _ ⟨T₂, u₂⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · rintro ⟨u, T⟩ hq
        obtain ⟨hT, hr, hng⟩ := (mem_filter.mp hq).2
        exact ⟨⟨T, u⟩, mem_sigma.mpr ⟨hT, mem_filter.mpr ⟨mem_rainbowNbrs.mpr hr, hng⟩⟩, rfl⟩
    rw [hQ]
    let f1 : A × A × A → A × A × A := id
    let f2 : A × A × A → A × A × A := fun (x, y, z) => (x, z, y)
    let f3 : A × A × A → A × A × A := fun (x, y, z) => (y, z, x)
    let Qof (f : A × A × A → A × A × A) := univ.filter (fun q : A × A × A × A =>
      rAdj G 9 q.1 (f q.2).1 ∧ rAdj G 9 q.1 (f q.2).2.1 ∧ rAdj G 9 q.1 (f q.2).2.2 ∧
      L < (blkInter G (rCol G b₀ q.1 (f q.2).1) (rCol G b₀ q.1 (f q.2).2.1) : ℝ))
    have hcov : Q ⊆ Qof f1 ∪ Qof f2 ∪ Qof f3 := by
      rintro ⟨u, x, y, z⟩ hq
      obtain ⟨_, hr, hng⟩ := (mem_filter.mp hq).2
      simp only [isGood, hr, true_and] at hng
      by_cases c1 : (blkInter G (rCol G b₀ u x) (rCol G b₀ u y) : ℝ) ≤ L
      · by_cases c2 : (blkInter G (rCol G b₀ u x) (rCol G b₀ u z) : ℝ) ≤ L
        · have c3 : L < (blkInter G (rCol G b₀ u y) (rCol G b₀ u z) : ℝ) :=
            lt_of_not_ge fun h => hng ⟨c1, c2, h⟩
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hr.2.1, hr.2.2.1, hr.1, c3⟩)
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨mem_univ _, hr.1, hr.2.2.1, hr.2.1, lt_of_not_ge c2⟩))
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_univ _, hr.1, hr.2.1, hr.2.2.1, lt_of_not_ge c1⟩))
    have h1 := hbad_quad f1 Function.bijective_id
    have h2 := hbad_quad f2 ⟨fun ⟨a, b, c⟩ ⟨a', b', c'⟩ h => by simp [f2] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl,
      fun ⟨a, b, c⟩ => ⟨(a, c, b), rfl⟩⟩
    have h3 := hbad_quad f3 ⟨fun ⟨a, b, c⟩ ⟨a', b', c'⟩ h => by simp [f3] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl,
      fun ⟨a, b, c⟩ => ⟨(c, a, b), rfl⟩⟩
    have hu1 := card_union_le (Qof f1 ∪ Qof f2) (Qof f3)
    have hu2 := card_union_le (Qof f1) (Qof f2)
    have hqc := card_le_card hcov
    dsimp only [Qof] at hu1 hu2 hqc
    omega
  constructor
  · rw [← Nat.cast_sum]
    have hbad_nat' : ∑ T ∈ distTriples A, (rcount G 9 b₀ T - gcount G b₀ L T) ≤
        3 * (Cr * d) ^ 4 * ∑ p ∈ badPairs, blkInter G p.1 p.2 := by
      rw [Nat.mul_assoc]; exact hbad_nat
    have hR : ((∑ T ∈ distTriples A, (rcount G 9 b₀ T - gcount G b₀ L T) : ℕ) : ℝ) ≤
        3 * ((Cr : ℝ) * (d : ℝ)) ^ 4 * ((∑ p ∈ badPairs, blkInter G p.1 p.2 : ℕ) : ℝ) := by
      exact_mod_cast hbad_nat'
    have hmul := mul_le_mul_of_nonneg_left hbad_sum
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg (mul_nonneg (Nat.cast_nonneg Cr) hd_pos.le) 4))
    linarith only [hR, hmul,
      show 3 * ((Cr : ℝ) * (d : ℝ)) ^ 4 * (295 * (Cr : ℝ) ^ 2 * N * (d : ℝ) ^ 2 / L) =
        885 * (Cr : ℝ) ^ 6 * N * (d : ℝ) ^ 6 / L by ring]
  -- Second bound: ∑_{g(T) > 378} g(T)^3
  · let Big := (distTriples A).filter (fun T => 378 < gcount G b₀ L T)
    have hcl6 := no_heavy_clique6_of_S3Free G hS3
    have hex_pin : ∀ T ∈ Big, ∃ (j : Fin 3) (t : B),
        gcount G b₀ L T ≤
          18 * ((goodNbrs G b₀ L T).filter (fun u => rCol G b₀ u (tAt T j) = t)).card := by
      intro T hT
      obtain ⟨hTd, hgt⟩ := mem_filter.mp hT
      obtain ⟨F, hFc, hF⟩ := fact1_hit_set G 9 b₀ T 2
        (maxPack_two_of_S3Free G 9 b₀ hS3 (mem_distTriples.mp hTd))
      have hne : (goodNbrs G b₀ L T).Nonempty := Finset.card_pos.mp (by simp only [gcount] at hgt; omega)
      obtain ⟨j, t, _, hpin⟩ := exists_pinned_col G b₀ T (goodNbrs G b₀ L T) F hne
        (fun u hu => hF u (filter_subset _ _ hu))
      exact ⟨j, t, le_trans hpin (Nat.mul_le_mul_right _ (by omega))⟩
    let jOf (T : A × A × A) : Fin 3 := if h : T ∈ Big then (hex_pin T h).choose else 0
    let tOf (T : A × A × A) : B := if h : T ∈ Big then (hex_pin T h).choose_spec.choose else b₀
    let sOf (T : A × A × A) : Finset A :=
      (goodNbrs G b₀ L T).filter (fun u => rCol G b₀ u (tAt T (jOf T)) = tOf T)
    have hpin : ∀ T ∈ Big, gcount G b₀ L T ≤ 18 * (sOf T).card := fun T hT => by
      simpa only [sOf, jOf, tOf, hT, ↓reduceDIte] using (hex_pin T hT).choose_spec.choose_spec
    let lOf (T : A × A × A) := light3 G 9 (sOf T)
    have hnat1 : ∑ T ∈ Big, gcount G b₀ L T ^ 3 ≤
        5 * 21 ^ 3 * 18 ^ 3 * ∑ T ∈ Big, (lOf T).card := by
      rw [mul_sum]
      refine sum_le_sum fun T hT => ?_
      have hp := hpin T hT
      have h21 : 21 ≤ (sOf T).card := by have := (mem_filter.mp hT).2; omega
      have hram : ramseyBound 6 = 21 := by decide
      have hlt := card_light3_ge G 9 6 (by norm_num) (sOf T)
        (fun ⟨C, _, hc, hcl'⟩ => hcl6 ⟨C, subset_univ _, hc, hcl'⟩) (hram ▸ h21)
      rw [hram] at hlt
      calc gcount G b₀ L T ^ 3 ≤ (18 * (sOf T).card) ^ 3 := Nat.pow_le_pow_left hp 3
        _ = 18 ^ 3 * (sOf T).card ^ 3 := by ring
        _ ≤ 18 ^ 3 * (5 * 21 ^ 3 * (lOf T).card) := Nat.mul_le_mul_left _ hlt
        _ = _ := by ring
    let LHS := Big.sigma lOf
    let bSet (t : B) (I : A × A × A) := univ.filter (fun v : A =>
      I.1 ∈ uStar G b₀ L t v ∧ I.2.1 ∈ uStar G b₀ L t v ∧ I.2.2 ∈ uStar G b₀ L t v)
    let RHS := ((univ : Finset (Fin 3)) ×ˢ univ).sigma fun p : Fin 3 × B =>
      (light3 G 9 (nbrB G p.2)).sigma fun I =>
        nbrB G p.2 ×ˢ bSet p.2 I ×ˢ bSet p.2 I
    have hinj : LHS.card ≤ RHS.card := by
      refine card_le_card_of_injOn
        (fun q => ⟨(jOf q.1, tOf q.1), ⟨q.2, (tAt q.1 (jOf q.1),
          tOth1 q.1 (jOf q.1), tOth2 q.1 (jOf q.1))⟩⟩) ?_ ?_
      · rintro ⟨T, I⟩ hq
        obtain ⟨hT, hI⟩ := mem_sigma.mp hq
        have hSsub : sOf T ⊆ nbrB G (tOf T) := fun u hu => by
          obtain ⟨hug, hcol⟩ := mem_filter.mp hu
          exact mem_nbrB.mpr (hcol ▸ rCol_adj_left (isRainbow_tAt (mem_goodNbrs.mp hug).1 (jOf T)))
        obtain ⟨hI1, hI2, hI3, hIl⟩ := mem_light3.mp hI
        have hat_t : tAt T (jOf T) ∈ nbrB G (tOf T) := by
          obtain ⟨hug, hcol⟩ := mem_filter.mp hI1
          exact mem_nbrB.mpr (hcol ▸ rCol_adj_right (isRainbow_tAt (mem_goodNbrs.mp hug).1 (jOf T)))
        have hmem_u : ∀ u ∈ sOf T,
            u ∈ uStar G b₀ L (tOf T) (tOth1 T (jOf T)) ∧
            u ∈ uStar G b₀ L (tOf T) (tOth2 T (jOf T)) := fun u hu => by
          obtain ⟨hug, hcol⟩ := mem_filter.mp hu
          obtain ⟨hr, c12, c13, c23⟩ := mem_goodNbrs.mp hug
          simp only [mem_uStar]
          have haux : ∀ jj : Fin 3, rCol G b₀ u (tAt T jj) = tOf T →
              (u ∈ nbrB G (tOf T) ∧ rAdj G 9 (tOth1 T jj) u ∧
                (blkInter G (tOf T) (rCol G b₀ u (tOth1 T jj)) : ℝ) ≤ L) ∧
              (u ∈ nbrB G (tOf T) ∧ rAdj G 9 (tOth2 T jj) u ∧
                (blkInter G (tOf T) (rCol G b₀ u (tOth2 T jj)) : ℝ) ≤ L) := fun jj hc => by
            fin_cases jj <;> simp only [tAt, tOth1, tOth2] at hc ⊢
            · exact ⟨⟨hSsub hu, rAdj_symm hr.2.1, hc ▸ c12⟩,
                ⟨hSsub hu, rAdj_symm hr.2.2.1, hc ▸ c13⟩⟩
            · exact ⟨⟨hSsub hu, rAdj_symm hr.1, by rw [← hc, blkInter_symm]; exact c12⟩,
                ⟨hSsub hu, rAdj_symm hr.2.2.1, hc ▸ c23⟩⟩
            · exact ⟨⟨hSsub hu, rAdj_symm hr.1, by rw [← hc, blkInter_symm]; exact c13⟩,
                ⟨hSsub hu, rAdj_symm hr.2.1, by rw [← hc, blkInter_symm]; exact c23⟩⟩
          exact haux (jOf T) hcol
        exact mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _, mem_sigma.mpr
          ⟨mem_light3.mpr ⟨hSsub hI1, hSsub hI2, hSsub hI3, hIl⟩,
            mem_product.mpr ⟨hat_t, mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_univ _, (hmem_u _ hI1).1, (hmem_u _ hI2).1, (hmem_u _ hI3).1⟩,
               mem_filter.mpr ⟨mem_univ _, (hmem_u _ hI1).2, (hmem_u _ hI2).2, (hmem_u _ hI3).2⟩⟩⟩⟩⟩)
      · rintro ⟨T₁, I₁⟩ _ ⟨T₂, I₂⟩ _ heq
        have hval := congrArg (fun x : Σ _ : Fin 3 × B, Σ _ : A × A × A, A × A × A =>
          (x.1.1, x.2.2.1, x.2.1, x.2.2.2.1, x.2.2.2.2)) heq
        dsimp only at hval
        rcases Prod.mk.inj hval with ⟨hj, hrest⟩
        rcases Prod.mk.inj hrest with ⟨ha, hrest⟩
        rcases Prod.mk.inj hrest with ⟨hI, hrest⟩
        rcases Prod.mk.inj hrest with ⟨hb₁, hb₂⟩
        refine Sigma.ext ?_ (heq_of_eq hI)
        rw [← mkTriple_tAt (jOf T₁) T₁, ← mkTriple_tAt (jOf T₂) T₂, ha, hb₁, hb₂, hj]
    have hRHS : RHS.card ≤ 3 * M * ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), bLink G b₀ L t I ^ 2 := by
      simp only [RHS, card_sigma, card_product]
      rw [sum_product]
      calc ∑ _j : Fin 3, ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t),
            (nbrB G t).card * ((bSet t I).card * (bSet t I).card)
          ≤ ∑ _j : Fin 3, ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), M * bLink G b₀ L t I ^ 2 :=
            sum_le_sum fun _ _ => sum_le_sum fun t _ => sum_le_sum fun I _ => by
              rw [sq]; exact Nat.mul_le_mul_right _ (hB t)
        _ = _ := by simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hnat_tot : ∑ T ∈ Big, gcount G b₀ L T ^ 3 ≤
        5 * 21 ^ 3 * 18 ^ 3 * 3 * M *
          ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), bLink G b₀ L t I ^ 2 := by
      have hL : LHS.card = ∑ T ∈ Big, (lOf T).card := card_sigma _ _
      rw [← hL] at hnat1
      calc _ ≤ 5 * 21 ^ 3 * 18 ^ 3 * RHS.card := le_trans hnat1 (Nat.mul_le_mul_left _ hinj)
        _ ≤ 5 * 21 ^ 3 * 18 ^ 3 * (3 * M * ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), bLink G b₀ L t I ^ 2) :=
            Nat.mul_le_mul_left _ hRHS
        _ = _ := by ring
    have hR : ∑ T ∈ Big, (gcount G b₀ L T : ℝ) ^ 3 ≤
        (5 * 21 ^ 3 * 18 ^ 3 * 3) * ((Cr : ℝ) * (d : ℝ)) *
          ∑ t : B, ∑ I ∈ light3 G 9 (nbrB G t), (bLink G b₀ L t I : ℝ) ^ 2 := by
      exact_mod_cast hnat_tot
    have hb2 := (p8_bounds G Cr d b₀ hCr hd hS3 hA hB).1
    have hmul := mul_le_mul_of_nonneg_left hb2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 * 21 ^ 3 * 18 ^ 3 * 3) (mul_nonneg (Nat.cast_nonneg Cr) hd_pos.le))
    linarith only [hR, hmul,
      show (5 * 21 ^ 3 * 18 ^ 3 * 3) * ((Cr : ℝ) * (d : ℝ)) * (Kb2 * N * (d : ℝ) ^ 3 * H ^ 2) =
        (5 * 21 ^ 3 * 18 ^ 3 * 3) * (Cr : ℝ) * Kb2 * N * (d : ℝ) ^ 4 * H ^ 2 by ring]

private noncomputable def SurvTriple {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (b₀ : B) (L P₀ : ℝ) (T : A × A × A) : Prop :=
  isDist3 T ∧
  (∃ u v : A, u ≠ v ∧ isGood G b₀ L T u ∧ isGood G b₀ L T v ∧
    Disjoint (colSet G b₀ u T) (colSet G b₀ v T)) ∧
  (∀ u ∈ goodNbrs G b₀ L T,
    (pStar G b₀ L (rCol G b₀ u T.2.1) T.2.2 : ℝ) ≤ P₀ ∧
    (pStar G b₀ L (rCol G b₀ u T.2.2) T.2.1 : ℝ) ≤ P₀)

open Classical in
private noncomputable def sec5Copies {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : BipGraph A B) (b₀ : B) : Finset ((A × A × A) × A × A) :=
  (univ : Finset ((A × A × A) × A × A)).filter (fun q =>
    isDist3 q.1 ∧ q.2.1 ≠ q.2.2 ∧ isRainbow G 9 b₀ q.1 q.2.1 ∧ isRainbow G 9 b₀ q.1 q.2.2 ∧
    Disjoint (colSet G b₀ q.2.1 q.1) (colSet G b₀ q.2.2 q.1))

open Classical in
private lemma sec5_copies_lower (Cr : ℕ) (hCr : 1 ≤ Cr) :
    ∃ (c_cp : ℝ) (D₀ : ℕ), 0 < c_cp ∧ 2 ≤ D₀ ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (G : BipGraph A B) (d : ℕ) (b₀ : B),
        Nonempty A → D₀ ≤ d → OrientedS3Free G →
        (∀ a, d ≤ (nbrA G a).card ∧ (nbrA G a).card ≤ Cr * d) →
        (∀ b, d ≤ (nbrB G b).card ∧ (nbrB G b).card ≤ Cr * d) →
        ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ ((23 : ℝ) / 71) ≤ (d : ℝ) →
        c_cp * (d : ℝ) ^ 12 / ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ≤
          ((sec5Copies G b₀).card : ℝ) := by
  let cE : ℝ := 1 / (1152 * ((Cr : ℝ) + 1))
  let c₁ : ℝ := cE ^ 2 / 4
  have hcE : 0 < cE := div_pos zero_lt_one (by have : (0 : ℝ) ≤ Cr := Nat.cast_nonneg _; linarith)
  have hc₁ : 0 < c₁ := div_pos (sq_pos_of_pos hcE) (by norm_num)
  let Kp : ℝ := 441 + 5 * 21 ^ 3 * 30
  let D₁ : ℕ := 24 * Cr * (Cr + 1)
  let D₂ : ℕ := Nat.ceil (2 * (Cr : ℝ) ^ 3 / cE ^ 2)
  let D₃ : ℕ := Nat.ceil ((8 * (Cr : ℝ) ^ 5 * Kp / cE ^ 2) ^ (3 : ℝ))
  let D₄ : ℕ := Nat.ceil ((32 / c₁) ^ ((69 : ℝ) / 17))
  let D₀ : ℕ := max 2 (max D₁ (max D₂ (max D₃ D₄)))
  refine ⟨c₁ ^ 3 / 32, D₀, div_pos (pow_pos hc₁ 3) (by norm_num), le_max_left _ _, ?_⟩
  intro A B _ _ _ _ G d b₀ hAne hdD0 hS3 hA hB hN_bound
  set N : ℝ := ((Fintype.card A + Fintype.card B : ℕ) : ℝ)
  set M := Cr * d
  have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hdD0
  have hd1 : 1 ≤ d := by omega
  have hM1 : 1 ≤ M := Nat.mul_pos hCr hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hN1 : (1 : ℝ) ≤ N := by
    have := Fintype.card_pos_iff.mpr hAne
    simp only [N]; exact_mod_cast show 1 ≤ Fintype.card A + Fintype.card B by omega
  have hN_pos : 0 < N := by linarith only [hN1]
  have hAleN : (Fintype.card A : ℝ) ≤ N := by simp only [N]; exact_mod_cast Nat.le_add_right _ _
  have hBleN : (Fintype.card B : ℝ) ≤ N := by simp only [N]; exact_mod_cast Nat.le_add_left _ _
  have hrdeg : ∀ u : A, (rNbr G 9 u).card ≤ M ^ 2 := fun u => by
    simpa only [sq] using rNbr_card_le G 9 M M (fun a => (hA a).2) (fun b => (hB b).2) u
  -- Lower bound on E = ∑ deg_R
  set E := ∑ u : A, (rNbr G 9 u).card
  have hE_lo : cE * N * (d : ℝ) ^ 2 ≤ (E : ℝ) := by
    have hpart := (reg_part_bounds G Cr d hd1 hA hB).1
    have hP_lo : (Fintype.card A + Fintype.card B) * d ^ 2 ≤
        2 * (Cr + 1) * ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
      have h1 : Fintype.card B * (d * (d - 1)) ≤ ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) := by
        calc _ = ∑ _t : B, d * (d - 1) := by rw [sum_const, card_univ, smul_eq_mul]
          _ ≤ _ := sum_le_sum fun t _ => Nat.mul_le_mul (hB t).1 (Nat.sub_le_sub_right (hB t).1 1)
      have h2 : d ≤ 2 * (d - 1) := by omega
      calc _ ≤ ((Cr + 1) * Fintype.card B) * (d * (2 * (d - 1))) :=
            Nat.mul_le_mul hpart (by nlinarith only [h2])
        _ = 2 * (Cr + 1) * (Fintype.card B * (d * (d - 1))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hp1 := local_p1 G M hS3 (fun a => (hA a).2)
    have hd1' : D₁ ≤ d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hdD0)
    have hnat : (Fintype.card A + Fintype.card B) * d ^ 2 ≤ 1152 * (Cr + 1) * E := by
      have h1 : 2 * (Cr + 1) * (6 * M * Fintype.card A) * 2 ≤
          (Fintype.card A + Fintype.card B) * d ^ 2 := by
        calc _ = D₁ * d * Fintype.card A := by simp only [D₁, M]; ring
          _ ≤ d * d * (Fintype.card A + Fintype.card B) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right d hd1') (Nat.le_add_right _ _)
          _ = _ := by ring
      have h2 := Nat.mul_le_mul_left (2 * (Cr + 1)) hp1
      dsimp only [E]
      linarith only [hP_lo, h1, h2,
        show 2 * (Cr + 1) * (6 * M * Fintype.card A + 288 * E) =
          2 * (Cr + 1) * (6 * M * Fintype.card A) + 576 * (Cr + 1) * E by ring]
    have hR : N * (d : ℝ) ^ 2 ≤ 1152 * ((Cr : ℝ) + 1) * (E : ℝ) := by
      simp only [N]; exact_mod_cast hnat
    have hden : (0 : ℝ) < 1152 * ((Cr : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Cr := Nat.cast_nonneg _; linarith only [this]
    simp only [cE]
    rw [show 1 / (1152 * ((Cr : ℝ) + 1)) * N * (d : ℝ) ^ 2 =
      N * (d : ℝ) ^ 2 / (1152 * ((Cr : ℝ) + 1)) by ring, div_le_iff₀ hden]
    linarith only [hR]
  -- Ordered rainbow 2-edge paths
  let P2 := univ.filter (fun q : A × A × A =>
    rAdj G 9 q.1 q.2.1 ∧ rAdj G 9 q.2.1 q.2.2 ∧ rCol G b₀ q.1 q.2.1 ≠ rCol G b₀ q.2.1 q.2.2)
  have hP2_lo : (cE ^ 2 / 2) * N * (d : ℝ) ^ 4 ≤ (P2.card : ℝ) := by
    let All2 := univ.filter (fun q : A × A × A => rAdj G 9 q.1 q.2.1 ∧ rAdj G 9 q.2.1 q.2.2)
    let Same2 := univ.filter (fun q : A × A × A =>
      rAdj G 9 q.1 q.2.1 ∧ rAdj G 9 q.2.1 q.2.2 ∧ rCol G b₀ q.1 q.2.1 = rCol G b₀ q.2.1 q.2.2)
    have hAll2 : All2.card = ∑ w : A, (rNbr G 9 w).card ^ 2 := by
      have : All2.card = (univ.sigma fun w : A => rNbr G 9 w ×ˢ rNbr G 9 w).card := by
        refine card_bij (fun q _ => ⟨q.2.1, (q.1, q.2.2)⟩) ?_ ?_ ?_
        · rintro ⟨u, w, v⟩ hq
          obtain ⟨h1, h2⟩ := (mem_filter.mp hq).2
          exact mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_rNbr.mpr (rAdj_symm h1), mem_rNbr.mpr h2⟩⟩
        · rintro ⟨u₁, w₁, v₁⟩ _ ⟨u₂, w₂, v₂⟩ _ h
          cases h; rfl
        · rintro ⟨w, ⟨u, v⟩⟩ hq
          obtain ⟨h1, h2⟩ := mem_product.mp (mem_sigma.mp hq).2
          exact ⟨(u, w, v), mem_filter.mpr ⟨mem_univ _, rAdj_symm (mem_rNbr.mp h1), mem_rNbr.mp h2⟩, rfl⟩
      rw [this, card_sigma]; refine sum_congr rfl fun w _ => by rw [card_product, sq]
    have hSame2 : Same2.card ≤ Fintype.card A * M ^ 3 := by
      have hsub : Same2 ⊆ (univ.sigma fun u : A =>
          (rNbr G 9 u).sigma fun w => nbrB G (rCol G b₀ u w)).map
          ⟨fun q => (q.1, q.2.1, q.2.2), fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by cases h; rfl⟩ := by
        rintro ⟨u, w, v⟩ hq
        obtain ⟨h1, h2, hcol⟩ := (mem_filter.mp hq).2
        exact mem_map.mpr ⟨⟨u, ⟨w, v⟩⟩, mem_sigma.mpr ⟨mem_univ _, mem_sigma.mpr
          ⟨mem_rNbr.mpr h1, mem_nbrB.mpr (hcol ▸ rCol_adj_right h2)⟩⟩, rfl⟩
      calc Same2.card ≤ ∑ u : A, ∑ w ∈ rNbr G 9 u, (nbrB G (rCol G b₀ u w)).card := by
            have := card_le_card hsub; simpa using this
        _ ≤ ∑ _u : A, M ^ 2 * M := sum_le_sum fun u _ => by
            calc _ ≤ ∑ _w ∈ rNbr G 9 u, M := sum_le_sum fun w _ => (hB _).2
              _ = (rNbr G 9 u).card * M := by rw [sum_const, smul_eq_mul]
              _ ≤ M ^ 2 * M := Nat.mul_le_mul_right M (hrdeg u)
        _ = Fintype.card A * M ^ 3 := by simp only [sum_const, card_univ, smul_eq_mul]; ring
    have hsplit : All2.card ≤ P2.card + Same2.card := by
      have hsub : All2 ⊆ P2 ∪ Same2 := by
        rintro ⟨u, w, v⟩ hq
        obtain ⟨h1, h2⟩ := (mem_filter.mp hq).2
        by_cases hc : rCol G b₀ u w = rCol G b₀ w v
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1, h2, hc⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1, h2, hc⟩)
      exact le_trans (card_le_card hsub) (card_union_le _ _)
    have hcs := sq_sum_le_card_mul (univ : Finset A) (fun w => ((rNbr G 9 w).card : ℝ))
    have hAll2_lo : cE ^ 2 * N * (d : ℝ) ^ 4 ≤ (All2.card : ℝ) := by
      have hE2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hcE.le hN_pos.le) (sq_nonneg _)) hE_lo 2
      have hcs' : (E : ℝ) ^ 2 ≤ N * (All2.card : ℝ) := by
        have h1 : (E : ℝ) ^ 2 ≤ (Fintype.card A : ℝ) * (All2.card : ℝ) := by
          rw [card_univ] at hcs
          rw [hAll2]
          simpa only [E, Nat.cast_sum, Nat.cast_pow] using hcs
        exact le_trans h1 (mul_le_mul_of_nonneg_right hAleN (Nat.cast_nonneg _))
      refine le_of_mul_le_mul_left ?_ hN_pos
      linarith only [hE2, hcs',
        show N * (cE ^ 2 * N * (d : ℝ) ^ 4) = (cE * N * (d : ℝ) ^ 2) ^ 2 by ring]
    have hd2' : (2 * (Cr : ℝ) ^ 3 / cE ^ 2) ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdD0))))
    have hSame_le : (Same2.card : ℝ) ≤ (cE ^ 2 / 2) * N * (d : ℝ) ^ 4 := by
      have h1 : (Same2.card : ℝ) ≤ N * ((Cr : ℝ) * (d : ℝ)) ^ 3 := by
        have : (Same2.card : ℝ) ≤ (Fintype.card A : ℝ) * ((Cr : ℝ) * (d : ℝ)) ^ 3 := by exact_mod_cast hSame2
        exact le_trans this (mul_le_mul_of_nonneg_right hAleN (pow_nonneg (mul_nonneg (Nat.cast_nonneg Cr) hd_pos.le) 3))
      have h2 : (Cr : ℝ) ^ 3 ≤ (cE ^ 2 / 2) * (d : ℝ) := by
        have := (div_le_iff₀ (sq_pos_of_pos hcE)).mp hd2'
        linarith only [this]
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hN_pos.le (pow_nonneg hd_pos.le 3))
      linarith only [h1, h3,
        show N * ((Cr : ℝ) * (d : ℝ)) ^ 3 = (Cr : ℝ) ^ 3 * (N * (d : ℝ) ^ 3) by ring,
        show (cE ^ 2 / 2) * (d : ℝ) * (N * (d : ℝ) ^ 3) = (cE ^ 2 / 2) * N * (d : ℝ) ^ 4 by ring]
    have hsplitR : (All2.card : ℝ) ≤ (P2.card : ℝ) + (Same2.card : ℝ) := by exact_mod_cast hsplit
    linarith only [hAll2_lo, hSame_le, hsplitR]
  -- Filter out high-link paths
  set thrP : ℝ := (d : ℝ) ^ ((2 : ℝ) / 3)
  have hthrP_pos : 0 < thrP := Real.rpow_pos_of_pos hd_pos _
  let P2' := P2.filter (fun q =>
    (pLink G (rCol G b₀ q.1 q.2.1) q.2.2 : ℝ) ≤ thrP ∧
    (pLink G (rCol G b₀ q.2.1 q.2.2) q.1 : ℝ) ≤ thrP)
  have hP2'_lo : c₁ * N * (d : ℝ) ^ 4 ≤ (P2'.card : ℝ) := by
    let BadL := P2.filter (fun q => thrP < (pLink G (rCol G b₀ q.1 q.2.1) q.2.2 : ℝ))
    let BadR := P2.filter (fun q => thrP < (pLink G (rCol G b₀ q.2.1 q.2.2) q.1 : ℝ))
    have hBadR_eq : BadR.card = BadL.card := by
      refine card_bij (fun q _ => (q.2.2, q.2.1, q.1)) ?_ ?_ ?_
      · rintro ⟨u, w, v⟩ hq
        obtain ⟨hp, hgt⟩ := mem_filter.mp hq
        obtain ⟨h1, h2, hc⟩ := (mem_filter.mp hp).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rAdj_symm h2, rAdj_symm h1, ?_⟩, ?_⟩
        · rw [rCol_symm G b₀ v w, rCol_symm G b₀ w u]; exact hc.symm
        · simpa only [rCol_symm G b₀ v w] using hgt
      · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · rintro ⟨u, w, v⟩ hq
        obtain ⟨hp, hgt⟩ := mem_filter.mp hq
        obtain ⟨h1, h2, hc⟩ := (mem_filter.mp hp).2
        refine ⟨(v, w, u), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rAdj_symm h2, rAdj_symm h1, ?_⟩, ?_⟩, rfl⟩
        · rw [rCol_symm G b₀ v w, rCol_symm G b₀ w u]; exact hc.symm
        · simpa only [rCol_symm G b₀ w u] using hgt
    let HiP := (univ : Finset (B × A)).filter (fun p => thrP < (pLink G p.1 p.2 : ℝ))
    have hBadL_nat : BadL.card ≤ M * ∑ p ∈ HiP, pLink G p.1 p.2 := by
      refine (card_le_of_fiber_nat BadL HiP (fun q => (rCol G b₀ q.1 q.2.1, q.2.2))
        (fun p => M * pLink G p.1 p.2)
        (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)
        (fun ⟨t, v⟩ _ => by
          refine le_trans (card_le_card_of_injOn (fun q => (q.1, q.2.1))
            (t := nbrB G t ×ˢ (nbrB G t ∩ rNbr G 9 v))
            (fun ⟨u, w, v'⟩ hq => by
              obtain ⟨hqB, hfeq⟩ := mem_filter.mp (mem_coe.mp hq)
              rcases Prod.mk.inj hfeq with ⟨ht, hv⟩
              dsimp only at ht hv
              subst hv
              obtain ⟨h1, h2, _⟩ := (mem_filter.mp (mem_filter.mp hqB).1).2
              exact mem_coe.mpr (mem_product.mpr ⟨mem_nbrB.mpr (ht ▸ rCol_adj_left h1),
                mem_inter.mpr ⟨mem_nbrB.mpr (ht ▸ rCol_adj_right h1), mem_rNbr.mpr (rAdj_symm h2)⟩⟩))
            (fun ⟨u₁, w₁, v₁⟩ h₁ ⟨u₂, w₂, v₂⟩ h₂ heq => by
              rcases Prod.mk.inj heq with ⟨hu, hw⟩
              have hv₁ : v₁ = v := (Prod.mk.inj (mem_filter.mp (mem_coe.mp h₁)).2).2
              have hv₂ : v₂ = v := (Prod.mk.inj (mem_filter.mp (mem_coe.mp h₂)).2).2
              exact Prod.ext hu (Prod.ext hw (hv₁.trans hv₂.symm)))) ?_
          rw [card_product]; exact Nat.mul_le_mul_right _ (hB t).2)).trans (by rw [mul_sum])
    have hBadL_R : (BadL.card : ℝ) ≤ Kp * (Cr : ℝ) ^ 5 * N * (d : ℝ) ^ ((11 : ℝ) / 3) := by
      have hhi : ∑ p ∈ HiP, (pLink G p.1 p.2 : ℝ) ≤
          Kp * (Cr : ℝ) ^ 4 * N * (d : ℝ) ^ ((8 : ℝ) / 3) := by
        calc ∑ p ∈ HiP, (pLink G p.1 p.2 : ℝ)
            ≤ ∑ p ∈ HiP, (pLink G p.1 p.2 : ℝ) ^ 3 / (d : ℝ) ^ ((4 : ℝ) / 3) := sum_le_sum fun p hp => by
              have hgt : thrP < (pLink G p.1 p.2 : ℝ) := (mem_filter.mp hp).2
              have hsq : (d : ℝ) ^ ((4 : ℝ) / 3) = thrP ^ 2 := by
                simp only [thrP]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
              rw [le_div_iff₀ (Real.rpow_pos_of_pos hd_pos _), hsq]
              have h2 : thrP ^ 2 ≤ (pLink G p.1 p.2 : ℝ) ^ 2 := pow_le_pow_left₀ hthrP_pos.le hgt.le 2
              nlinarith only [h2, Nat.cast_nonneg (α := ℝ) (pLink G p.1 p.2)]
          _ ≤ ∑ p : B × A, (pLink G p.1 p.2 : ℝ) ^ 3 / (d : ℝ) ^ ((4 : ℝ) / 3) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Real.rpow_nonneg hd_pos.le _))
          _ = (∑ t : B, ∑ v : A, (pLink G t v : ℝ) ^ 3) / (d : ℝ) ^ ((4 : ℝ) / 3) := by
              rw [← sum_div_real, ← univ_product_univ, sum_product]
          _ ≤ (Kp * (Cr : ℝ) ^ 4 * N * (d : ℝ) ^ 4) / (d : ℝ) ^ ((4 : ℝ) / 3) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hd_pos.le _)
              have hnat : ∑ t : B, ∑ v : A, pLink G t v ^ 3 ≤
                  Fintype.card B * ((441 + 5 * 21 ^ 3 * 30) * M ^ 4) := by
                calc _ ≤ ∑ _t : B, ((441 + 5 * 21 ^ 3 * 30) * M ^ 4) :=
                      sum_le_sum fun t _ => (p7_bounds G M b₀ hM1 hS3 (fun a => (hA a).2) (fun b => (hB b).2) t).1
                  _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
              have hR : ∑ t : B, ∑ v : A, (pLink G t v : ℝ) ^ 3 ≤
                  (Fintype.card B : ℝ) * (Kp * ((Cr : ℝ) * (d : ℝ)) ^ 4) := by
                simp only [Kp]; exact_mod_cast hnat
              have h1 := mul_le_mul_of_nonneg_right hBleN
                (mul_nonneg (by norm_num [Kp] : 0 ≤ Kp) (pow_nonneg (mul_nonneg (Nat.cast_nonneg Cr) hd_pos.le) 4))
              linarith only [hR, h1,
                show N * (Kp * ((Cr : ℝ) * (d : ℝ)) ^ 4) = Kp * (Cr : ℝ) ^ 4 * N * (d : ℝ) ^ 4 by ring]
          _ = Kp * (Cr : ℝ) ^ 4 * N * (d : ℝ) ^ ((8 : ℝ) / 3) := by
              have hdp : (d : ℝ) ^ 4 / (d : ℝ) ^ ((4 : ℝ) / 3) = (d : ℝ) ^ ((8 : ℝ) / 3) := by
                rw [← Real.rpow_natCast, ← Real.rpow_sub hd_pos]; norm_num
              rw [mul_div_assoc, hdp]
      have hR : (BadL.card : ℝ) ≤ (Cr : ℝ) * (d : ℝ) * ∑ p ∈ HiP, (pLink G p.1 p.2 : ℝ) := by
        rw [← Nat.cast_sum]
        have h' : BadL.card ≤ Cr * d * ∑ p ∈ HiP, pLink G p.1 p.2 := hBadL_nat
        exact_mod_cast h'
      have hmul := mul_le_mul_of_nonneg_left hhi (mul_nonneg (Nat.cast_nonneg Cr) hd_pos.le)
      have hdp : (d : ℝ) * (d : ℝ) ^ ((8 : ℝ) / 3) = (d : ℝ) ^ ((11 : ℝ) / 3) := by
        calc _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ ((8 : ℝ) / 3) := by rw [Real.rpow_one]
          _ = (d : ℝ) ^ ((1 : ℝ) + 8 / 3) := (Real.rpow_add hd_pos _ _).symm
          _ = _ := by norm_num
      linarith only [hR, hmul,
        show (Cr : ℝ) * (d : ℝ) * (Kp * (Cr : ℝ) ^ 4 * N * (d : ℝ) ^ ((8 : ℝ) / 3)) =
          Kp * (Cr : ℝ) ^ 5 * N * ((d : ℝ) * (d : ℝ) ^ ((8 : ℝ) / 3)) by ring,
        congrArg (fun x => Kp * (Cr : ℝ) ^ 5 * N * x) hdp]
    have hcov : P2.card ≤ P2'.card + BadL.card + BadR.card := by
      have hsub : P2 ⊆ P2' ∪ (BadL ∪ BadR) := by
        intro q hq
        by_cases c1 : (pLink G (rCol G b₀ q.1 q.2.1) q.2.2 : ℝ) ≤ thrP
        · by_cases c2 : (pLink G (rCol G b₀ q.2.1 q.2.2) q.1 : ℝ) ≤ thrP
          · exact mem_union_left _ (mem_filter.mpr ⟨hq, c1, c2⟩)
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hq, lt_of_not_ge c2⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hq, lt_of_not_ge c1⟩))
      linarith only [card_le_card hsub, card_union_le P2' (BadL ∪ BadR), card_union_le BadL BadR]
    have hd3' : 8 * (Cr : ℝ) ^ 5 * Kp / cE ^ 2 ≤ (d : ℝ) ^ ((1 : ℝ) / 3) := by
      have hbase_nn : 0 ≤ 8 * (Cr : ℝ) ^ 5 * Kp / cE ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (pow_nonneg (Nat.cast_nonneg Cr) 5))
          (by norm_num [Kp] : 0 ≤ Kp)) (sq_pos_of_pos hcE).le
      have hd_ge : (8 * (Cr : ℝ) ^ 5 * Kp / cE ^ 2) ^ (3 : ℝ) ≤ (d : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdD0)))))
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hd_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul hbase_nn, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hr; exact hr
    have hbad_small : 2 * (BadL.card : ℝ) ≤ (cE ^ 2 / 4) * N * (d : ℝ) ^ 4 := by
      have hcoef : 2 * (Kp * (Cr : ℝ) ^ 5) ≤ (cE ^ 2 / 4) * (d : ℝ) ^ ((1 : ℝ) / 3) := by
        have := (div_le_iff₀ (sq_pos_of_pos hcE)).mp hd3'
        linarith only [this]
      have hdp : (d : ℝ) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((11 : ℝ) / 3) = (d : ℝ) ^ 4 := by
        rw [← Real.rpow_add hd_pos, show (1 : ℝ) / 3 + 11 / 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hN_pos.le (Real.rpow_nonneg hd_pos.le ((11 : ℝ) / 3)))
      linarith only [hBadL_R, hmul,
        show (cE ^ 2 / 4) * (d : ℝ) ^ ((1 : ℝ) / 3) * (N * (d : ℝ) ^ ((11 : ℝ) / 3)) =
          (cE ^ 2 / 4) * N * ((d : ℝ) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((11 : ℝ) / 3)) by ring,
        congrArg (fun x => (cE ^ 2 / 4) * N * x) hdp]
    have hcovR : (P2.card : ℝ) ≤ (P2'.card : ℝ) + 2 * (BadL.card : ℝ) := by
      rw [hBadR_eq] at hcov; exact_mod_cast (show P2.card ≤ P2'.card + 2 * BadL.card by omega)
    dsimp only [c₁]; linarith only [hP2_lo, hbad_small, hcovR]
  -- Greedily assemble ordered copies of S_2
  let midSet (p : A × A) : Finset A := univ.filter (fun w => (p.1, w, p.2) ∈ P2')
  have hsum_mid : ∑ p : A × A, (midSet p).card = P2'.card := by
    rw [← card_sigma]
    refine card_bij (fun q _ => (q.1.1, q.2, q.1.2)) ?_ ?_ ?_
    · rintro ⟨⟨u, v⟩, w⟩ hq; exact (mem_filter.mp (mem_sigma.mp hq).2).2
    · rintro ⟨⟨u₁, v₁⟩, w₁⟩ _ ⟨⟨u₂, v₂⟩, w₂⟩ _ h
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · rintro ⟨u, w, v⟩ hq
      exact ⟨⟨(u, v), w⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hq⟩⟩, rfl⟩
  have hcol_cap : ∀ (u v : A) (t : B),
      ((midSet (u, v)).filter (fun w => rCol G b₀ u w = t ∨ rCol G b₀ v w = t)).card ≤
        2 * Nat.floor thrP := by
    intro u v t
    let S₁ := (midSet (u, v)).filter (fun w => rCol G b₀ u w = t)
    let S₂ := (midSet (u, v)).filter (fun w => rCol G b₀ v w = t)
    have h1 : S₁.card ≤ Nat.floor thrP := by
      by_cases hne : S₁.Nonempty
      · obtain ⟨w₀, hw₀⟩ := hne
        obtain ⟨hw₀m, hw₀t⟩ := mem_filter.mp hw₀
        have hw₀p := (mem_filter.mp (mem_filter.mp hw₀m).2).2.1
        rw [hw₀t] at hw₀p
        have hsub : S₁ ⊆ nbrB G t ∩ rNbr G 9 v := fun w hw => by
          obtain ⟨hwm, hwt⟩ := mem_filter.mp hw
          obtain ⟨ha1, ha2, _⟩ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hwm).2).1).2
          exact mem_inter.mpr ⟨mem_nbrB.mpr (hwt ▸ rCol_adj_right ha1), mem_rNbr.mpr (rAdj_symm ha2)⟩
        exact le_trans (card_le_card hsub) (Nat.le_floor hw₀p)
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    have h2 : S₂.card ≤ Nat.floor thrP := by
      by_cases hne : S₂.Nonempty
      · obtain ⟨w₀, hw₀⟩ := hne
        obtain ⟨hw₀m, hw₀t⟩ := mem_filter.mp hw₀
        have hw₀p := (mem_filter.mp (mem_filter.mp hw₀m).2).2.2
        rw [rCol_symm G b₀ w₀ v, hw₀t] at hw₀p
        have hsub : S₂ ⊆ nbrB G t ∩ rNbr G 9 u := fun w hw => by
          obtain ⟨hwm, hwt⟩ := mem_filter.mp hw
          obtain ⟨ha1, ha2, _⟩ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hwm).2).1).2
          exact mem_inter.mpr ⟨mem_nbrB.mpr (hwt ▸ rCol_adj_right (rAdj_symm ha2)), mem_rNbr.mpr ha1⟩
        exact le_trans (card_le_card hsub) (Nat.le_floor hw₀p)
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    have hsub : (midSet (u, v)).filter (fun w => rCol G b₀ u w = t ∨ rCol G b₀ v w = t) ⊆ S₁ ∪ S₂ := by
      intro w hw; obtain ⟨h1', h2' | h2'⟩ := mem_filter.mp hw
      · exact mem_union_left _ (mem_filter.mpr ⟨h1', h2'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1', h2'⟩)
    linarith only [card_le_card hsub, card_union_le S₁ S₂, h1, h2]
  let Q := (univ : Finset (A × A)).filter (fun p => (c₁ / 2) * (d : ℝ) ^ 4 / N ≤ ((midSet p).card : ℝ))
  have hQ_sum : (c₁ / 2) * N * (d : ℝ) ^ 4 ≤ ∑ p ∈ Q, ((midSet p).card : ℝ) := by
    let Q' := (univ : Finset (A × A)).filter (fun p => ((midSet p).card : ℝ) < (c₁ / 2) * (d : ℝ) ^ 4 / N)
    have hQ'_sum : ∑ p ∈ Q', ((midSet p).card : ℝ) ≤ (c₁ / 2) * N * (d : ℝ) ^ 4 := by
      calc _ ≤ ∑ _p ∈ Q', (c₁ / 2) * (d : ℝ) ^ 4 / N := sum_le_sum fun p hp => (mem_filter.mp hp).2.le
        _ = (Q'.card : ℝ) * ((c₁ / 2) * (d : ℝ) ^ 4 / N) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ N ^ 2 * ((c₁ / 2) * (d : ℝ) ^ 4 / N) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg (by linarith only [hc₁]) (pow_nonneg hd_pos.le 4)) hN_pos.le)
            have : (Q'.card : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 := by
              have h1 : Q'.card ≤ Fintype.card A ^ 2 := by
                calc Q'.card ≤ (univ : Finset (A × A)).card := card_le_univ _
                  _ = Fintype.card A ^ 2 := by simp [sq]
              exact_mod_cast h1
            exact le_trans this (pow_le_pow_left₀ (Nat.cast_nonneg _) hAleN 2)
        _ = (c₁ / 2) * N * (d : ℝ) ^ 4 := by
            rw [show N ^ 2 * ((c₁ / 2) * (d : ℝ) ^ 4 / N) = (c₁ / 2) * (d : ℝ) ^ 4 * N * (N / N) by ring,
              div_self hN_pos.ne']; ring
    have htot : ∑ p : A × A, ((midSet p).card : ℝ) = ∑ p ∈ Q, ((midSet p).card : ℝ) + ∑ p ∈ Q', ((midSet p).card : ℝ) := by
      have hd' : Disjoint Q Q' := by
        rw [disjoint_left]; intro p h1 h2; linarith only [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
      have hu : Q ∪ Q' = univ := by
        ext p; simp only [Q, Q', mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact le_or_gt _ _
      rw [← sum_union hd', hu]
    have hsumR : (P2'.card : ℝ) = ∑ p : A × A, ((midSet p).card : ℝ) := by
      rw [← Nat.cast_sum, hsum_mid]
    linarith only [hP2'_lo, hsumR, htot, hQ'_sum]
  let Copies := (univ : Finset ((A × A × A) × A × A)).filter (fun q =>
    isDist3 q.1 ∧ q.2.1 ≠ q.2.2 ∧ isRainbow G 9 b₀ q.1 q.2.1 ∧ isRainbow G 9 b₀ q.1 q.2.2 ∧
    Disjoint (colSet G b₀ q.2.1 q.1) (colSet G b₀ q.2.2 q.1))
  have hQ_greedy : ∀ p ∈ Q, (midSet p).card ^ 3 ≤
      4 * ((univ : Finset (A × A × A)).filter (fun T => (T, p) ∈ Copies)).card := by
    rintro ⟨u, v⟩ hp
    set Mp := midSet (u, v)
    set m := Mp.card
    set cap := 2 * Nat.floor thrP
    have h8cap : 8 * cap ≤ m := by
      have hN_hi : N ≤ (d : ℝ) ^ ((71 : ℝ) / 23) := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hN_bound (by norm_num : (0 : ℝ) ≤ 71 / 23)
        rw [← Real.rpow_mul hN_pos.le] at h; norm_num at h; exact h
      have hd4' : 32 / c₁ ≤ (d : ℝ) ^ ((17 : ℝ) / 69) := by
        have hd_ge : (32 / c₁) ^ ((69 : ℝ) / 17) ≤ (d : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdD0)))))
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (by norm_num) hc₁.le) _) hd_ge (by norm_num : (0 : ℝ) ≤ 17 / 69)
        rw [← Real.rpow_mul (div_nonneg (by norm_num) hc₁.le)] at hr; norm_num at hr; exact hr
      have hm_ge : (c₁ / 2) * (d : ℝ) ^ 4 / N ≤ (m : ℝ) := (mem_filter.mp hp).2
      have hcap_le : (cap : ℝ) ≤ 2 * thrP := by
        simp only [cap, Nat.cast_mul, Nat.cast_ofNat]; linarith only [Nat.floor_le hthrP_pos.le]
      have h1 : 16 * thrP ≤ (c₁ / 2) * (d : ℝ) ^ ((21 : ℝ) / 23) := by
        have hc' : 16 ≤ (c₁ / 2) * (d : ℝ) ^ ((17 : ℝ) / 69) := by
          have := (div_le_iff₀ hc₁).mp hd4'; linarith only [this]
        have hdp : (d : ℝ) ^ ((17 : ℝ) / 69) * thrP = (d : ℝ) ^ ((21 : ℝ) / 23) := by
          simp only [thrP]; rw [← Real.rpow_add hd_pos]; norm_num
        have := mul_le_mul_of_nonneg_right hc' hthrP_pos.le
        rw [mul_assoc, hdp] at this; exact this
      have h2 : (d : ℝ) ^ ((21 : ℝ) / 23) ≤ (d : ℝ) ^ 4 / N := by
        rw [le_div_iff₀ hN_pos]
        calc (d : ℝ) ^ ((21 : ℝ) / 23) * N
            ≤ (d : ℝ) ^ ((21 : ℝ) / 23) * (d : ℝ) ^ ((71 : ℝ) / 23) :=
              mul_le_mul_of_nonneg_left hN_hi (Real.rpow_nonneg hd_pos.le _)
          _ = (d : ℝ) ^ ((21 : ℝ) / 23 + 71 / 23) := (Real.rpow_add hd_pos _ _).symm
          _ = (d : ℝ) ^ 4 := by rw [show (21 : ℝ) / 23 + 71 / 23 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h3 : (8 * (cap : ℝ)) ≤ (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c₁ / 2 by linarith only [hc₁])
        linarith only [hcap_le, h1, this, hm_ge,
          show (c₁ / 2) * ((d : ℝ) ^ 4 / N) = (c₁ / 2) * (d : ℝ) ^ 4 / N by ring]
      exact_mod_cast h3
    let cs (w : A) : Finset B := {rCol G b₀ u w, rCol G b₀ v w}
    have hhit_le : ∀ F : Finset B, (Mp.filter (fun w => ¬ Disjoint (cs w) F)).card ≤ F.card * cap := by
      intro F
      have hsub : Mp.filter (fun w => ¬ Disjoint (cs w) F) ⊆
          F.biUnion (fun t => Mp.filter (fun w => rCol G b₀ u w = t ∨ rCol G b₀ v w = t)) := by
        intro w hw
        obtain ⟨hwm, hnd⟩ := mem_filter.mp hw
        obtain ⟨t, htc, htF⟩ := Finset.not_disjoint_iff.mp hnd
        simp only [cs, mem_insert, mem_singleton] at htc
        exact mem_biUnion.mpr ⟨t, htF, mem_filter.mpr ⟨hwm, htc.imp Eq.symm Eq.symm⟩⟩
      calc _ ≤ ∑ t ∈ F, (Mp.filter (fun w => rCol G b₀ u w = t ∨ rCol G b₀ v w = t)).card :=
            le_trans (card_le_card hsub) card_biUnion_le
        _ ≤ ∑ _t ∈ F, cap := sum_le_sum fun t _ => hcol_cap u v t
        _ = F.card * cap := by rw [sum_const, smul_eq_mul]
    let okY (x : A) := Mp.filter (fun y => Disjoint (cs y) (cs x))
    let okZ (x y : A) := Mp.filter (fun z => Disjoint (cs z) (cs x ∪ cs y))
    let sig := Mp.sigma fun x => (okY x).sigma fun y => okZ x y
    have hsig_sub : sig.card ≤ ((univ : Finset (A × A × A)).filter (fun T => (T, (u, v)) ∈ Copies)).card := by
      refine card_le_card_of_injOn (fun q => (q.1, q.2.1, q.2.2)) ?_ ?_
      · rintro ⟨x, ⟨y, z⟩⟩ hq
        obtain ⟨hx, hyz⟩ := mem_sigma.mp (mem_coe.mp hq)
        obtain ⟨hy, hz⟩ := mem_sigma.mp hyz
        obtain ⟨hyM, hdy⟩ := mem_filter.mp hy
        obtain ⟨hzM, hdz⟩ := mem_filter.mp hz
        have hp_of : ∀ w ∈ Mp, rAdj G 9 u w ∧ rAdj G 9 v w ∧ rCol G b₀ u w ≠ rCol G b₀ v w := fun w hw => by
          obtain ⟨h1, h2, hc⟩ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).2).1).2
          rw [rCol_symm G b₀ w v] at hc
          exact ⟨h1, rAdj_symm h2, hc⟩
        obtain ⟨hux, hvx, hcx⟩ := hp_of x hx
        obtain ⟨huy, hvy, hcy⟩ := hp_of y hyM
        obtain ⟨huz, hvz, hcz⟩ := hp_of z hzM
        have hne_c : ∀ {w₁ w₂ : A}, Disjoint (cs w₁) (cs w₂) →
            ∀ {a₁ a₂ : A}, (a₁ = u ∨ a₁ = v) → (a₂ = u ∨ a₂ = v) →
              rCol G b₀ a₁ w₁ ≠ rCol G b₀ a₂ w₂ := fun {w₁ w₂} hd {a₁ a₂} ha₁ ha₂ heq => by
          have m1 : rCol G b₀ a₁ w₁ ∈ cs w₁ := by rcases ha₁ with rfl | rfl <;> simp [cs]
          have m2 : rCol G b₀ a₂ w₂ ∈ cs w₂ := by rcases ha₂ with rfl | rfl <;> simp [cs]
          exact Finset.disjoint_left.mp hd m1 (heq ▸ m2)
        have hdzx := hdz.mono_right subset_union_left
        have hdzy := hdz.mono_right subset_union_right
        have cxy_u : rCol G b₀ u x ≠ rCol G b₀ u y := (hne_c hdy (Or.inl rfl) (Or.inl rfl)).symm
        have cxz_u : rCol G b₀ u x ≠ rCol G b₀ u z := (hne_c hdzx (Or.inl rfl) (Or.inl rfl)).symm
        have cyz_u : rCol G b₀ u y ≠ rCol G b₀ u z := (hne_c hdzy (Or.inl rfl) (Or.inl rfl)).symm
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
          ⟨fun h => cxy_u (congrArg (rCol G b₀ u) h), fun h => cxz_u (congrArg (rCol G b₀ u) h),
            fun h => cyz_u (congrArg (rCol G b₀ u) h)⟩,
          fun h => hcx (congrArg (fun a => rCol G b₀ a x) h),
          ⟨hux, huy, huz, cxy_u, cxz_u, cyz_u⟩,
          ⟨hvx, hvy, hvz, (hne_c hdy (Or.inr rfl) (Or.inr rfl)).symm,
            (hne_c hdzx (Or.inr rfl) (Or.inr rfl)).symm,
            (hne_c hdzy (Or.inr rfl) (Or.inr rfl)).symm⟩, ?_⟩⟩)
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨i, rfl⟩ := mem_colSet_iff.mp ht1
        obtain ⟨j, hj⟩ := mem_colSet_iff.mp ht2
        fin_cases i <;> fin_cases j <;> simp only [tAt] at hj
        · exact hcx hj.symm
        · exact hne_c hdy (Or.inr rfl) (Or.inl rfl) hj
        · exact hne_c hdzx (Or.inr rfl) (Or.inl rfl) hj
        · exact hne_c hdy (Or.inl rfl) (Or.inr rfl) hj.symm
        · exact hcy hj.symm
        · exact hne_c hdzy (Or.inr rfl) (Or.inl rfl) hj
        · exact hne_c hdzx (Or.inl rfl) (Or.inr rfl) hj.symm
        · exact hne_c hdzy (Or.inl rfl) (Or.inr rfl) hj.symm
        · exact hcz hj.symm
      · rintro ⟨x₁, ⟨y₁, z₁⟩⟩ _ ⟨x₂, ⟨y₂, z₂⟩⟩ _ h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    have hsig_ge : m * (m - 2 * cap) * (m - 4 * cap) ≤ sig.card := by
      simp only [sig, card_sigma]
      calc m * (m - 2 * cap) * (m - 4 * cap)
          = ∑ _x ∈ Mp, (m - 2 * cap) * (m - 4 * cap) := by rw [sum_const, smul_eq_mul, mul_assoc]
        _ ≤ _ := sum_le_sum fun x _ => by
            have hy_ge : m - 2 * cap ≤ (okY x).card := by
              have h1 := Finset.card_filter_add_card_filter_not (s := Mp) (fun y => Disjoint (cs y) (cs x))
              have h2 := hhit_le (cs x)
              have h3 : (cs x).card ≤ 2 := card_le_two
              have h4 := Nat.mul_le_mul_right cap h3
              dsimp only [okY, m] at h1 ⊢; omega
            calc (m - 2 * cap) * (m - 4 * cap)
                ≤ (okY x).card * (m - 4 * cap) := Nat.mul_le_mul_right _ hy_ge
              _ = ∑ _y ∈ okY x, (m - 4 * cap) := by rw [sum_const, smul_eq_mul]
              _ ≤ _ := sum_le_sum fun y _ => by
                  have h1 := Finset.card_filter_add_card_filter_not (s := Mp) (fun z => Disjoint (cs z) (cs x ∪ cs y))
                  have h2 := hhit_le (cs x ∪ cs y)
                  have h3 : (cs x ∪ cs y).card ≤ 4 := le_trans (card_union_le _ _) (Nat.add_le_add card_le_two card_le_two)
                  have h4 := Nat.mul_le_mul_right cap h3
                  dsimp only [okZ, m] at h1 ⊢; omega
    have h1 : m ≤ 2 * (m - 2 * cap) := by omega
    have h2 : m ≤ 2 * (m - 4 * cap) := by omega
    have h3 : m ^ 3 ≤ 4 * (m * (m - 2 * cap) * (m - 4 * cap)) := by
      have := Nat.mul_le_mul h1 h2
      calc m ^ 3 = m * (m * m) := by ring
        _ ≤ m * ((2 * (m - 2 * cap)) * (2 * (m - 4 * cap))) := Nat.mul_le_mul_left m this
        _ = 4 * (m * (m - 2 * cap) * (m - 4 * cap)) := by ring
    omega
  have hCopies_lo : (c₁ ^ 3 / 32) * (d : ℝ) ^ 12 / N ≤ (Copies.card : ℝ) := by
    have hsum_Q : ∑ p ∈ Q, (midSet p).card ^ 3 ≤ 4 * Copies.card := by
      calc _ ≤ ∑ p ∈ Q, 4 * ((univ : Finset (A × A × A)).filter (fun T => (T, p) ∈ Copies)).card :=
            sum_le_sum hQ_greedy
        _ = 4 * ∑ p ∈ Q, ((univ : Finset (A × A × A)).filter (fun T => (T, p) ∈ Copies)).card := (mul_sum ..).symm
        _ ≤ 4 * ∑ p : A × A, ((univ : Finset (A × A × A)).filter (fun T => (T, p) ∈ Copies)).card :=
            Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (subset_univ _))
        _ = 4 * Copies.card := by
            congr 1; simp only [Finset.card_filter]
            rw [sum_comm, ← sum_product (f := fun q : (A × A × A) × (A × A) => if q ∈ Copies then 1 else 0),
              univ_product_univ, ← Finset.card_filter, filter_mem_eq_inter, univ_inter]
    have hcs := cube_sum_le_card_sq_mul Q (fun p => ((midSet p).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    have hQcard : (Q.card : ℝ) ≤ N ^ 2 := by
      have h1 : (Q.card : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 := by
        have : Q.card ≤ Fintype.card A ^ 2 := by
          calc Q.card ≤ (univ : Finset (A × A)).card := card_le_univ _
            _ = Fintype.card A ^ 2 := by simp [sq]
        exact_mod_cast this
      exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hAleN 2)
    have hsumR : ∑ p ∈ Q, ((midSet p).card : ℝ) ^ 3 ≤ 4 * (Copies.card : ℝ) := by exact_mod_cast hsum_Q
    have hN4 : ((c₁ / 2) * N * (d : ℝ) ^ 4) ^ 3 ≤ N ^ 4 * (4 * (Copies.card : ℝ)) := by
      have a := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith only [hc₁]) hN_pos.le) (pow_nonneg hd_pos.le 4)) hQ_sum 3
      have b := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hQcard 2) hsumR
        (sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) 3) (pow_nonneg (sq_nonneg N) 2)
      linarith only [a, hcs, b, show (N ^ 2) ^ 2 = N ^ 4 by ring]
    rw [div_le_iff₀ hN_pos]
    refine le_of_mul_le_mul_left ?_ (pow_pos hN_pos 3)
    linarith only [hN4,
      show N ^ 3 * (c₁ ^ 3 / 32 * (d : ℝ) ^ 12) = ((c₁ / 2) * N * (d : ℝ) ^ 4) ^ 3 / 4 by ring,
      show N ^ 3 * ((Copies.card : ℝ) * N) = (N ^ 4 * (4 * (Copies.card : ℝ))) / 4 by ring]
  exact hCopies_lo

open Classical in
private lemma sec5_many_triples (Cr : ℕ) (hCr : 1 ≤ Cr) :
    ∃ (c₂ K_err : ℝ) (D₀ : ℕ), 0 < c₂ ∧ 0 < K_err ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (G : BipGraph A B) (d : ℕ) (b₀ : B),
        Nonempty A → D₀ ≤ d → OrientedS3Free G →
        (∀ a, d ≤ (nbrA G a).card ∧ (nbrA G a).card ≤ Cr * d) →
        (∀ b, d ≤ (nbrB G b).card ∧ (nbrB G b).card ≤ Cr * d) →
        ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ ((23 : ℝ) / 71) ≤ (d : ℝ) →
        let N : ℝ := ((Fintype.card A + Fintype.card B : ℕ) : ℝ)
        let L : ℝ := (d : ℝ) ^ ((8 : ℝ) / 23)
        let P₀ : ℝ := (d : ℝ) ^ ((11 : ℝ) / 23)
        c₂ * (d : ℝ) ^ 12 / N ≤
          K_err * N * (d : ℝ) ^ ((134 : ℝ) / 23) +
          ((univ.filter (SurvTriple G b₀ L P₀)).card : ℝ) := by
  obtain ⟨c_cp, D₀, hc_cp, hD₀2, hcp⟩ := sec5_copies_lower Cr hCr
  let Kq : ℝ := 441 + 5 * 21 ^ 3 * 900
  let Kb2 : ℝ := (Cr : ℝ) ^ 3 + 24 * 90 ^ 3 * Kq * (Cr : ℝ) ^ 5
  let Kps : ℝ := 441 * (Cr : ℝ) ^ 3 + 5 * 21 ^ 3 * Real.sqrt ((Cr : ℝ) ^ 3 * Kb2)
  let Kp4 : ℝ := 378 ^ 2 * (Cr : ℝ) ^ 6 + 5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2 * (Cr : ℝ) ^ 6
  let Ke1 : ℝ := 2 * Real.sqrt (885 * (Cr : ℝ) ^ 6 * Kp4)
  let Ke2 : ℝ := (5 * 21 ^ 3 * 18 ^ 3 * 3) * (Cr : ℝ) * Kb2
  let Ke3 : ℝ := 2 * (Cr : ℝ) ^ 3 * Kps
  let c₂ : ℝ := c_cp / 378 ^ 2
  let K_err : ℝ := 1 + (Ke1 + Ke2) / 378 ^ 2 + Ke3
  have hc₂ : 0 < c₂ := div_pos hc_cp (by norm_num)
  have hKe_pos : 0 < K_err := by
    have hKb2 : 0 ≤ Kb2 := by
      simp only [Kb2, Kq]
      exact add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
    have h1 : 0 ≤ Ke1 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ Ke2 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hKb2
    have h3 : 0 ≤ Ke3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
      (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    dsimp only [K_err]
    linarith only [h1, h2, h3]
  refine ⟨c₂, K_err, D₀, hc₂, hKe_pos, ?_⟩
  intro A B _ _ _ _ G d b₀ hAne hdD0 hS3 hA hB hN_bound N L P₀
  set H : ℝ := (d : ℝ) ^ ((18 : ℝ) / 23)
  set M := Cr * d
  have hd2 : 2 ≤ d := le_trans hD₀2 hdD0
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hN1 : (1 : ℝ) ≤ N := by
    have := Fintype.card_pos_iff.mpr hAne
    simp only [N]; exact_mod_cast show 1 ≤ Fintype.card A + Fintype.card B by omega
  have hN_pos : 0 < N := by linarith only [hN1]
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hd_pos _
  have hP0_pos : 0 < P₀ := Real.rpow_pos_of_pos hd_pos _
  have hrdeg : ∀ u : A, (rNbr G 9 u).card ≤ M ^ 2 := fun u => by
    simpa only [sq] using rNbr_card_le G 9 M M (fun a => (hA a).2) (fun b => (hB b).2) u
  let Copies := (univ : Finset ((A × A × A) × A × A)).filter (fun q =>
    isDist3 q.1 ∧ q.2.1 ≠ q.2.2 ∧ isRainbow G 9 b₀ q.1 q.2.1 ∧ isRainbow G 9 b₀ q.1 q.2.2 ∧
    Disjoint (colSet G b₀ q.2.1 q.1) (colSet G b₀ q.2.2 q.1))
  have hCopies_lo : c_cp * (d : ℝ) ^ 12 / N ≤ (Copies.card : ℝ) :=
    hcp G d b₀ hAne hdD0 hS3 hA hB hN_bound
  -- Three discards
  obtain ⟨hp9_1, hp9_2⟩ := p9_bounds G Cr d b₀ hCr hd1 hS3 (fun a => (hA a).2) (fun b => (hB b).2)
  have hps3 := (p8_bounds G Cr d b₀ hCr hd1 hS3 (fun a => (hA a).2) (fun b => (hB b).2)).2
  let Copies1 := Copies.filter (fun q => isGood G b₀ L q.1 q.2.1 ∧ isGood G b₀ L q.1 q.2.2)
  let Copies2 := Copies1.filter (fun q => gcount G b₀ L q.1 ≤ 378)
  have hdisc1 : ((Copies \ Copies1).card : ℝ) ≤ Ke1 * N * (d : ℝ) ^ ((134 : ℝ) / 23) := by
    have hnat : (Copies \ Copies1).card ≤
        2 * ∑ T ∈ distTriples A, (rcount G 9 b₀ T - gcount G b₀ L T) * rcount G 9 b₀ T := by
      let B1 := (distTriples A).sigma fun T =>
        ((rainbowNbrs G 9 b₀ T).filter (fun u => ¬ isGood G b₀ L T u)) ×ˢ rainbowNbrs G 9 b₀ T
      let B2 := (distTriples A).sigma fun T =>
        rainbowNbrs G 9 b₀ T ×ˢ ((rainbowNbrs G 9 b₀ T).filter (fun v => ¬ isGood G b₀ L T v))
      let D1 := Copies.filter (fun q => ¬ isGood G b₀ L q.1 q.2.1)
      let D2 := Copies.filter (fun q => ¬ isGood G b₀ L q.1 q.2.2)
      have hsub : Copies \ Copies1 ⊆ D1 ∪ D2 := by
        intro q hq
        obtain ⟨hqC, hnq⟩ := mem_sdiff.mp hq
        by_cases c1 : isGood G b₀ L q.1 q.2.1
        · exact mem_union_right _ (mem_filter.mpr ⟨hqC, fun c2 => hnq (mem_filter.mpr ⟨hqC, c1, c2⟩)⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hqC, c1⟩)
      have hD1 : D1.card ≤ B1.card := card_le_card_of_injOn (fun q => ⟨q.1, q.2⟩)
        (fun ⟨T, u, v⟩ hq => by
          obtain ⟨hqC, hng⟩ := mem_filter.mp (mem_coe.mp hq)
          obtain ⟨hdT, _, hu, hv, _⟩ := (mem_filter.mp hqC).2
          exact mem_coe.mpr (mem_sigma.mpr ⟨mem_distTriples.mpr hdT,
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_rainbowNbrs.mpr hu, hng⟩, mem_rainbowNbrs.mpr hv⟩⟩))
        (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h => by cases h; rfl)
      have hD2 : D2.card ≤ B2.card := card_le_card_of_injOn (fun q => ⟨q.1, q.2⟩)
        (fun ⟨T, u, v⟩ hq => by
          obtain ⟨hqC, hng⟩ := mem_filter.mp (mem_coe.mp hq)
          obtain ⟨hdT, _, hu, hv, _⟩ := (mem_filter.mp hqC).2
          exact mem_coe.mpr (mem_sigma.mpr ⟨mem_distTriples.mpr hdT,
            mem_product.mpr ⟨mem_rainbowNbrs.mpr hu, mem_filter.mpr ⟨mem_rainbowNbrs.mpr hv, hng⟩⟩⟩))
        (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h => by cases h; rfl)
      have hdiff : ∀ T, ((rainbowNbrs G 9 b₀ T).filter (fun u => ¬ isGood G b₀ L T u)).card =
          rcount G 9 b₀ T - gcount G b₀ L T := fun T => by
        have := Finset.card_filter_add_card_filter_not (s := rainbowNbrs G 9 b₀ T) (isGood G b₀ L T)
        simp only [rcount, gcount, goodNbrs]; omega
      have hB1 : B1.card = ∑ T ∈ distTriples A, (rcount G 9 b₀ T - gcount G b₀ L T) * rcount G 9 b₀ T := by
        simp only [B1, card_sigma, card_product, hdiff, rcount]
      have hB2 : B2.card = ∑ T ∈ distTriples A, (rcount G 9 b₀ T - gcount G b₀ L T) * rcount G 9 b₀ T := by
        simp only [B2, card_sigma, card_product, hdiff, rcount]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      linarith only [card_le_card hsub, card_union_le D1 D2, hD1, hD2, hB1, hB2]
    have hp4 : ∑ T ∈ distTriples A, (rcount G 9 b₀ T : ℝ) ^ 3 ≤ Kp4 * N * (d : ℝ) ^ 6 := by
      have hW_hi : ∑ T ∈ distTriples A, rcount G 9 b₀ T ≤ Fintype.card A * M ^ 6 := by
        have hswap : ∑ T ∈ distTriples A, rcount G 9 b₀ T =
            ∑ u : A, ((distTriples A).filter (fun T => isRainbow G 9 b₀ T u)).card := by
          simp only [rcount, rainbowNbrs, Finset.card_filter]; exact sum_comm
        rw [hswap]
        calc _ ≤ ∑ u : A, (rNbr G 9 u ×ˢ rNbr G 9 u ×ˢ rNbr G 9 u).card :=
              sum_le_sum fun u _ => card_le_card fun ⟨x, y, z⟩ hT => by
                have hr := (mem_filter.mp hT).2
                exact mem_product.mpr ⟨mem_rNbr.mpr hr.1, mem_product.mpr ⟨mem_rNbr.mpr hr.2.1, mem_rNbr.mpr hr.2.2.1⟩⟩
          _ ≤ ∑ _u : A, M ^ 6 := sum_le_sum fun u _ => by
              simp only [card_product]; have h := hrdeg u
              calc _ ≤ M ^ 2 * (M ^ 2 * M ^ 2) := Nat.mul_le_mul h (Nat.mul_le_mul h h)
                _ = M ^ 6 := by ring
          _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
      have hP_hi : ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) ≤ Fintype.card B * M ^ 2 := by
        calc _ ≤ ∑ _t : B, M ^ 2 := sum_le_sum fun t _ => by
              have := (hB t).2; rw [sq]; exact Nat.mul_le_mul this (le_trans (Nat.sub_le _ _) this)
          _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
      have hp2 := local_p2 G M b₀ hS3 (fun b => (hB b).2)
      have hnat : ∑ T ∈ distTriples A, rcount G 9 b₀ T ^ 3 ≤
          (378 ^ 2 * Cr ^ 6 + 5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2 * Cr ^ 6) *
            (Fintype.card A + Fintype.card B) * d ^ 6 := by
        have h1 : 378 ^ 2 * ∑ T ∈ distTriples A, rcount G 9 b₀ T ≤
            378 ^ 2 * Cr ^ 6 * (Fintype.card A + Fintype.card B) * d ^ 6 := by
          have := Nat.mul_le_mul_left (378 ^ 2) hW_hi
          have ha : Fintype.card A ≤ Fintype.card A + Fintype.card B := Nat.le_add_right _ _
          have := Nat.mul_le_mul_right (M ^ 6) ha
          simp only [M] at *; nlinarith only [‹378 ^ 2 * _ ≤ _›, ‹Fintype.card A * _ ≤ _›]
        have h2 : 5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2 * M ^ 4 *
              ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1) ≤
            5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2 * Cr ^ 6 * (Fintype.card A + Fintype.card B) * d ^ 6 := by
          calc 5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2 * M ^ 4 * ∑ t : B, (nbrB G t).card * ((nbrB G t).card - 1)
              ≤ 5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2 * M ^ 4 * (Fintype.card B * M ^ 2) :=
                Nat.mul_le_mul_left _ hP_hi
            _ ≤ 5 * 21 ^ 3 * 18 ^ 3 * 3 * 30 ^ 2 * 2 * M ^ 4 * ((Fintype.card A + Fintype.card B) * M ^ 2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
            _ = _ := by simp only [M]; ring
        linarith only [hp2, h1, h2]
      simp only [Kp4, N]; exact_mod_cast hnat
    have hcs := weighted_cs (distTriples A)
      (fun T => ((rcount G 9 b₀ T - gcount G b₀ L T : ℕ) : ℝ))
      (fun T => (rcount G 9 b₀ T : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
    have hr3_le : ∑ T ∈ distTriples A, ((rcount G 9 b₀ T - gcount G b₀ L T : ℕ) : ℝ) * (rcount G 9 b₀ T : ℝ) ^ 2 ≤
        ∑ T ∈ distTriples A, (rcount G 9 b₀ T : ℝ) ^ 3 := sum_le_sum fun T _ => by
      have h : ((rcount G 9 b₀ T - gcount G b₀ L T : ℕ) : ℝ) ≤ (rcount G 9 b₀ T : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith only [h, sq_nonneg (rcount G 9 b₀ T : ℝ)]
    have hsq : ((Copies \ Copies1).card : ℝ) ^ 2 ≤ (Ke1 * N * (d : ℝ) ^ ((134 : ℝ) / 23)) ^ 2 := by
      have hR : ((Copies \ Copies1).card : ℝ) ≤
          2 * ∑ T ∈ distTriples A, ((rcount G 9 b₀ T - gcount G b₀ L T : ℕ) : ℝ) * (rcount G 9 b₀ T : ℝ) := by
        exact_mod_cast hnat
      have hR2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2
      have hprod := mul_le_mul hp9_1 (le_trans hr3_le hp4)
        (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 885) (pow_nonneg (Nat.cast_nonneg Cr) 6)) hN_pos.le)
          (pow_nonneg hd_pos.le 6)) hL_pos.le)
      have hsqrt : Real.sqrt (885 * (Cr : ℝ) ^ 6 * Kp4) ^ 2 = 885 * (Cr : ℝ) ^ 6 * Kp4 :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 885) (pow_nonneg (Nat.cast_nonneg Cr) 6))
          (by
            simp only [Kp4]
            exact add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg Cr) 6))
              (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg Cr) 6))))
      have hdp : (d : ℝ) ^ 6 * (d : ℝ) ^ 6 / L = ((d : ℝ) ^ ((134 : ℝ) / 23)) ^ 2 := by
        simp only [L]
        rw [← Real.rpow_natCast (d : ℝ) 6, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos, ← Real.rpow_sub hd_pos]
        norm_num
      have heq : 4 * (885 * (Cr : ℝ) ^ 6 * N * (d : ℝ) ^ 6 / L * (Kp4 * N * (d : ℝ) ^ 6)) =
          (Ke1 * N * (d : ℝ) ^ ((134 : ℝ) / 23)) ^ 2 := by
        simp only [Ke1]
        calc _ = 4 * (885 * (Cr : ℝ) ^ 6 * Kp4) * N ^ 2 * ((d : ℝ) ^ 6 * (d : ℝ) ^ 6 / L) := by ring
          _ = 4 * Real.sqrt (885 * (Cr : ℝ) ^ 6 * Kp4) ^ 2 * N ^ 2 * ((d : ℝ) ^ ((134 : ℝ) / 23)) ^ 2 := by
              rw [hsqrt, hdp]
          _ = _ := by ring
      linarith only [hR2, hcs, hprod, heq]
    exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hN_pos.le)
      (Real.rpow_nonneg hd_pos.le _))
  have hdisc2 : ((Copies1 \ Copies2).card : ℝ) ≤ Ke2 * N * (d : ℝ) ^ ((134 : ℝ) / 23) := by
    let Big := (distTriples A).filter (fun T => 378 < gcount G b₀ L T)
    have hnat : (Copies1 \ Copies2).card ≤ ∑ T ∈ Big, gcount G b₀ L T ^ 3 := by
      let Bsig := Big.sigma fun T => goodNbrs G b₀ L T ×ˢ goodNbrs G b₀ L T
      have hle : (Copies1 \ Copies2).card ≤ Bsig.card := card_le_card_of_injOn (fun q => ⟨q.1, q.2⟩)
        (fun ⟨T, u, v⟩ hq => by
          obtain ⟨hq1, hnq2⟩ := mem_sdiff.mp (mem_coe.mp hq)
          obtain ⟨hqC, hgu, hgv⟩ := mem_filter.mp hq1
          have hgt : 378 < gcount G b₀ L T := by
            by_contra hle'; exact hnq2 (mem_filter.mpr ⟨hq1, not_lt.mp hle'⟩)
          exact mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_distTriples.mpr (mem_filter.mp hqC).2.1, hgt⟩,
            mem_product.mpr ⟨mem_goodNbrs.mpr hgu, mem_goodNbrs.mpr hgv⟩⟩))
        (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h => by cases h; rfl)
      calc _ ≤ ∑ T ∈ Big, gcount G b₀ L T * gcount G b₀ L T := by
            simpa only [Bsig, card_sigma, card_product, gcount] using hle
        _ ≤ ∑ T ∈ Big, gcount G b₀ L T ^ 3 := sum_le_sum fun T hT => by
            have hgt : 1 ≤ gcount G b₀ L T := by have := (mem_filter.mp hT).2; omega
            calc gcount G b₀ L T * gcount G b₀ L T = 1 * gcount G b₀ L T ^ 2 := by ring
              _ ≤ gcount G b₀ L T * gcount G b₀ L T ^ 2 := Nat.mul_le_mul_right _ hgt
              _ = gcount G b₀ L T ^ 3 := by ring
    have hR : ((Copies1 \ Copies2).card : ℝ) ≤ ∑ T ∈ Big, (gcount G b₀ L T : ℝ) ^ 3 := by exact_mod_cast hnat
    have hdp : (d : ℝ) ^ 4 * H ^ 2 ≤ (d : ℝ) ^ ((134 : ℝ) / 23) := by
      simp only [H]
      rw [← Real.rpow_natCast (d : ℝ) 4, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos]
      exact Real.rpow_le_rpow_of_exponent_le hd1R (by norm_num)
    have hKb2 : 0 ≤ Kb2 := by
      simp only [Kb2, Kq]
      exact add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
    have hcoef : 0 ≤ Ke2 * N := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hKb2) hN_pos.le
    calc ((Copies1 \ Copies2).card : ℝ) ≤ Ke2 * N * (d : ℝ) ^ 4 * H ^ 2 := le_trans hR hp9_2
      _ = (Ke2 * N) * ((d : ℝ) ^ 4 * H ^ 2) := by ring
      _ ≤ (Ke2 * N) * (d : ℝ) ^ ((134 : ℝ) / 23) := mul_le_mul_of_nonneg_left hdp hcoef
      _ = _ := by ring
  let Tri2 := Copies2.image Prod.fst
  have hCopies2_le : Copies2.card ≤ 378 ^ 2 * Tri2.card := by
    refine (card_le_of_fiber_nat Copies2 Tri2 Prod.fst (fun _ => 378 ^ 2)
      (fun q hq => mem_image_of_mem _ hq)
      (fun T _ => by
        by_cases hne : (Copies2.filter (fun q => q.1 = T)).Nonempty
        · obtain ⟨q₀, hq₀⟩ := hne
          obtain ⟨hq₀2, hq₀T⟩ := mem_filter.mp hq₀
          have hg378 : gcount G b₀ L T ≤ 378 := hq₀T ▸ (mem_filter.mp hq₀2).2
          have hle : (Copies2.filter (fun q => q.1 = T)).card ≤
              (goodNbrs G b₀ L T ×ˢ goodNbrs G b₀ L T).card :=
            card_le_card_of_injOn Prod.snd
              (by
                rintro ⟨T', u, v⟩ hq
                obtain ⟨hq2, hT'⟩ := mem_filter.mp (mem_coe.mp hq)
                dsimp only at hT'; subst hT'
                obtain ⟨_, hgu, hgv⟩ := mem_filter.mp (mem_filter.mp hq2).1
                exact mem_coe.mpr (mem_product.mpr ⟨mem_goodNbrs.mpr hgu, mem_goodNbrs.mpr hgv⟩))
              (by
                rintro ⟨T₁, p₁⟩ h₁ ⟨T₂, p₂⟩ h₂ hp
                have e1 : T₁ = T := (mem_filter.mp (mem_coe.mp h₁)).2
                have e2 : T₂ = T := (mem_filter.mp (mem_coe.mp h₂)).2
                exact Prod.ext (e1.trans e2.symm) hp)
          rw [card_product] at hle
          exact le_trans hle (by rw [sq]; exact Nat.mul_le_mul hg378 hg378)
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _)).trans
      (by rw [sum_const, smul_eq_mul, mul_comm])
  let BadTri := Tri2.filter (fun T => ¬ SurvTriple G b₀ L P₀ T)
  have hdisc3 : (BadTri.card : ℝ) ≤ Ke3 * N * (d : ℝ) ^ ((134 : ℝ) / 23) := by
    let B_one := (univ : Finset (A × A × A)).filter (fun T =>
      ∃ u : A, isGood G b₀ L T u ∧ P₀ < (pStar G b₀ L (rCol G b₀ u T.2.1) T.2.2 : ℝ))
    let B_two := (univ : Finset (A × A × A)).filter (fun T =>
      ∃ u : A, isGood G b₀ L T u ∧ P₀ < (pStar G b₀ L (rCol G b₀ u T.2.2) T.2.1 : ℝ))
    have hB_eq : B_two.card = B_one.card := by
      refine card_bij (fun T _ => (T.1, T.2.2, T.2.1)) ?_ ?_ ?_
      · rintro ⟨x, y, z⟩ hT
        obtain ⟨u, ⟨hr, c12, c13, c23⟩, hgt⟩ := (mem_filter.mp hT).2
        refine mem_filter.mpr ⟨mem_univ _, u, ⟨⟨hr.1, hr.2.2.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.symm⟩,
          c13, c12, by rw [blkInter_symm]; exact c23⟩, hgt⟩
      · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · rintro ⟨x, y, z⟩ hT
        obtain ⟨u, ⟨hr, c12, c13, c23⟩, hgt⟩ := (mem_filter.mp hT).2
        exact ⟨(x, z, y), mem_filter.mpr ⟨mem_univ _, u,
          ⟨⟨hr.1, hr.2.2.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.symm⟩,
            c13, c12, by rw [blkInter_symm]; exact c23⟩, hgt⟩, rfl⟩
    let HiPS := (univ : Finset (B × A)).filter (fun p => P₀ < (pStar G b₀ L p.1 p.2 : ℝ))
    have hBone_nat : B_one.card ≤ M ^ 3 * ∑ p ∈ HiPS, pStar G b₀ L p.1 p.2 := by
      let uOf (T : A × A × A) : A :=
        if h : ∃ u, isGood G b₀ L T u ∧ P₀ < (pStar G b₀ L (rCol G b₀ u T.2.1) T.2.2 : ℝ)
        then h.choose else T.1
      have huOf : ∀ T ∈ B_one, isGood G b₀ L T (uOf T) ∧
          P₀ < (pStar G b₀ L (rCol G b₀ (uOf T) T.2.1) T.2.2 : ℝ) := fun T hT => by
        have h := (mem_filter.mp hT).2
        simpa only [uOf, h, ↓reduceDIte] using h.choose_spec
      refine (card_le_of_fiber_nat B_one HiPS
        (fun T => (rCol G b₀ (uOf T) T.2.1, T.2.2))
        (fun p => M ^ 3 * pStar G b₀ L p.1 p.2)
        (fun T hT => mem_filter.mpr ⟨mem_univ _, (huOf T hT).2⟩)
        (fun ⟨t, z⟩ _ => by
          let Tgt := (uStar G b₀ L t z).sigma fun u => nbrB G t ×ˢ rNbr G 9 u
          have hle : (B_one.filter (fun T => (rCol G b₀ (uOf T) T.2.1, T.2.2) = (t, z))).card ≤
              Tgt.card :=
            card_le_card_of_injOn (fun T => ⟨uOf T, (T.2.1, T.1)⟩)
              (fun ⟨x, y, z'⟩ hT => by
                obtain ⟨hTB, hfeq⟩ := mem_filter.mp (mem_coe.mp hT)
                rcases Prod.mk.inj hfeq with ⟨ht, hz⟩
                dsimp only at ht hz; subst hz
                obtain ⟨hr, _, _, c23⟩ := (huOf (x, y, z') hTB).1
                have hu_mem : uOf (x, y, z') ∈ uStar G b₀ L t z' := by
                  refine mem_uStar.mpr ⟨mem_nbrB.mpr (ht ▸ rCol_adj_left hr.2.1),
                    rAdj_symm hr.2.2.1, ?_⟩
                  simpa only [← ht] using c23
                exact mem_coe.mpr (mem_sigma.mpr ⟨hu_mem,
                  mem_product.mpr ⟨mem_nbrB.mpr (ht ▸ rCol_adj_right hr.2.1),
                    mem_rNbr.mpr hr.1⟩⟩))
              (fun ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ heq => by
                have hval := congrArg (fun q : Σ _ : A, A × A => (q.2.1, q.2.2)) heq
                rcases Prod.mk.inj hval with ⟨hy, hx⟩
                have hz₁ : z₁ = z := (Prod.mk.inj (mem_filter.mp (mem_coe.mp h₁)).2).2
                have hz₂ : z₂ = z := (Prod.mk.inj (mem_filter.mp (mem_coe.mp h₂)).2).2
                exact Prod.ext hx (Prod.ext hy (hz₁.trans hz₂.symm)))
          refine le_trans hle ?_
          simp only [Tgt, card_sigma, card_product]
          calc _ ≤ ∑ _u ∈ uStar G b₀ L t z, M * M ^ 2 :=
                sum_le_sum fun u _ => Nat.mul_le_mul (hB t).2 (hrdeg u)
            _ = (uStar G b₀ L t z).card * (M * M ^ 2) := by rw [sum_const, smul_eq_mul]
            _ = M ^ 3 * pStar G b₀ L t z := by simp only [pStar]; ring)).trans (by rw [mul_sum])
    have hcov : BadTri.card ≤ B_one.card + B_two.card := by
      have hsub : BadTri ⊆ B_one ∪ B_two := by
        intro T hT
        obtain ⟨hT2, hns⟩ := mem_filter.mp hT
        obtain ⟨q, hq2, hqT⟩ := mem_image.mp hT2
        subst hqT
        obtain ⟨hq1, _⟩ := mem_filter.mp hq2
        obtain ⟨hqC, hgu, hgv⟩ := mem_filter.mp hq1
        obtain ⟨hdT, huv, _, _, hdisj⟩ := (mem_filter.mp hqC).2
        have hex : ∃ u ∈ goodNbrs G b₀ L q.1,
            P₀ < (pStar G b₀ L (rCol G b₀ u q.1.2.1) q.1.2.2 : ℝ) ∨
            P₀ < (pStar G b₀ L (rCol G b₀ u q.1.2.2) q.1.2.1 : ℝ) := by
          by_contra hall
          push Not at hall
          exact hns ⟨hdT, ⟨q.2.1, q.2.2, huv, hgu, hgv, hdisj⟩, hall⟩
        obtain ⟨u, hu, h1 | h2⟩ := hex
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, u, mem_goodNbrs.mp hu, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, u, mem_goodNbrs.mp hu, h2⟩)
      exact le_trans (card_le_card hsub) (card_union_le _ _)
    have hsum_hi : ∑ p ∈ HiPS, (pStar G b₀ L p.1 p.2 : ℝ) ≤
        Kps * N * (d : ℝ) ^ 3 * H / P₀ ^ 2 := by
      calc ∑ p ∈ HiPS, (pStar G b₀ L p.1 p.2 : ℝ)
          ≤ ∑ p ∈ HiPS, (pStar G b₀ L p.1 p.2 : ℝ) ^ 3 / P₀ ^ 2 := sum_le_sum fun p hp => by
            have hgt : P₀ < (pStar G b₀ L p.1 p.2 : ℝ) := (mem_filter.mp hp).2
            rw [le_div_iff₀ (sq_pos_of_pos hP0_pos)]
            have hsq := pow_le_pow_left₀ hP0_pos.le hgt.le 2
            nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) (pStar G b₀ L p.1 p.2)]
        _ ≤ ∑ p : B × A, (pStar G b₀ L p.1 p.2 : ℝ) ^ 3 / P₀ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (sq_nonneg P₀))
        _ = (∑ t : B, ∑ v : A, (pStar G b₀ L t v : ℝ) ^ 3) / P₀ ^ 2 := by
            rw [← sum_div_real, ← univ_product_univ, sum_product]
        _ ≤ _ := div_le_div_of_nonneg_right hps3 (sq_nonneg P₀)
    have hdp : (d : ℝ) ^ 3 * ((d : ℝ) ^ 3 * H / P₀ ^ 2) = (d : ℝ) ^ ((134 : ℝ) / 23) := by
      simp only [H, P₀]
      rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos, ← mul_div_assoc,
        ← Real.rpow_add hd_pos, ← Real.rpow_sub hd_pos]
      norm_num
    have hBadR : (BadTri.card : ℝ) ≤ 2 * ((Cr : ℝ) * (d : ℝ)) ^ 3 * ∑ p ∈ HiPS, (pStar G b₀ L p.1 p.2 : ℝ) := by
      have hnat : BadTri.card ≤ 2 * (Cr * d) ^ 3 * ∑ p ∈ HiPS, pStar G b₀ L p.1 p.2 := by
        calc BadTri.card ≤ B_one.card + B_two.card := hcov
          _ = 2 * B_one.card := by rw [hB_eq, two_mul]
          _ ≤ 2 * (M ^ 3 * ∑ p ∈ HiPS, pStar G b₀ L p.1 p.2) := Nat.mul_le_mul_left 2 hBone_nat
          _ = 2 * (Cr * d) ^ 3 * ∑ p ∈ HiPS, pStar G b₀ L p.1 p.2 := by rw [Nat.mul_assoc]
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hsum_hi
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (mul_nonneg (Nat.cast_nonneg Cr) hd_pos.le) 3))
    have halg : 2 * ((Cr : ℝ) * (d : ℝ)) ^ 3 * (Kps * N * (d : ℝ) ^ 3 * H / P₀ ^ 2) =
        Ke3 * N * (d : ℝ) ^ ((134 : ℝ) / 23) := by
      simp only [Ke3]
      calc _ = 2 * (Cr : ℝ) ^ 3 * Kps * N * ((d : ℝ) ^ 3 * ((d : ℝ) ^ 3 * H / P₀ ^ 2)) := by ring
        _ = _ := by rw [hdp]
    linarith only [hBadR, hmul, halg]
  -- Combine all counts
  have hC_split : Copies.card = (Copies \ Copies1).card + (Copies1 \ Copies2).card + Copies2.card := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun q => isGood G b₀ L q.1 q.2.1 ∧ isGood G b₀ L q.1 q.2.2) Copies)
    have h2 := card_sdiff_add_card_eq_card (filter_subset (fun q => gcount G b₀ L q.1 ≤ 378) Copies1)
    dsimp only [Copies1, Copies2] at h1 h2 ⊢; omega
  have hT_split : Tri2.card ≤ BadTri.card + (univ.filter (SurvTriple G b₀ L P₀)).card := by
    have hsub : Tri2 ⊆ BadTri ∪ univ.filter (SurvTriple G b₀ L P₀) := by
      intro T hT
      by_cases hs : SurvTriple G b₀ L P₀ T
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hs⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hT, hs⟩)
    exact le_trans (card_le_card hsub) (card_union_le _ _)
  have hCR : (Copies.card : ℝ) ≤ ((Copies \ Copies1).card : ℝ) + ((Copies1 \ Copies2).card : ℝ) +
      378 ^ 2 * (BadTri.card : ℝ) + 378 ^ 2 * ((univ.filter (SurvTriple G b₀ L P₀)).card : ℝ) := by
    have : Copies.card ≤ (Copies \ Copies1).card + (Copies1 \ Copies2).card +
        378 ^ 2 * BadTri.card + 378 ^ 2 * (univ.filter (SurvTriple G b₀ L P₀)).card := by
      nlinarith only [hC_split, hCopies2_le, hT_split]
    exact_mod_cast this
  have hNd_nn : 0 ≤ N * (d : ℝ) ^ ((134 : ℝ) / 23) :=
    mul_nonneg hN_pos.le (Real.rpow_nonneg hd_pos.le _)
  dsimp only [c₂, K_err]
  linarith only [hCopies_lo, hCR, hdisc1, hdisc2, hdisc3, hNd_nn,
    show c_cp / 378 ^ 2 * (d : ℝ) ^ 12 / N = (c_cp * (d : ℝ) ^ 12 / N) / 378 ^ 2 by ring]

open Classical in
private lemma sec6_fiber_bound (Cr : ℕ) (hCr : 1 ≤ Cr) :
    ∃ K_M : ℝ, 0 < K_M ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (G : BipGraph A B) (d : ℕ) (b₀ : B) (y z : A),
        24 ≤ d → OrientedS3Free G → IsHFree graphJ G.toSimpleGraph →
        (∀ a, d ≤ (nbrA G a).card ∧ (nbrA G a).card ≤ Cr * d) →
        (∀ b, d ≤ (nbrB G b).card ∧ (nbrB G b).card ≤ Cr * d) →
        let N : ℝ := ((Fintype.card A + Fintype.card B : ℕ) : ℝ)
        let L : ℝ := (d : ℝ) ^ ((8 : ℝ) / 23)
        let P₀ : ℝ := (d : ℝ) ^ ((11 : ℝ) / 23)
        ((univ.filter (fun x : A => SurvTriple G b₀ L P₀ (x, y, z))).card : ℝ) ≤
          K_M * N * (d : ℝ) ^ (-(8 : ℝ) / 23) := by
  classical
  obtain ⟨K_tail, hK_tail, htail⟩ := dyadic_tail_bound
  let Kh : ℝ := 3 * (Cr : ℝ) ^ 2
  have hKh_pos : 0 < Kh := mul_pos (by norm_num) (sq_pos_of_pos (Nat.cast_pos.mpr hCr))
  let S : ℝ := 324 * K_tail * ((Cr : ℝ) + Kh ^ ((2 : ℝ) / 3) + Kh ^ ((1 : ℝ) / 2))
  let A₀ : ℝ := max 2 (max S (S ^ 2))
  have hA₀2 : 2 ≤ A₀ := le_max_left _ _
  have hA₀_pos : 0 < A₀ := by linarith only [hA₀2]
  refine ⟨18 * A₀, by linarith only [hA₀_pos], ?_⟩
  intro A B _ _ _ _ G d b₀ y z hd24 hS3 hJ hA hB N L P₀
  set M_deg := Cr * d
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hP0_ge1 : 1 ≤ P₀ := Real.one_le_rpow hd1R (by norm_num)
  have hP0_pos : 0 < P₀ := by linarith only [hP0_ge1]
  have hBleN : (Fintype.card B : ℝ) ≤ N := by simp only [N]; exact_mod_cast Nat.le_add_left _ _
  have hrdeg : ∀ u : A, (rNbr G 9 u).card ≤ M_deg ^ 2 := fun u => by
    simpa only [sq] using rNbr_card_le G 9 M_deg M_deg (fun a => (hA a).2) (fun b => (hB b).2) u
  let X := (univ : Finset A).filter (fun x => SurvTriple G b₀ L P₀ (x, y, z))
  by_cases hXne : X.Nonempty
  · let uOf (x : A) : A := if h : SurvTriple G b₀ L P₀ (x, y, z) then h.2.1.choose else x
    let vOf (x : A) : A := if h : SurvTriple G b₀ L P₀ (x, y, z) then h.2.1.choose_spec.choose else x
    have huvOf : ∀ x ∈ X,
        isDist3 (x, y, z) ∧ uOf x ≠ vOf x ∧
        isGood G b₀ L (x, y, z) (uOf x) ∧ isGood G b₀ L (x, y, z) (vOf x) ∧
        Disjoint (colSet G b₀ (uOf x) (x, y, z)) (colSet G b₀ (vOf x) (x, y, z)) ∧
        ∀ u ∈ goodNbrs G b₀ L (x, y, z),
          (pStar G b₀ L (rCol G b₀ u y) z : ℝ) ≤ P₀ ∧
          (pStar G b₀ L (rCol G b₀ u z) y : ℝ) ≤ P₀ := fun x hx => by
      have hs : SurvTriple G b₀ L P₀ (x, y, z) := (mem_filter.mp hx).2
      have hspec := hs.2.1.choose_spec.choose_spec
      refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.2⟩
      · simpa only [uOf, vOf, hs, ↓reduceDIte] using hspec.1
      · simpa only [uOf, hs, ↓reduceDIte] using hspec.2.1
      · simpa only [vOf, hs, ↓reduceDIte] using hspec.2.2.1
      · simpa only [uOf, vOf, hs, ↓reduceDIte] using hspec.2.2.2
    let DA (x : A) : Finset A := {x, uOf x, vOf x}
    let DB (x : A) : Finset B :=
      colSet G b₀ (uOf x) (x, y, z) ∪ colSet G b₀ (vOf x) (x, y, z)
    let Dset (x : A) : Finset (A ⊕ B) := (DA x).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (DB x).map ⟨Sum.inr, Sum.inr_injective⟩
    have hDset_card : ∀ x, (Dset x).card ≤ 9 := fun x => by
      have h1 : (DA x).card ≤ 3 := by
        have := card_insert_le x {uOf x, vOf x}; have := card_le_two (a := uOf x) (b := vOf x)
        dsimp only [DA]; omega
      have h2 : (DB x).card ≤ 6 :=
        le_trans (card_union_le _ _) (Nat.add_le_add (card_colSet_le ..) (card_colSet_le ..))
      have h3 := card_union_le ((DA x).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((DB x).map ⟨Sum.inr, Sum.inr_injective⟩)
      rw [card_map, card_map] at h3
      dsimp only [Dset]; omega
    let Xa (a : A ⊕ B) : Finset A := X.filter (fun x => a ∈ Dset x)
    have hsum_h : ∑ a : A ⊕ B, (Xa a).card ≤ 9 * X.card := by
      have hswap : ∑ a : A ⊕ B, (Xa a).card = ∑ x ∈ X, (Dset x).card := by
        simp only [Xa, Finset.card_filter]; rw [sum_comm]
        exact sum_congr rfl fun x _ => by simp only [← Finset.card_filter, filter_mem_eq_inter, univ_inter]
      rw [hswap]
      calc _ ≤ ∑ _x ∈ X, 9 := sum_le_sum fun x _ => hDset_card x
        _ = X.card * 9 := by rw [sum_const, smul_eq_mul]
        _ = 9 * X.card := mul_comm _ _
    have hh_le : ∀ a : A ⊕ B, ((Xa a).card : ℝ) ≤ Kh * (d : ℝ) ^ ((57 : ℝ) / 23) := by
      have hM_ge1 : 1 ≤ M_deg := Nat.mul_pos hCr hd1
      have hM_le : M_deg ≤ M_deg ^ 2 := by rw [sq]; exact Nat.le_mul_self M_deg
      have hM2_ge1 : 1 ≤ M_deg ^ 2 := Nat.one_le_pow 2 M_deg hM_ge1
      have hdp : (d : ℝ) ^ 2 * P₀ = (d : ℝ) ^ ((57 : ℝ) / 23) := by
        simp only [P₀]; rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd_pos]; norm_num
      rintro (w | t)
      · have hsub : Xa (Sum.inl w) ⊆ {w} ∪ rNbr G 9 w := by
          intro x hx
          obtain ⟨hxX, hxD⟩ := mem_filter.mp hx
          have h1 := huvOf x hxX
          have hw : w ∈ DA x := by
            rcases mem_union.mp hxD with h | h
            · obtain ⟨w', hw', heq⟩ := mem_map.mp h; exact (Sum.inl.inj heq) ▸ hw'
            · obtain ⟨_, _, heq⟩ := mem_map.mp h; cases heq
          simp only [DA, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact mem_union_left _ (mem_singleton_self _)
          · exact mem_union_right _ (mem_rNbr.mpr h1.2.2.1.1.1)
          · exact mem_union_right _ (mem_rNbr.mpr h1.2.2.2.1.1.1)
        have hnat : (Xa (Sum.inl w)).card ≤ 3 * M_deg ^ 2 := by
          have := card_le_card hsub; have := card_union_le {w} (rNbr G 9 w)
          have := hrdeg w; simp only [card_singleton] at *; omega
        have hR : ((Xa (Sum.inl w)).card : ℝ) ≤ Kh * (d : ℝ) ^ 2 := by
          simp only [Kh, M_deg] at hnat ⊢
          have : ((Xa (Sum.inl w)).card : ℝ) ≤ 3 * ((Cr : ℝ) * (d : ℝ)) ^ 2 := by exact_mod_cast hnat
          linarith only [this]
        rw [← hdp, ← mul_assoc]
        exact le_trans hR (le_mul_of_one_le_right (mul_nonneg hKh_pos.le (sq_nonneg _)) hP0_ge1)
      · let Sx := Xa (Sum.inr t)
        have hmem_t : ∀ x ∈ Sx, ∃ w : A, isGood G b₀ L (x, y, z) w ∧
            (pStar G b₀ L (rCol G b₀ w y) z : ℝ) ≤ P₀ ∧
            (pStar G b₀ L (rCol G b₀ w z) y : ℝ) ≤ P₀ ∧
            (rCol G b₀ w x = t ∨ rCol G b₀ w y = t ∨ rCol G b₀ w z = t) := fun x hx => by
          obtain ⟨hxX, hxD⟩ := mem_filter.mp hx
          have h1 := huvOf x hxX
          have ht : t ∈ DB x := by
            rcases mem_union.mp hxD with h | h
            · obtain ⟨_, _, heq⟩ := mem_map.mp h; cases heq
            · obtain ⟨t', ht', heq⟩ := mem_map.mp h; exact (Sum.inr.inj heq) ▸ ht'
          rcases mem_union.mp ht with h | h
          · obtain ⟨j, hj⟩ := mem_colSet_iff.mp h
            have hp := h1.2.2.2.2.2 (uOf x) (mem_goodNbrs.mpr h1.2.2.1)
            refine ⟨uOf x, h1.2.2.1, hp.1, hp.2, ?_⟩
            fin_cases j
            · exact Or.inl hj
            · exact Or.inr (Or.inl hj)
            · exact Or.inr (Or.inr hj)
          · obtain ⟨j, hj⟩ := mem_colSet_iff.mp h
            have hp := h1.2.2.2.2.2 (vOf x) (mem_goodNbrs.mpr h1.2.2.2.1)
            refine ⟨vOf x, h1.2.2.2.1, hp.1, hp.2, ?_⟩
            fin_cases j
            · exact Or.inl hj
            · exact Or.inr (Or.inl hj)
            · exact Or.inr (Or.inr hj)
        let Fx := Sx.filter (fun x => x ∈ nbrB G t)
        let Fy := Sx.filter (fun x => ∃ w : A, isGood G b₀ L (x, y, z) w ∧
          (pStar G b₀ L t z : ℝ) ≤ P₀ ∧ rCol G b₀ w y = t)
        let Fz := Sx.filter (fun x => ∃ w : A, isGood G b₀ L (x, y, z) w ∧
          (pStar G b₀ L t y : ℝ) ≤ P₀ ∧ rCol G b₀ w z = t)
        have hcov : Sx ⊆ Fx ∪ (Fy ∪ Fz) := by
          intro x hx
          obtain ⟨w, hwg, hpy, hpz, h1 | h2 | h3⟩ := hmem_t x hx
          · exact mem_union_left _ (mem_filter.mpr ⟨hx, mem_nbrB.mpr (h1 ▸ rCol_adj_right hwg.1.1)⟩)
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx, w, hwg, h2 ▸ hpy, h2⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx, w, hwg, h3 ▸ hpz, h3⟩))
        have hFx : (Fx.card : ℝ) ≤ (M_deg : ℝ) ^ 2 := by
          have : Fx.card ≤ M_deg ^ 2 := le_trans (le_trans (card_le_card fun x hx => (mem_filter.mp hx).2) (hB t).2) hM_le
          exact_mod_cast this
        have hFy : (Fy.card : ℝ) ≤ (M_deg : ℝ) ^ 2 * P₀ := by
          by_cases hne : Fy.Nonempty
          · obtain ⟨_, hx₀⟩ := hne
            obtain ⟨_, _, _, hptz, _⟩ := mem_filter.mp hx₀
            have hsub : Fy ⊆ (uStar G b₀ L t z).biUnion (rNbr G 9) := by
              intro x hx
              obtain ⟨_, w, ⟨hr, _, _, c23⟩, _, hwy⟩ := mem_filter.mp hx
              exact mem_biUnion.mpr ⟨w, mem_uStar.mpr
                ⟨mem_nbrB.mpr (hwy ▸ rCol_adj_left hr.2.1), rAdj_symm hr.2.2.1,
                  by simpa only [← hwy] using c23⟩, mem_rNbr.mpr hr.1⟩
            have hnat : Fy.card ≤ pStar G b₀ L t z * M_deg ^ 2 := by
              calc Fy.card ≤ ∑ w ∈ uStar G b₀ L t z, (rNbr G 9 w).card :=
                    le_trans (card_le_card hsub) card_biUnion_le
                _ ≤ ∑ _w ∈ uStar G b₀ L t z, M_deg ^ 2 := sum_le_sum fun w _ => hrdeg w
                _ = _ := by rw [sum_const, smul_eq_mul]; rfl
            have hR : (Fy.card : ℝ) ≤ (pStar G b₀ L t z : ℝ) * (M_deg : ℝ) ^ 2 := by exact_mod_cast hnat
            have := mul_le_mul_of_nonneg_right hptz (sq_nonneg (M_deg : ℝ))
            linarith only [hR, this]
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
            exact mul_nonneg (sq_nonneg _) hP0_pos.le
        have hFz : (Fz.card : ℝ) ≤ (M_deg : ℝ) ^ 2 * P₀ := by
          by_cases hne : Fz.Nonempty
          · obtain ⟨_, hx₀⟩ := hne
            obtain ⟨_, _, _, hpty, _⟩ := mem_filter.mp hx₀
            have hsub : Fz ⊆ (uStar G b₀ L t y).biUnion (rNbr G 9) := by
              intro x hx
              obtain ⟨_, w, ⟨hr, _, _, c23⟩, _, hwz⟩ := mem_filter.mp hx
              exact mem_biUnion.mpr ⟨w, mem_uStar.mpr
                ⟨mem_nbrB.mpr (hwz ▸ rCol_adj_left hr.2.2.1), rAdj_symm hr.2.1,
                  by rw [← hwz, blkInter_symm]; exact c23⟩, mem_rNbr.mpr hr.1⟩
            have hnat : Fz.card ≤ pStar G b₀ L t y * M_deg ^ 2 := by
              calc Fz.card ≤ ∑ w ∈ uStar G b₀ L t y, (rNbr G 9 w).card :=
                    le_trans (card_le_card hsub) card_biUnion_le
                _ ≤ ∑ _w ∈ uStar G b₀ L t y, M_deg ^ 2 := sum_le_sum fun w _ => hrdeg w
                _ = _ := by rw [sum_const, smul_eq_mul]; rfl
            have hR : (Fz.card : ℝ) ≤ (pStar G b₀ L t y : ℝ) * (M_deg : ℝ) ^ 2 := by exact_mod_cast hnat
            have := mul_le_mul_of_nonneg_right hpty (sq_nonneg (M_deg : ℝ))
            linarith only [hR, this]
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
            exact mul_nonneg (sq_nonneg _) hP0_pos.le
        have hcovR : (Sx.card : ℝ) ≤ (Fx.card : ℝ) + (Fy.card : ℝ) + (Fz.card : ℝ) := by
          have : Sx.card ≤ Fx.card + Fy.card + Fz.card := by
            linarith only [card_le_card hcov, card_union_le Fx (Fy ∪ Fz), card_union_le Fy Fz]
          exact_mod_cast this
        have hFx' : (M_deg : ℝ) ^ 2 ≤ (M_deg : ℝ) ^ 2 * P₀ :=
          le_mul_of_one_le_right (sq_nonneg _) hP0_ge1
        rw [← hdp]
        change (Sx.card : ℝ) ≤ Kh * ((d : ℝ) ^ 2 * P₀)
        have hM2 : 3 * ((M_deg : ℝ) ^ 2 * P₀) = Kh * ((d : ℝ) ^ 2 * P₀) := by
          simp only [Kh, M_deg, Nat.cast_mul]; ring
        linarith only [hcovR, hFx, hFx', hFy, hFz, hM2]
    -- Count incidences through lam ∈ B
    let Klam (lam : B) : Finset A := X.filter (fun x => G.adj x lam ∧ lam ∉ DB x)
    have hsum_k : (d - 6) * X.card ≤ ∑ lam : B, (Klam lam).card := by
      have hswap : ∑ lam : B, (Klam lam).card = ∑ x ∈ X, (nbrA G x \ DB x).card := by
        simp only [Klam, Finset.card_filter]; rw [sum_comm]
        exact sum_congr rfl fun x _ => by
          rw [← Finset.card_filter]; congr 1; ext lam; simp
      rw [hswap]
      calc (d - 6) * X.card = ∑ _x ∈ X, (d - 6) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x _ => by
            have h1 := card_sdiff_add_card_inter (nbrA G x) (DB x)
            have h2 : (nbrA G x ∩ DB x).card ≤ 6 := by
              calc (nbrA G x ∩ DB x).card ≤ (DB x).card := card_le_card inter_subset_right
                _ ≤ (colSet G b₀ (uOf x) (x, y, z)).card + (colSet G b₀ (vOf x) (x, y, z)).card := card_union_le _ _
                _ ≤ 3 + 3 := Nat.add_le_add (card_colSet_le ..) (card_colSet_le ..)
            have h3 := (hA x).1
            omega
    have hheavy_lam : ∀ lam : B, (Klam lam).Nonempty →
        ∃ a : A ⊕ B, (Klam lam).card ≤ 9 * (nbrB G lam ∩ Xa a).card := by
      intro lam ⟨x₀, hx₀⟩
      obtain ⟨hx₀X, hx₀a, hx₀l⟩ := mem_filter.mp hx₀
      have h1₀ := huvOf x₀ hx₀X
      have hcov : Klam lam ⊆ (Dset x₀).biUnion (fun a => nbrB G lam ∩ Xa a) := by
        intro x₁ hx₁
        obtain ⟨hx₁X, hx₁a, hx₁l⟩ := mem_filter.mp hx₁
        have hnd : ¬ Disjoint (Dset x₀) (Dset x₁) := by
          intro hdisj
          have h1₁ := huvOf x₁ hx₁X
          have hdA : Disjoint (DA x₀) (DA x₁) := Finset.disjoint_left.mpr fun a ha0 ha1 =>
            Finset.disjoint_left.mp hdisj
              (mem_union_left _ (mem_map.mpr ⟨a, ha0, rfl⟩))
              (mem_union_left _ (mem_map.mpr ⟨a, ha1, rfl⟩))
          have hdB : Disjoint (DB x₀) (DB x₁) := Finset.disjoint_left.mpr fun b hb0 hb1 =>
            Finset.disjoint_left.mp hdisj
              (mem_union_right _ (mem_map.mpr ⟨b, hb0, rfl⟩))
              (mem_union_right _ (mem_map.mpr ⟨b, hb1, rfl⟩))
          exact hJ.false (copyJ_of_two_S2 h1₀.1.1 h1₀.1.2.1 h1₁.1.1 h1₁.1.2.1 h1₀.1.2.2
            h1₀.2.2.1.1 h1₀.2.2.2.1.1 h1₀.2.1 h1₀.2.2.2.2.1
            h1₁.2.2.1.1 h1₁.2.2.2.1.1 h1₁.2.1 h1₁.2.2.2.2.1
            hdA hdB hx₀l hx₁l hx₀a hx₁a)
        obtain ⟨a, ha0, ha1⟩ := Finset.not_disjoint_iff.mp hnd
        exact mem_biUnion.mpr ⟨a, ha0, mem_inter.mpr ⟨mem_nbrB.mpr hx₁a, mem_filter.mpr ⟨hx₁X, ha1⟩⟩⟩
      have hDne : (Dset x₀).Nonempty := ⟨Sum.inl x₀, mem_union_left _ (mem_map.mpr ⟨x₀, by simp [DA], rfl⟩)⟩
      have hsum : ∑ _a ∈ Dset x₀, (Klam lam).card ≤
          ∑ a ∈ Dset x₀, (Dset x₀).card * (nbrB G lam ∩ Xa a).card := by
        rw [sum_const, smul_eq_mul, ← mul_sum]
        exact Nat.mul_le_mul_left _ (le_trans (card_le_card hcov) card_biUnion_le)
      obtain ⟨a, _, hale⟩ := Finset.exists_le_of_sum_le hDne hsum
      exact ⟨a, le_trans hale (Nat.mul_le_mul_right _ (hDset_card x₀))⟩
    set D : ℝ := A₀ * (d : ℝ) ^ ((15 : ℝ) / 23)
    have hD2 : 2 ≤ D := by
      have := Real.one_le_rpow hd1R (by norm_num : (0 : ℝ) ≤ 15 / 23)
      nlinarith only [hA₀2, this]
    have hD_pos : 0 < D := by linarith only [hD2]
    have hD_half_pos : 0 < D ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hD_pos _
    have hlam_bound : ((d - 6) * X.card : ℝ) ≤
        9 * N * D + 9 * ∑ a : A ⊕ B,
          ((∑ lam ∈ univ.filter (fun lam : B => D ≤ ((nbrB G lam ∩ Xa a).card : ℝ)),
            (nbrB G lam ∩ Xa a).card : ℕ) : ℝ) := by
      have hpt : ∀ lam : B, ((Klam lam).card : ℝ) ≤ 9 * D + 9 * ∑ a : A ⊕ B,
          if D ≤ ((nbrB G lam ∩ Xa a).card : ℝ) then ((nbrB G lam ∩ Xa a).card : ℝ) else 0 := by
        intro lam
        by_cases hlt : ((Klam lam).card : ℝ) < 9 * D
        · have hnn : 0 ≤ ∑ a : A ⊕ B,
              if D ≤ ((nbrB G lam ∩ Xa a).card : ℝ) then ((nbrB G lam ∩ Xa a).card : ℝ) else 0 :=
            sum_nonneg fun a _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
          linarith only [hlt, hnn]
        · have hge : 9 * D ≤ ((Klam lam).card : ℝ) := le_of_not_gt hlt
          have hne : (Klam lam).Nonempty := Finset.card_pos.mp (by
            have : (0 : ℝ) < ((Klam lam).card : ℝ) := by linarith only [hD_pos, hge]
            exact_mod_cast this)
          obtain ⟨a₀, ha₀⟩ := hheavy_lam lam hne
          have ha₀R : ((Klam lam).card : ℝ) ≤ 9 * ((nbrB G lam ∩ Xa a₀).card : ℝ) := by exact_mod_cast ha₀
          have hD_le : D ≤ ((nbrB G lam ∩ Xa a₀).card : ℝ) := by linarith only [hge, ha₀R]
          have hle_sum : ((nbrB G lam ∩ Xa a₀).card : ℝ) ≤ ∑ a : A ⊕ B,
              if D ≤ ((nbrB G lam ∩ Xa a).card : ℝ) then ((nbrB G lam ∩ Xa a).card : ℝ) else 0 := by
            have := Finset.single_le_sum (s := univ) (a := a₀)
              (f := fun a : A ⊕ B => if D ≤ ((nbrB G lam ∩ Xa a).card : ℝ) then ((nbrB G lam ∩ Xa a).card : ℝ) else 0)
              (fun a _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]) (mem_univ a₀)
            simp only [hD_le, ↓reduceIte] at this; exact this
          linarith only [ha₀R, hle_sum, hD_pos]
      have hsumR : ((d - 6) * X.card : ℝ) ≤ ∑ lam : B, ((Klam lam).card : ℝ) := by
        have h1 : (((d - 6) * X.card : ℕ) : ℝ) ≤ ((∑ lam : B, (Klam lam).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsum_k
        rwa [Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ d), Nat.cast_ofNat, Nat.cast_sum] at h1
      have htot := sum_le_sum fun lam (_ : lam ∈ univ) => hpt lam
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm] at htot
      have heq_a : ∀ a : A ⊕ B,
          ∑ lam : B, (if D ≤ ((nbrB G lam ∩ Xa a).card : ℝ) then ((nbrB G lam ∩ Xa a).card : ℝ) else 0) =
          ((∑ lam ∈ univ.filter (fun lam : B => D ≤ ((nbrB G lam ∩ Xa a).card : ℝ)),
            (nbrB G lam ∩ Xa a).card : ℕ) : ℝ) := fun a => by
        rw [Nat.cast_sum, sum_filter]
      simp_rw [heq_a] at htot
      have hBN := mul_le_mul_of_nonneg_right hBleN (show 0 ≤ 9 * D by linarith only [hD_pos])
      linarith only [hsumR, htot, hBN]
    have hcoeff_le : 9 * K_tail * ((Cr : ℝ) / A₀ + Kh ^ ((2 : ℝ) / 3) / A₀ +
        Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2)) ≤ 1 / 36 := by
      have hA_ge_sqrt : A₀ ^ ((1 : ℝ) / 2) ≤ A₀ := by
        calc A₀ ^ ((1 : ℝ) / 2) ≤ A₀ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hA₀2]) (by norm_num)
          _ = A₀ := Real.rpow_one A₀
      have hAh : 0 < A₀ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hA₀_pos _
      have hS_nn : 0 ≤ S := by
        simp only [S]
        exact mul_nonneg (by linarith only [hK_tail]) (add_nonneg (add_nonneg (Nat.cast_nonneg _)
          (Real.rpow_nonneg hKh_pos.le _)) (Real.rpow_nonneg hKh_pos.le _))
      have hS_le : S ≤ A₀ ^ ((1 : ℝ) / 2) := by
        have hsq : S ^ 2 ≤ A₀ := le_trans (le_max_right _ _) (le_max_right _ _)
        have h1 := Real.rpow_le_rpow (sq_nonneg S) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn] at h1; norm_num at h1; exact h1
      have h1 : (Cr : ℝ) / A₀ ≤ (Cr : ℝ) / A₀ ^ ((1 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hAh hA_ge_sqrt
      have h2 : Kh ^ ((2 : ℝ) / 3) / A₀ ≤ Kh ^ ((2 : ℝ) / 3) / A₀ ^ ((1 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hKh_pos.le _) hAh hA_ge_sqrt
      have hsum3 : 9 * K_tail * ((Cr : ℝ) / A₀ ^ ((1 : ℝ) / 2) +
          Kh ^ ((2 : ℝ) / 3) / A₀ ^ ((1 : ℝ) / 2) +
          Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2)) ≤ 1 / 36 := by
        have heq : 9 * K_tail * ((Cr : ℝ) / A₀ ^ ((1 : ℝ) / 2) +
            Kh ^ ((2 : ℝ) / 3) / A₀ ^ ((1 : ℝ) / 2) +
            Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2)) = S / (36 * A₀ ^ ((1 : ℝ) / 2)) := by
          simp only [S]; ring
        rw [heq, div_le_iff₀ (by linarith only [hAh])]
        linarith only [hS_le]
      linarith only [hsum3, mul_le_mul_of_nonneg_left (show (Cr : ℝ) / A₀ + Kh ^ ((2 : ℝ) / 3) / A₀ +
        Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2) ≤ (Cr : ℝ) / A₀ ^ ((1 : ℝ) / 2) +
        Kh ^ ((2 : ℝ) / 3) / A₀ ^ ((1 : ℝ) / 2) + Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2) by
        linarith only [h1, h2]) (show 0 ≤ 9 * K_tail by linarith only [hK_tail])]
    have ha_bound : ∀ a : A ⊕ B,
        9 * ((∑ lam ∈ univ.filter (fun lam : B => D ≤ ((nbrB G lam ∩ Xa a).card : ℝ)),
          (nbrB G lam ∩ Xa a).card : ℕ) : ℝ) ≤ (1 / 36) * (d : ℝ) * ((Xa a).card : ℝ) := by
      intro a
      set ha : ℝ := ((Xa a).card : ℝ)
      have ha_nn : 0 ≤ ha := Nat.cast_nonneg _
      have ha_hi : ha ≤ Kh * (d : ℝ) ^ ((57 : ℝ) / 23) := hh_le a
      have ht := htail G M_deg (Xa a) D hS3 (fun x => (hA x).2) (fun t => (hB t).2) hD2
      have hp1 : (M_deg : ℝ) * ha / D ≤ (Cr : ℝ) / A₀ * (d : ℝ) * ha := by
        have h1 : (M_deg : ℝ) / D ≤ (Cr : ℝ) / A₀ * (d : ℝ) := by
          have : (M_deg : ℝ) / D = (Cr : ℝ) / A₀ * (d : ℝ) ^ ((8 : ℝ) / 23) := by
            simp only [M_deg, D, Nat.cast_mul]
            rw [show (Cr : ℝ) * (d : ℝ) / (A₀ * (d : ℝ) ^ ((15 : ℝ) / 23)) =
              (Cr : ℝ) / A₀ * ((d : ℝ) / (d : ℝ) ^ ((15 : ℝ) / 23)) by ring]
            congr 1
            calc (d : ℝ) / (d : ℝ) ^ ((15 : ℝ) / 23)
                = (d : ℝ) ^ (1 : ℝ) / (d : ℝ) ^ ((15 : ℝ) / 23) := by rw [Real.rpow_one]
              _ = (d : ℝ) ^ ((1 : ℝ) - 15 / 23) := (Real.rpow_sub hd_pos _ _).symm
              _ = _ := by norm_num
          rw [this]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hA₀_pos.le)
          calc (d : ℝ) ^ ((8 : ℝ) / 23) ≤ (d : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hd1R (by norm_num)
            _ = (d : ℝ) := Real.rpow_one _
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h1 ha_nn
      have hp2 : ha ^ ((5 : ℝ) / 3) / D ≤ Kh ^ ((2 : ℝ) / 3) / A₀ * (d : ℝ) * ha := by
        have hpow : ha ^ ((5 : ℝ) / 3) = ha ^ ((2 : ℝ) / 3) * ha := by
          by_cases h0 : ha = 0
          · rw [h0]; simp
          · have hpos : 0 < ha := lt_of_le_of_ne ha_nn (Ne.symm h0)
            calc ha ^ ((5 : ℝ) / 3) = ha ^ ((2 : ℝ) / 3 + 1) := by norm_num
              _ = ha ^ ((2 : ℝ) / 3) * ha ^ (1 : ℝ) := Real.rpow_add hpos _ _
              _ = _ := by rw [Real.rpow_one]
        have h23 : ha ^ ((2 : ℝ) / 3) / D ≤ Kh ^ ((2 : ℝ) / 3) / A₀ * (d : ℝ) := by
          have hr := Real.rpow_le_rpow ha_nn ha_hi (by norm_num : (0 : ℝ) ≤ 2 / 3)
          rw [Real.mul_rpow hKh_pos.le (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le] at hr
          have heq : Kh ^ ((2 : ℝ) / 3) * (d : ℝ) ^ ((57 : ℝ) / 23 * (2 / 3)) / D =
              Kh ^ ((2 : ℝ) / 3) / A₀ * (d : ℝ) := by
            simp only [D]
            rw [show Kh ^ ((2 : ℝ) / 3) * (d : ℝ) ^ ((57 : ℝ) / 23 * (2 / 3)) / (A₀ * (d : ℝ) ^ ((15 : ℝ) / 23)) =
              Kh ^ ((2 : ℝ) / 3) / A₀ * ((d : ℝ) ^ ((38 : ℝ) / 23) / (d : ℝ) ^ ((15 : ℝ) / 23)) by norm_num; ring,
              ← Real.rpow_sub hd_pos, show (38 : ℝ) / 23 - 15 / 23 = 1 by norm_num, Real.rpow_one]
          rw [← heq]; exact div_le_div_of_nonneg_right hr hD_pos.le
        rw [hpow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h23 ha_nn
      have hp3 : ha ^ ((3 : ℝ) / 2) / D ^ ((1 : ℝ) / 2) ≤ Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2) * (d : ℝ) * ha := by
        have hpow : ha ^ ((3 : ℝ) / 2) = ha ^ ((1 : ℝ) / 2) * ha := by
          by_cases h0 : ha = 0
          · rw [h0]; simp
          · have hpos : 0 < ha := lt_of_le_of_ne ha_nn (Ne.symm h0)
            calc ha ^ ((3 : ℝ) / 2) = ha ^ ((1 : ℝ) / 2 + 1) := by norm_num
              _ = ha ^ ((1 : ℝ) / 2) * ha ^ (1 : ℝ) := Real.rpow_add hpos _ _
              _ = _ := by rw [Real.rpow_one]
        have h12 : ha ^ ((1 : ℝ) / 2) / D ^ ((1 : ℝ) / 2) ≤ Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2) * (d : ℝ) := by
          have hr := Real.rpow_le_rpow ha_nn ha_hi (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [Real.mul_rpow hKh_pos.le (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le] at hr
          have hDsplit : D ^ ((1 : ℝ) / 2) = A₀ ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((15 : ℝ) / 46) := by
            simp only [D]; rw [Real.mul_rpow hA₀_pos.le (Real.rpow_nonneg hd_pos.le _),
              ← Real.rpow_mul hd_pos.le]; norm_num
          have hle1 := div_le_div_of_nonneg_right hr hD_half_pos.le
          rw [hDsplit,
            show Kh ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((57 : ℝ) / 23 * (1 / 2)) /
              (A₀ ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((15 : ℝ) / 46)) =
              Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2) *
              ((d : ℝ) ^ ((57 : ℝ) / 46) / (d : ℝ) ^ ((15 : ℝ) / 46)) by norm_num; ring,
            ← Real.rpow_sub hd_pos] at hle1
          rw [hDsplit]
          refine le_trans hle1 (mul_le_mul_of_nonneg_left ?_
            (div_nonneg (Real.rpow_nonneg hKh_pos.le _) (Real.rpow_nonneg hA₀_pos.le _)))
          calc (d : ℝ) ^ ((57 : ℝ) / 46 - 15 / 46) ≤ (d : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hd1R (by norm_num)
            _ = (d : ℝ) := Real.rpow_one _
        rw [hpow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h12 ha_nn
      have hbr : ((M_deg : ℝ) * ha + ha ^ ((5 : ℝ) / 3)) / D + ha ^ ((3 : ℝ) / 2) / D ^ ((1 : ℝ) / 2) ≤
          ((Cr : ℝ) / A₀ + Kh ^ ((2 : ℝ) / 3) / A₀ + Kh ^ ((1 : ℝ) / 2) / A₀ ^ ((1 : ℝ) / 2)) *
            ((d : ℝ) * ha) := by
        rw [add_div]; linarith only [hp1, hp2, hp3]
      have h9 := mul_le_mul_of_nonneg_left (le_trans ht (mul_le_mul_of_nonneg_left hbr hK_tail.le))
        (by norm_num : (0 : ℝ) ≤ 9)
      have hc := mul_le_mul_of_nonneg_right hcoeff_le (mul_nonneg hd_pos.le ha_nn)
      linarith only [h9, hc]
    have hsum_a : 9 * ∑ a : A ⊕ B,
        ((∑ lam ∈ univ.filter (fun lam : B => D ≤ ((nbrB G lam ∩ Xa a).card : ℝ)),
          (nbrB G lam ∩ Xa a).card : ℕ) : ℝ) ≤ (1 / 4) * (d : ℝ) * (X.card : ℝ) := by
      rw [mul_sum]
      calc _ ≤ ∑ a : A ⊕ B, (1 / 36) * (d : ℝ) * ((Xa a).card : ℝ) := sum_le_sum fun a _ => ha_bound a
        _ = (1 / 36) * (d : ℝ) * ∑ a : A ⊕ B, ((Xa a).card : ℝ) := (mul_sum ..).symm
        _ ≤ (1 / 36) * (d : ℝ) * (9 * (X.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hd_pos.le)
            rw [← Nat.cast_sum]; exact_mod_cast hsum_h
        _ = (1 / 4) * (d : ℝ) * (X.card : ℝ) := by ring
    have hd24R : (24 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd24
    have hhalf : (1 / 2) * (d : ℝ) * (X.card : ℝ) ≤ 9 * N * D := by
      have : (3 / 4) * (d : ℝ) * (X.card : ℝ) ≤ ((d : ℝ) - 6) * (X.card : ℝ) := by
        nlinarith only [hd24R, Nat.cast_nonneg (α := ℝ) X.card]
      linarith only [this, hlam_bound, hsum_a]
    refine le_of_mul_le_mul_left ?_ (show 0 < (1 / 2) * (d : ℝ) by linarith only [hd_pos])
    have hdp : (d : ℝ) * (d : ℝ) ^ (-(8 : ℝ) / 23) = (d : ℝ) ^ ((15 : ℝ) / 23) := by
      calc _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(8 : ℝ) / 23) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ ((1 : ℝ) + -(8 : ℝ) / 23) := (Real.rpow_add hd_pos _ _).symm
        _ = _ := by norm_num
    calc (1 / 2) * (d : ℝ) * (X.card : ℝ) ≤ 9 * N * D := hhalf
      _ = 9 * A₀ * N * ((d : ℝ) * (d : ℝ) ^ (-(8 : ℝ) / 23)) := by simp only [D, hdp]; ring
      _ = _ := by ring
  · have h0 : X.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hXne)
    change (X.card : ℝ) ≤ _
    rw [h0, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by linarith only [hA₀_pos]) (Nat.cast_nonneg _))
      (Real.rpow_nonneg hd_pos.le _)

/-- Joint upper bound `ex(n, {J, K}) = O(n^{94/71})` (Sections 4–6 of `compactness.tex`). -/
theorem ex_pair_JK_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalPair n graphJ graphK : ℝ) ≤ C * (n : ℝ) ^ ((94 : ℝ) / 71) := by
  have hexp : (1 : ℝ) + 23 / 71 = 94 / 71 := by norm_num
  rw [← hexp]
  set Cr := regConst ((23 : ℝ) / 71)
  have hCr : 1 ≤ Cr := regConst_pos _
  obtain ⟨c₂, K_err, D₅, hc₂, hKe, hsec5⟩ := sec5_many_triples Cr hCr
  obtain ⟨K_M, hKM, hsec6⟩ := sec6_fiber_bound Cr hCr
  let C₁ : ℝ := (2 * K_err / c₂) ^ ((23 : ℝ) / 142)
  let C₂ : ℝ := (2 * K_M / c₂) ^ ((23 : ℝ) / 284)
  let C₀ : ℝ := max 1 (max C₁ C₂)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hres := ex_from_reg_K (α := (23 : ℝ) / 71) (by norm_num)
    (fun {_ _ _ _ _ _} Gb => IsHFree graphJ Gb.toSimpleGraph)
    (fun {_} G₀ => IsHFree graphJ G₀)
    (fun {_ _ _} hHG {_ _ _ _ _ _} Gb f hfinj hfmap hJ₀ =>
      ⟨fun φ => hJ₀.false ⟨⟨f ∘ φ, fun {u v} huv => hHG (hfmap _ _ (φ.toHom.map_rel huv))⟩,
        hfinj.comp φ.injective⟩⟩)
    ⟨C₀, hC₀, max 24 D₅, fun A B _ _ _ _ G d hAne hBne hd_ge hS3 hJ hA hB => by
      classical
      obtain ⟨b₀⟩ := hBne
      set N : ℝ := ((Fintype.card A + Fintype.card B : ℕ) : ℝ)
      have hN1 : 1 ≤ N := by
        have := Fintype.card_pos_iff.mpr hAne
        simp only [N]; exact_mod_cast show 1 ≤ Fintype.card A + Fintype.card B by omega
      have hN_pos : 0 < N := by linarith only [hN1]
      have hd24 : 24 ≤ d := le_trans (le_max_left _ _) hd_ge
      have hd5 : D₅ ≤ d := le_trans (le_max_right _ _) hd_ge
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      by_cases hsmall : (d : ℝ) ≤ N ^ ((23 : ℝ) / 71)
      · exact le_trans (by simpa using hsmall)
          (mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.rpow_nonneg hN_pos.le _))
      · have hbig : N ^ ((23 : ℝ) / 71) ≤ (d : ℝ) := le_of_not_ge hsmall
        have h5 := hsec5 G d b₀ hAne hd5 hS3 hA hB hbig
        set L : ℝ := (d : ℝ) ^ ((8 : ℝ) / 23)
        set P₀ : ℝ := (d : ℝ) ^ ((11 : ℝ) / 23)
        have hsurv_le : ((univ.filter (SurvTriple G b₀ L P₀)).card : ℝ) ≤
            K_M * N ^ 3 * (d : ℝ) ^ (-(8 : ℝ) / 23) := by
          have hsum_eq : (univ.filter (SurvTriple G b₀ L P₀)).card =
              ∑ p : A × A, (univ.filter (fun x : A => SurvTriple G b₀ L P₀ (x, p.1, p.2))).card := by
            rw [← card_sigma]
            refine card_bij (fun T _ => ⟨(T.2.1, T.2.2), T.1⟩) ?_ ?_ ?_
            · rintro ⟨x, y, z⟩ hT; exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2⟩⟩
            · rintro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ h
              have hv := congrArg (fun q : Σ _ : A × A, A => (q.2, q.1.1, q.1.2)) h
              exact hv
            · rintro ⟨⟨y, z⟩, x⟩ hq
              exact ⟨(x, y, z), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hq).2).2⟩, rfl⟩
          rw [hsum_eq, Nat.cast_sum]
          have hAleN : (Fintype.card A : ℝ) ^ 2 ≤ N ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by simp only [N]; exact_mod_cast Nat.le_add_right _ _) 2
          calc _ ≤ ∑ _p : A × A, K_M * N * (d : ℝ) ^ (-(8 : ℝ) / 23) :=
                sum_le_sum fun p _ => hsec6 G d b₀ p.1 p.2 hd24 hS3 hJ hA hB
            _ = (Fintype.card A : ℝ) ^ 2 * (K_M * N * (d : ℝ) ^ (-(8 : ℝ) / 23)) := by
                simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sq]
            _ ≤ N ^ 2 * (K_M * N * (d : ℝ) ^ (-(8 : ℝ) / 23)) :=
                mul_le_mul_of_nonneg_right hAleN (mul_nonneg (mul_nonneg hKM.le hN_pos.le) (Real.rpow_nonneg hd_pos.le _))
            _ = K_M * N ^ 3 * (d : ℝ) ^ (-(8 : ℝ) / 23) := by ring
        have hcomb : c₂ * (d : ℝ) ^ 12 / N ≤
            K_err * N * (d : ℝ) ^ ((134 : ℝ) / 23) + K_M * N ^ 3 * (d : ℝ) ^ (-(8 : ℝ) / 23) :=
          le_trans h5 (add_le_add le_rfl hsurv_le)
        by_cases hdom : c₂ * (d : ℝ) ^ 12 / N / 2 ≤ K_err * N * (d : ℝ) ^ ((134 : ℝ) / 23)
        · have hpow : (d : ℝ) ^ ((142 : ℝ) / 23) ≤ (2 * K_err / c₂) * (N ^ (2 : ℝ)) := by
            have h1 : (c₂ / 2) * (d : ℝ) ^ 12 ≤ K_err * N ^ 2 * (d : ℝ) ^ ((134 : ℝ) / 23) := by
              have := (div_le_iff₀ hN_pos).mp (show c₂ * (d : ℝ) ^ 12 / N ≤
                2 * (K_err * N * (d : ℝ) ^ ((134 : ℝ) / 23)) by linarith only [hdom])
              linarith only [this]
            have hfac := mul_pos (show 0 < c₂ / 2 by linarith only [hc₂]) (Real.rpow_pos_of_pos hd_pos ((134 : ℝ) / 23))
            refine le_of_mul_le_mul_left ?_ hfac
            have hdp : (d : ℝ) ^ ((134 : ℝ) / 23) * (d : ℝ) ^ ((142 : ℝ) / 23) = (d : ℝ) ^ 12 := by
              rw [← Real.rpow_add hd_pos, show (134 : ℝ) / 23 + 142 / 23 = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hN2 : N ^ (2 : ℝ) = N ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [hN2]
            calc c₂ / 2 * (d : ℝ) ^ ((134 : ℝ) / 23) * (d : ℝ) ^ ((142 : ℝ) / 23)
                = c₂ / 2 * (d : ℝ) ^ 12 := by rw [mul_assoc, hdp]
              _ ≤ K_err * N ^ 2 * (d : ℝ) ^ ((134 : ℝ) / 23) := h1
              _ = c₂ / 2 * (d : ℝ) ^ ((134 : ℝ) / 23) * (2 * K_err / c₂ * N ^ 2) := by
                  rw [show c₂ / 2 * (d : ℝ) ^ ((134 : ℝ) / 23) * (2 * K_err / c₂ * N ^ 2) =
                    K_err * N ^ 2 * (d : ℝ) ^ ((134 : ℝ) / 23) * (c₂ / c₂) by ring,
                    div_self hc₂.ne', mul_one]
          have hr := rpow_le_of_pow_le hd_pos.le (by norm_num) hpow
          rw [Real.mul_rpow (div_nonneg (by linarith only [hKe]) hc₂.le) (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul hN_pos.le] at hr
          have ha : (142 / 23 : ℝ)⁻¹ = 23 / 142 := by norm_num
          have hb : (2 : ℝ) * (23 / 142) = 23 / 71 := by norm_num
          rw [ha, hb] at hr
          exact le_trans hr (mul_le_mul_of_nonneg_right
            (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg hN_pos.le _))
        · have hdom2 : c₂ * (d : ℝ) ^ 12 / N ≤ 2 * (K_M * N ^ 3 * (d : ℝ) ^ (-(8 : ℝ) / 23)) := by
            linarith only [hcomb, hdom]
          have hpow : (d : ℝ) ^ ((284 : ℝ) / 23) ≤ (2 * K_M / c₂) * (N ^ (4 : ℝ)) := by
            have h1 := (div_le_iff₀ hN_pos).mp hdom2
            have hfac := mul_pos hc₂ (Real.rpow_pos_of_pos hd_pos (-(8 : ℝ) / 23))
            refine le_of_mul_le_mul_left ?_ hfac
            have hdp : (d : ℝ) ^ (-(8 : ℝ) / 23) * (d : ℝ) ^ ((284 : ℝ) / 23) = (d : ℝ) ^ 12 := by
              rw [← Real.rpow_add hd_pos, show -(8 : ℝ) / 23 + 284 / 23 = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hN4 : N ^ (4 : ℝ) = N ^ 4 := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [hN4]
            calc c₂ * (d : ℝ) ^ (-(8 : ℝ) / 23) * (d : ℝ) ^ ((284 : ℝ) / 23)
                = c₂ * (d : ℝ) ^ 12 := by rw [mul_assoc, hdp]
              _ ≤ 2 * (K_M * N ^ 3 * (d : ℝ) ^ (-(8 : ℝ) / 23)) * N := h1
              _ = c₂ * (d : ℝ) ^ (-(8 : ℝ) / 23) * (2 * K_M / c₂ * N ^ 4) := by
                  rw [show c₂ * (d : ℝ) ^ (-(8 : ℝ) / 23) * (2 * K_M / c₂ * N ^ 4) =
                    2 * (K_M * N ^ 3 * (d : ℝ) ^ (-(8 : ℝ) / 23)) * N * (c₂ / c₂) by ring,
                    div_self hc₂.ne', mul_one]
          have hr := rpow_le_of_pow_le hd_pos.le (by norm_num) hpow
          rw [Real.mul_rpow (div_nonneg (by linarith only [hKM]) hc₂.le) (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul hN_pos.le] at hr
          have ha : (284 / 23 : ℝ)⁻¹ = 23 / 284 := by norm_num
          have hb : (4 : ℝ) * (23 / 284) = 23 / 71 := by norm_num
          rw [ha, hb] at hr
          exact le_trans hr (mul_le_mul_of_nonneg_right
            (le_trans (le_max_right _ _) (le_max_right _ _)) (Real.rpow_nonneg hN_pos.le _))⟩
  obtain ⟨C, hC, hbound⟩ := hres
  refine ⟨C, hC, fun n => ?_⟩
  have heq : { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree graphJ G ∧ IsHFree graphK G ∧ G.edgeSet.ncard = m } =
      { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree graphK G ∧ IsHFree graphJ G ∧ G.edgeSet.ncard = m } := by
    ext m; simp [and_left_comm]
  simpa only [extremalPair, heq] using hbound n

end PairUpperProof

end Compactness
