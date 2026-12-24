import Compactness.Defs
import Compactness.Poly
import Compactness.Geom
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Bertrand

/-!
# Thinning the odd symplectic quadrangle

Formalizes Section 9 of `compactness.tex`, establishing the matching joint lower bound
`ex(n, {C_6, K, H_m}) = Ω(n^{9/7})` for every `m ≥ m_0 = 7540^7 + 25` (Theorem 2).
-/

namespace Compactness

open Module

/-! ### 1. Polynomial degree bounds and homogenization (`clearDenom`) -/

section ClearDenom

private lemma totalDegree_sum_le' {σ k ι : Type*} [CommSemiring k]
    (s : Finset ι) (g : ι → MvPolynomial σ k) (d : ℕ)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_prod_le' {σ k ι : Type*} [CommSemiring k]
    (s : Finset ι) (g : ι → MvPolynomial σ k) (b : ι → ℕ)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ b i) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hg a (Finset.mem_insert_self a s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_pow_le' {σ k : Type*} [CommSemiring k]
    (p : MvPolynomial σ k) (n : ℕ) :
    (p ^ n).totalDegree ≤ n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private lemma totalDegree_C_mul_le' {σ k : Type*} [CommSemiring k]
    (c : k) (p : MvPolynomial σ k) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  calc (MvPolynomial.C c * p).totalDegree
      ≤ (MvPolynomial.C c : MvPolynomial σ k).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = p.totalDegree := by simp

private lemma totalDegree_neg_le' {σ k : Type*} [CommRing k]
    (p : MvPolynomial σ k) : (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = MvPolynomial.C (-1 : k) * p := by simp
  rw [h]
  exact totalDegree_C_mul_le' _ _

private lemma totalDegree_sub_le' {σ k : Type*} [CommRing k]
    (p q : MvPolynomial σ k) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left _ (totalDegree_neg_le' q))

private lemma totalDegree_det_le {σ k : Type*} [CommRing k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ k)) (ρ : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ ρ) :
    M.det.totalDegree ≤ n * ρ := by
  rw [Matrix.det_apply]
  refine totalDegree_sum_le' Finset.univ _ (n * ρ) fun τ _ => ?_
  have hprod : (∏ i : Fin n, M (τ i) i).totalDegree ≤ n * ρ := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      totalDegree_prod_le' Finset.univ (fun i => M (τ i) i) (fun _ => ρ) fun i _ => hM (τ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
  · simpa using hprod
  · simpa [Units.smul_def] using (totalDegree_neg_le' _).trans hprod

private lemma totalDegree_adjugate_le {σ k : Type*} [CommRing k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ k)) (ρ : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ ρ) (i j : Fin n) :
    (M.adjugate i j).totalDegree ≤ (n - 1) * ρ := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine totalDegree_sum_le' Finset.univ _ ((n - 1) * ρ) fun τ _ => ?_
  let b : Fin n → ℕ := fun l => if l = τ.symm j then 0 else ρ
  have hfac : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      ((M.updateRow j (Pi.single i 1)) (τ l) l).totalDegree ≤ b l := by
    intro l _
    dsimp only [b]
    by_cases hl : l = τ.symm j
    · subst hl
      simp only [↓reduceIte, Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp
    · have hne : τ l ≠ j := fun h => hl (by rw [← h, Equiv.symm_apply_apply])
      simp only [hl, ↓reduceIte, Matrix.updateRow_ne hne]
      exact hM (τ l) l
  have hsum : ∑ l : Fin n, b l = (n - 1) * ρ := by
    have hsplit := Finset.add_sum_erase Finset.univ b (Finset.mem_univ (τ.symm j))
    have h0 : b (τ.symm j) = 0 := by simp [b]
    have hrest : ∑ l ∈ Finset.univ.erase (τ.symm j), b l = (n - 1) * ρ := by
      rw [Finset.sum_congr rfl (g := fun _ => ρ) (fun l hl => by simp [b, (Finset.mem_erase.mp hl).1])]
      simp [Finset.card_erase_of_mem]
    omega
  have hprod : (∏ l : Fin n, (M.updateRow j (Pi.single i 1)) (τ l) l).totalDegree ≤ (n - 1) * ρ :=
    hsum ▸ totalDegree_prod_le' Finset.univ _ b hfac
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
  · simpa using hprod
  · simpa [Units.smul_def] using (totalDegree_neg_le' _).trans hprod

/-- Homogenized substitution of `num / den` into `F`, cleared by `den ^ d₀`. -/
private noncomputable def clearDenom {r m : ℕ} {k : Type*} [CommRing k] (d₀ : ℕ)
    (F : MvPolynomial (Fin r) k) (num : Fin r → MvPolynomial (Fin m) k)
    (den : MvPolynomial (Fin m) k) : MvPolynomial (Fin m) k :=
  ∑ α ∈ F.support, MvPolynomial.C (F.coeff α) *
    (∏ l : Fin r, num l ^ α l) * den ^ (d₀ - ∑ l : Fin r, α l)

private lemma totalDegree_clearDenom_le {r m : ℕ} {k : Type*} [CommRing k] (d₀ D : ℕ)
    (F : MvPolynomial (Fin r) k) (hF : F.totalDegree ≤ d₀)
    (num : Fin r → MvPolynomial (Fin m) k) (den : MvPolynomial (Fin m) k)
    (hnum : ∀ l, (num l).totalDegree ≤ D) (hden : den.totalDegree ≤ D) :
    (clearDenom d₀ F num den).totalDegree ≤ d₀ * D := by
  refine totalDegree_sum_le' F.support _ (d₀ * D) fun α hα => ?_
  have hα_sum : ∑ l : Fin r, α l ≤ d₀ := by
    have h1 : (α.sum fun _ e => e) ≤ F.totalDegree :=
      Finset.le_sup (f := fun s : Fin r →₀ ℕ => s.sum fun _ e => e) hα
    have h2 : (α.sum fun _ e => e) = ∑ l : Fin r, α l :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    omega
  have hp1 : (∏ l : Fin r, num l ^ α l).totalDegree ≤ (∑ l : Fin r, α l) * D := by
    rw [Finset.sum_mul]
    exact totalDegree_prod_le' Finset.univ _ (fun l => α l * D) fun l _ =>
      (totalDegree_pow_le' _ _).trans (Nat.mul_le_mul_left _ (hnum l))
  have hp2 : (den ^ (d₀ - ∑ l : Fin r, α l)).totalDegree ≤ (d₀ - ∑ l : Fin r, α l) * D :=
    (totalDegree_pow_le' _ _).trans (Nat.mul_le_mul_left _ hden)
  have hp0 : (MvPolynomial.C (F.coeff α) * ∏ l : Fin r, num l ^ α l).totalDegree ≤
      (∑ l : Fin r, α l) * D :=
    (totalDegree_C_mul_le' _ _).trans hp1
  have htot : (∑ l : Fin r, α l) * D + (d₀ - ∑ l : Fin r, α l) * D = d₀ * D := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hα_sum]
  exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hp0 hp2).trans htot.le)

/-- Quotient-rule matrix entry `∂_j (num_l / den)` evaluated at `T`. -/
private noncomputable def ratDiff {r m : ℕ} {k : Type*} [Field k]
    (num : Fin r → MvPolynomial (Fin m) k) (den : MvPolynomial (Fin m) k)
    (T : Fin m → k) (l : Fin r) (j : Fin m) : k :=
  (MvPolynomial.eval T (MvPolynomial.pderiv j (num l)) -
    (MvPolynomial.eval T (num l) / MvPolynomial.eval T den) *
      MvPolynomial.eval T (MvPolynomial.pderiv j den)) / MvPolynomial.eval T den

private lemma pderiv_pow_eval {σ k : Type*} [CommRing k]
    (p : MvPolynomial σ k) (j : σ) (T : σ → k) (n : ℕ) :
    MvPolynomial.eval T (MvPolynomial.pderiv j (p ^ n)) =
      (n : k) * MvPolynomial.eval T p ^ (n - 1) * MvPolynomial.eval T (MvPolynomial.pderiv j p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih, map_pow]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

private lemma eval_pderiv_prod_pow {r m : ℕ} {k : Type*} [Field k]
    (num : Fin r → MvPolynomial (Fin m) k) (den : MvPolynomial (Fin m) k)
    (T : Fin m → k) (hd : MvPolynomial.eval T den ≠ 0) (j : Fin m) (α : Fin r →₀ ℕ) :
    let d := MvPolynomial.eval T den
    let dj := MvPolynomial.eval T (MvPolynomial.pderiv j den)
    let e : Fin r → k := fun l => MvPolynomial.eval T (num l) / d
    ∀ s : Finset (Fin r),
      let ps := ∏ l ∈ s, num l ^ α l
      let ms : MvPolynomial (Fin r) k := ∏ l ∈ s, MvPolynomial.X l ^ α l
      let deg := ∑ l ∈ s, α l
      MvPolynomial.eval T ps = d ^ deg * MvPolynomial.eval e ms ∧
      MvPolynomial.eval T (MvPolynomial.pderiv j ps) =
        d ^ deg * ((∑ l : Fin r, MvPolynomial.eval e (MvPolynomial.pderiv l ms) *
            ratDiff num den T l j) + (deg : k) * (dj / d) * MvPolynomial.eval e ms) := by
  intro d dj e s
  have hd' : d ≠ 0 := hd
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih with ⟨ihv, ihd⟩
    dsimp only at ihv ihd ⊢
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set ps := ∏ l ∈ s, num l ^ α l
    set ms : MvPolynomial (Fin r) k := ∏ l ∈ s, MvPolynomial.X l ^ α l
    set deg := ∑ l ∈ s, α l
    set n := α a
    have hna : MvPolynomial.eval T (num a) = d * e a := by
      simp only [e]; rw [mul_div_cancel₀ _ hd']
    have hv : MvPolynomial.eval T (num a ^ n * ps) =
        d ^ (n + deg) * MvPolynomial.eval e (MvPolynomial.X a ^ n * ms) := by
      rw [map_mul, map_pow, hna, ihv, map_mul, map_pow, MvPolynomial.eval_X, mul_pow, pow_add]
      ring
    refine ⟨hv, ?_⟩
    have hgn : MvPolynomial.eval T (MvPolynomial.pderiv j (num a ^ n)) =
        d ^ n * ((n : k) * e a ^ (n - 1) * ratDiff num den T a j +
          (n : k) * (dj / d) * e a ^ n) := by
      rw [pderiv_pow_eval, hna]
      have hgj : MvPolynomial.eval T (MvPolynomial.pderiv j (num a)) =
          d * ratDiff num den T a j + e a * dj := by
        simp only [ratDiff, e, d, dj]
        rw [mul_div_cancel₀ _ hd, sub_add_cancel]
      rw [hgj]
      cases n with
      | zero => simp
      | succ n' =>
        simp only [Nat.add_sub_cancel, mul_pow, pow_succ, Nat.cast_add, Nat.cast_one]
        have hdd : d * (dj / d) = dj := mul_div_cancel₀ _ hd'
        linear_combination -((n' : k) + 1) * d ^ n' * e a ^ n' * e a * hdd
    have hsum_ms :
        ∑ l : Fin r, MvPolynomial.eval e (MvPolynomial.pderiv l (MvPolynomial.X a ^ n * ms)) *
            ratDiff num den T l j =
        (n : k) * e a ^ (n - 1) * MvPolynomial.eval e ms * ratDiff num den T a j +
          e a ^ n * ∑ l : Fin r, MvPolynomial.eval e (MvPolynomial.pderiv l ms) *
            ratDiff num den T l j := by
      have hterm : ∀ l : Fin r,
          MvPolynomial.eval e (MvPolynomial.pderiv l (MvPolynomial.X a ^ n * ms)) *
              ratDiff num den T l j =
          (if l = a then (n : k) * e a ^ (n - 1) * MvPolynomial.eval e ms * ratDiff num den T a j
            else 0) +
          e a ^ n * (MvPolynomial.eval e (MvPolynomial.pderiv l ms) * ratDiff num den T l j) := by
        intro l
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, pderiv_pow_eval,
          MvPolynomial.pderiv_X, MvPolynomial.eval_X, map_pow, MvPolynomial.eval_X,
          Pi.single_apply, apply_ite (MvPolynomial.eval e), map_one, map_zero]
        by_cases hla : l = a
        · subst hla; simp; ring
        · simp [hla, Ne.symm hla]; ring
      rw [Finset.sum_congr rfl fun l _ => hterm l]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hgn, map_pow, hna, mul_pow,
      ihv, ihd, map_mul, map_pow, MvPolynomial.eval_X, hsum_ms, pow_add, Nat.cast_add]
    ring

private lemma eval_and_pderiv_clearDenom {r m : ℕ} {k : Type*} [Field k] (d₀ : ℕ)
    (F : MvPolynomial (Fin r) k) (hF : F.totalDegree ≤ d₀)
    (num : Fin r → MvPolynomial (Fin m) k) (den : MvPolynomial (Fin m) k)
    (T : Fin m → k) (hd : MvPolynomial.eval T den ≠ 0) :
    let d := MvPolynomial.eval T den
    let e : Fin r → k := fun l => MvPolynomial.eval T (num l) / d
    MvPolynomial.eval T (clearDenom d₀ F num den) = d ^ d₀ * MvPolynomial.eval e F ∧
    (MvPolynomial.eval e F = 0 → ∀ j : Fin m,
      MvPolynomial.eval T (MvPolynomial.pderiv j (clearDenom d₀ F num den)) =
        d ^ d₀ * ∑ l : Fin r, MvPolynomial.eval e (MvPolynomial.pderiv l F) *
          ratDiff num den T l j) := by
  intro d e
  have hmono_eq : ∀ α : Fin r →₀ ℕ,
      MvPolynomial.monomial α (F.coeff α) =
        MvPolynomial.C (F.coeff α) * ∏ l : Fin r, MvPolynomial.X l ^ α l := by
    intro α
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  have hdeg_α : ∀ α ∈ F.support, ∑ l : Fin r, α l ≤ d₀ := by
    intro α hα
    have h1 : (α.sum fun _ c => c) ≤ F.totalDegree :=
      Finset.le_sup (f := fun s : Fin r →₀ ℕ => s.sum fun _ c => c) hα
    have h2 : (α.sum fun _ c => c) = ∑ l : Fin r, α l := Finsupp.sum_fintype _ _ (fun _ => rfl)
    omega
  constructor
  · rw [clearDenom, map_sum]
    conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hprod : MvPolynomial.eval T (∏ l : Fin r, num l ^ α l) =
        d ^ (∑ l : Fin r, α l) * MvPolynomial.eval e (∏ l : Fin r, MvPolynomial.X l ^ α l) := by
      simp only [map_prod, map_pow, MvPolynomial.eval_X, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib, ← mul_pow]
      refine Finset.prod_congr rfl fun l _ => ?_
      congr 1; simp only [e]; rw [mul_div_cancel₀ _ (hd : d ≠ 0)]
    rw [map_mul, map_mul, MvPolynomial.eval_C, map_pow, hprod, hmono_eq α, map_mul,
      MvPolynomial.eval_C]
    have hpow : d ^ (∑ l : Fin r, α l) * d ^ (d₀ - ∑ l : Fin r, α l) = d ^ d₀ := by
      rw [← pow_add, Nat.add_sub_cancel' (hdeg_α α hα)]
    calc F.coeff α * (d ^ (∑ l : Fin r, α l) * MvPolynomial.eval e (∏ l, MvPolynomial.X l ^ α l)) *
          d ^ (d₀ - ∑ l : Fin r, α l)
        = (d ^ (∑ l : Fin r, α l) * d ^ (d₀ - ∑ l : Fin r, α l)) *
            (F.coeff α * MvPolynomial.eval e (∏ l, MvPolynomial.X l ^ α l)) := by ring
      _ = d ^ d₀ * (F.coeff α * MvPolynomial.eval e (∏ l, MvPolynomial.X l ^ α l)) := by rw [hpow]
  · intro he0 j
    set dj := MvPolynomial.eval T (MvPolynomial.pderiv j den)
    have hterm : ∀ α ∈ F.support,
        MvPolynomial.eval T (MvPolynomial.pderiv j
          (MvPolynomial.C (F.coeff α) * (∏ l : Fin r, num l ^ α l) *
            den ^ (d₀ - ∑ l : Fin r, α l))) =
        d ^ d₀ * (∑ l : Fin r, MvPolynomial.eval e
            (MvPolynomial.pderiv l (MvPolynomial.monomial α (F.coeff α))) *
            ratDiff num den T l j) +
        d ^ d₀ * ((d₀ : k) * (dj / d) * MvPolynomial.eval e (MvPolynomial.monomial α (F.coeff α))) := by
      intro α hα
      have ⟨hv, hpd⟩ := eval_pderiv_prod_pow num den T hd j α Finset.univ
      set s := ∑ l : Fin r, α l
      set t := d₀ - s
      have hst : s + t = d₀ := Nat.add_sub_cancel' (hdeg_α α hα)
      have hv' : MvPolynomial.eval T (∏ l : Fin r, num l ^ α l) =
          d ^ s * MvPolynomial.eval e (∏ i, MvPolynomial.X i ^ α i) := hv
      have hpd' : MvPolynomial.eval T (MvPolynomial.pderiv j (∏ l : Fin r, num l ^ α l)) =
          d ^ s * (∑ l : Fin r, MvPolynomial.eval e
              (MvPolynomial.pderiv l (∏ i, MvPolynomial.X i ^ α i)) * ratDiff num den T l j +
            (s : k) * (dj / d) * MvPolynomial.eval e (∏ i, MvPolynomial.X i ^ α i)) := hpd
      have hdt : MvPolynomial.eval T (MvPolynomial.pderiv j (den ^ t)) =
          (t : k) * d ^ t * (dj / d) := by
        rw [pderiv_pow_eval]
        cases t with
        | zero => simp
        | succ t' =>
          have hdd : d * (dj / d) = dj := mul_div_cancel₀ _ (hd : d ≠ 0)
          simp only [Nat.add_sub_cancel, pow_succ]
          change ((t' + 1 : ℕ) : k) * d ^ t' * dj = ((t' + 1 : ℕ) : k) * (d ^ t' * d) * (dj / d)
          linear_combination -((t' + 1 : ℕ) : k) * d ^ t' * hdd
      rw [mul_assoc, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hpd', map_pow, hv', hdt]
      have hpow : d ^ s * d ^ t = d ^ d₀ := by rw [← pow_add, hst]
      have hcast : (s : k) + (t : k) = (d₀ : k) := by rw [← Nat.cast_add, hst]
      have hrhs : ∑ l : Fin r, MvPolynomial.eval e
            (MvPolynomial.pderiv l (MvPolynomial.monomial α (F.coeff α))) *
            ratDiff num den T l j =
          F.coeff α * ∑ l : Fin r, MvPolynomial.eval e
            (MvPolynomial.pderiv l (∏ i, MvPolynomial.X i ^ α i)) * ratDiff num den T l j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hmono_eq α, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, mul_assoc]
      rw [hrhs, hmono_eq α, map_mul, MvPolynomial.eval_C]
      change F.coeff α *
          (d ^ s * (∑ l, MvPolynomial.eval e (MvPolynomial.pderiv l (∏ i, MvPolynomial.X i ^ α i)) *
              ratDiff num den T l j + (s : k) * (dj / d) *
              MvPolynomial.eval e (∏ i, MvPolynomial.X i ^ α i)) * d ^ t +
            d ^ s * MvPolynomial.eval e (∏ i, MvPolynomial.X i ^ α i) *
              ((t : k) * d ^ t * (dj / d))) = _
      linear_combination
        (F.coeff α * ∑ l, MvPolynomial.eval e
          (MvPolynomial.pderiv l (∏ i, MvPolynomial.X i ^ α i)) * ratDiff num den T l j) * hpow +
        (((s : k) + (t : k)) * (dj / d) * (F.coeff α *
          MvPolynomial.eval e (∏ i, MvPolynomial.X i ^ α i))) * hpow +
        (d ^ d₀ * (dj / d) * (F.coeff α *
          MvPolynomial.eval e (∏ i, MvPolynomial.X i ^ α i))) * hcast
    rw [clearDenom, map_sum, map_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hzero : ∑ α ∈ F.support, MvPolynomial.eval e (MvPolynomial.monomial α (F.coeff α)) = 0 := by
      rw [← map_sum, ← F.as_sum, he0]
    rw [hzero, mul_zero, mul_zero, add_zero]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← map_sum, ← F.as_sum]

end ClearDenom

/-! ### 2. `E`-polynomials in a 7-element `k`-basis and Cramer division -/

section EPolyCramer

/-- Coordinates of an `E`-valued polynomial in `7` variables over `k`. -/
private abbrev EPoly (k : Type*) [CommSemiring k] := Fin 7 → MvPolynomial (Fin 7) k

private def EPolyDegLe {k : Type*} [CommSemiring k] (p : EPoly k) (d : ℕ) : Prop :=
  ∀ i : Fin 7, (p i).totalDegree ≤ d

private noncomputable def evalE {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (p : EPoly k) : E :=
  β.equivFun.symm fun i => MvPolynomial.eval T (p i)

private lemma evalE_eq_sum {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (p : EPoly k) :
    evalE β T p = ∑ i : Fin 7, MvPolynomial.eval T (p i) • β i := by
  simp [evalE, Basis.equivFun_symm_apply]

private lemma repr_equivFun_symm {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (v : Fin 7 → k) (i : Fin 7) :
    β.repr (β.equivFun.symm v) i = v i := by
  have h := congrFun (β.equivFun.apply_symm_apply v) i
  exact h

private lemma repr_evalE {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (p : EPoly k) (i : Fin 7) :
    β.repr (evalE β T p) i = MvPolynomial.eval T (p i) :=
  repr_equivFun_symm β _ i

private noncomputable def epolyConst {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (c : E) : EPoly k :=
  fun i => MvPolynomial.C (β.repr c i)

private noncomputable def epolyVar (k : Type*) [CommSemiring k] : EPoly k :=
  fun i => MvPolynomial.X i

private noncomputable def epolyPDeriv {k : Type*} [CommRing k] (j : Fin 7)
    (p : EPoly k) : EPoly k :=
  fun i => MvPolynomial.pderiv j (p i)

private noncomputable def mulMat {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (p : EPoly k) : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 7) k) :=
  ∑ l : Fin 7, p l • (Algebra.leftMulMatrix β (β l)).map MvPolynomial.C

private noncomputable def epolyMul {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (p q : EPoly k) : EPoly k :=
  (mulMat β p).mulVec q

private noncomputable def epolyAffine {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (c₀ c₁ : E) : EPoly k :=
  epolyConst β c₀ + epolyMul β (epolyVar k) (epolyConst β c₁)

private lemma mulMat_deg {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) {p : EPoly k} {d : ℕ} (hp : EPolyDegLe p d) (i j : Fin 7) :
    (mulMat β p i j).totalDegree ≤ d := by
  simp only [mulMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine totalDegree_sum_le' Finset.univ _ d fun l _ => ?_
  rw [mul_comm]
  exact (totalDegree_C_mul_le' _ _).trans (hp l)

private lemma epolyDegLe_const {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (c : E) : EPolyDegLe (epolyConst β c) 0 := fun i => by
  simp [epolyConst]

private lemma epolyDegLe_var {k : Type*} [Field k] : EPolyDegLe (epolyVar k) 1 := fun i => by
  simp [epolyVar, MvPolynomial.totalDegree_X]

private lemma epolyDegLe_add {k : Type*} [CommRing k] {p q : EPoly k} {d : ℕ}
    (hp : EPolyDegLe p d) (hq : EPolyDegLe q d) : EPolyDegLe (p + q) d := fun i =>
  (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

private lemma epolyDegLe_sub {k : Type*} [CommRing k] {p q : EPoly k} {d : ℕ}
    (hp : EPolyDegLe p d) (hq : EPolyDegLe q d) : EPolyDegLe (p - q) d := fun i =>
  (totalDegree_sub_le' _ _).trans (max_le (hp i) (hq i))

private lemma epolyDegLe_mul {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) {p q : EPoly k} {dp dq : ℕ}
    (hp : EPolyDegLe p dp) (hq : EPolyDegLe q dq) :
    EPolyDegLe (epolyMul β p q) (dp + dq) := fun i => by
  simp only [epolyMul, Matrix.mulVec, dotProduct]
  refine totalDegree_sum_le' Finset.univ _ (dp + dq) fun l _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (mulMat_deg β hp i l) (hq l))

private lemma epolyDegLe_affine {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (c₀ c₁ : E) : EPolyDegLe (epolyAffine β c₀ c₁) 1 :=
  epolyDegLe_add (fun i => (epolyDegLe_const β c₀ i).trans (Nat.zero_le 1))
    (by simpa using epolyDegLe_mul β epolyDegLe_var (epolyDegLe_const β c₁))

private lemma mulMat_comm {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (p q : EPoly k) :
    mulMat β p * mulMat β q = mulMat β q * mulMat β p := by
  have hmc : ∀ x y : E,
      (Algebra.leftMulMatrix β x).map (MvPolynomial.C (σ := Fin 7)) *
        (Algebra.leftMulMatrix β y).map (MvPolynomial.C (σ := Fin 7)) =
      (Algebra.leftMulMatrix β (x * y)).map (MvPolynomial.C (σ := Fin 7)) := fun x y => by
    rw [map_mul, Matrix.map_mul]
  simp only [mulMat, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hmc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm (q b) (p a), mul_comm (β a) (β b)]

private lemma epolyMul_const_one {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (p : EPoly k) :
    epolyMul β p (epolyConst β 1) = p := by
  funext i
  simp only [epolyMul, mulMat, epolyConst, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin 7,
      ∑ j : Fin 7, p l * MvPolynomial.C (Algebra.leftMulMatrix β (β l) i j) *
          MvPolynomial.C (β.repr 1 j) =
        p l * (if i = l then 1 else 0) := by
    intro l
    have hl := congrFun (Algebra.leftMulMatrix_mulVec_repr β (β l) 1) i
    simp only [mul_one, Basis.repr_self, Finsupp.single_apply, Matrix.mulVec, dotProduct] at hl
    calc ∑ j : Fin 7, p l * MvPolynomial.C (Algebra.leftMulMatrix β (β l) i j) *
            MvPolynomial.C (β.repr 1 j)
        = p l * MvPolynomial.C (∑ j : Fin 7, Algebra.leftMulMatrix β (β l) i j * β.repr 1 j) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      _ = p l * MvPolynomial.C (if l = i then 1 else 0) := by rw [hl]
      _ = p l * (if i = l then 1 else 0) := by by_cases h : i = l <;> simp [h, eq_comm]
  rw [Finset.sum_congr rfl fun l _ => hinner l]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma map_eval_mulMat {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (p : EPoly k) :
    (mulMat β p).map (MvPolynomial.eval T) = Algebra.leftMulMatrix β (evalE β T p) := by
  ext i j
  rw [evalE_eq_sum, map_sum]
  simp [mulMat, Matrix.sum_apply, map_smul, map_sum]

private lemma evalE_add {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (p q : EPoly k) :
    evalE β T (p + q) = evalE β T p + evalE β T q := by
  apply β.repr.injective; ext i; simp [repr_evalE]

private lemma evalE_sub {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (p q : EPoly k) :
    evalE β T (p - q) = evalE β T p - evalE β T q := by
  apply β.repr.injective; ext i; simp [repr_evalE]

private lemma evalE_smul {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (s : MvPolynomial (Fin 7) k) (p : EPoly k) :
    evalE β T (s • p) = MvPolynomial.eval T s • evalE β T p := by
  apply β.repr.injective; ext i; simp [repr_evalE]

private lemma evalE_const {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (c : E) :
    evalE β T (epolyConst β c) = c := by
  apply β.repr.injective; ext i; simp [repr_evalE, epolyConst]

private lemma evalE_mul {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (p q : EPoly k) :
    evalE β T (epolyMul β p q) = evalE β T p * evalE β T q := by
  apply β.repr.injective
  ext i
  rw [repr_evalE, ← Algebra.leftMulMatrix_mulVec_repr β (evalE β T p) (evalE β T q),
    ← map_eval_mulMat]
  simp [epolyMul, Matrix.mulVec, dotProduct, repr_evalE, map_sum]

private lemma evalE_affine {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (c₀ c₁ : E) :
    evalE β T (epolyAffine β c₀ c₁) = c₀ + β.equivFun.symm T * c₁ := by
  rw [epolyAffine, evalE_add, evalE_const, evalE_mul, evalE_const]
  simp [evalE, epolyVar]

private lemma epolyPDeriv_mul {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (j : Fin 7) (p q : EPoly k) :
    epolyPDeriv j (epolyMul β p q) =
      epolyMul β (epolyPDeriv j p) q + epolyMul β p (epolyPDeriv j q) := by
  funext i
  have h1 : ∀ l : Fin 7, MvPolynomial.pderiv j (mulMat β p i l * q l) =
      MvPolynomial.pderiv j (mulMat β p i l) * q l + mulMat β p i l * MvPolynomial.pderiv j (q l) :=
    fun l => by simp; ring
  have h2 : ∀ l : Fin 7, MvPolynomial.pderiv j (mulMat β p i l) = mulMat β (epolyPDeriv j p) i l := by
    intro l
    simp only [mulMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero, epolyPDeriv]
  change MvPolynomial.pderiv j (∑ l : Fin 7, mulMat β p i l * q l) =
    (∑ l : Fin 7, mulMat β (epolyPDeriv j p) i l * q l) +
      ∑ l : Fin 7, mulMat β p i l * MvPolynomial.pderiv j (q l)
  rw [map_sum, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib]
  exact congrArg (· + ∑ l : Fin 7, mulMat β p i l * MvPolynomial.pderiv j (q l))
    (Finset.sum_congr rfl fun l _ => congrArg (· * q l) (h2 l))

private lemma epolyPDeriv_smul {k : Type*} [CommRing k] (j : Fin 7)
    (s : MvPolynomial (Fin 7) k) (p : EPoly k) :
    epolyPDeriv j (s • p) = MvPolynomial.pderiv j s • p + s • epolyPDeriv j p := by
  funext i
  simp [epolyPDeriv]
  ring

private lemma evalE_epolyPDeriv_affine {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (T : Fin 7 → k) (j : Fin 7) (c₀ c₁ : E) :
    evalE β T (epolyPDeriv j (epolyAffine β c₀ c₁)) = β j * c₁ := by
  have hpd : epolyPDeriv j (epolyAffine β c₀ c₁) =
      epolyMul β (epolyPDeriv j (epolyVar k)) (epolyConst β c₁) := by
    have hadd : epolyPDeriv j (epolyAffine β c₀ c₁) =
        epolyPDeriv j (epolyConst β c₀) +
          epolyPDeriv j (epolyMul β (epolyVar k) (epolyConst β c₁)) := by
      funext i; simp [epolyPDeriv, epolyAffine]
    have hc : ∀ c : E, epolyPDeriv j (epolyConst β c) = 0 := fun c => by
      funext i; simp [epolyPDeriv, epolyConst]
    rw [hadd, hc c₀, zero_add, epolyPDeriv_mul, hc c₁]
    simp [epolyMul]
  rw [hpd, evalE_mul, evalE_const]
  congr 1
  apply β.repr.injective
  ext i
  rw [repr_evalE, Basis.repr_self, Finsupp.single_apply]
  simp [epolyPDeriv, epolyVar, MvPolynomial.pderiv_X, Pi.single_apply,
    apply_ite (MvPolynomial.eval T), eq_comm]

private noncomputable def cramerDen {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (g : EPoly k) : MvPolynomial (Fin 7) k :=
  (mulMat β g).det

private noncomputable def cramerAdj {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (g : EPoly k) : EPoly k :=
  (mulMat β g).adjugate.mulVec (epolyConst β 1)

private lemma cramer_eq {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (f g : EPoly k) :
    epolyMul β g (epolyMul β f (cramerAdj β g)) = cramerDen β g • f := by
  simp only [epolyMul, cramerAdj, cramerDen, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [mulMat_comm β g f, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mulVec]
  exact congrArg (fun x => (mulMat β g).det • x) (epolyMul_const_one β f)

private lemma cramerDen_deg {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) {g : EPoly k} {ρ : ℕ} (hg : EPolyDegLe g ρ) :
    (cramerDen β g).totalDegree ≤ 7 * ρ :=
  totalDegree_det_le (mulMat β g) ρ (mulMat_deg β hg)

private lemma cramerAdj_deg {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) {g : EPoly k} {ρ : ℕ} (hg : EPolyDegLe g ρ) :
    EPolyDegLe (cramerAdj β g) (6 * ρ) := fun i => by
  simp only [cramerAdj, epolyConst, Matrix.mulVec, dotProduct]
  refine totalDegree_sum_le' Finset.univ _ (6 * ρ) fun l _ => ?_
  rw [mul_comm]
  exact (totalDegree_C_mul_le' _ _).trans (totalDegree_adjugate_le (mulMat β g) ρ (mulMat_deg β hg) i l)

private lemma eval_cramerDen_ne_zero {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (g : EPoly k) (T : Fin 7 → k) (hg : evalE β T g ≠ 0) :
    MvPolynomial.eval T (cramerDen β g) ≠ 0 := by
  have hdet : MvPolynomial.eval T (mulMat β g).det =
      ((mulMat β g).map (MvPolynomial.eval T)).det :=
    RingHom.map_det (MvPolynomial.eval T) (mulMat β g)
  rw [cramerDen, hdet, map_eval_mulMat]
  intro h0
  have h1 : (Algebra.leftMulMatrix β (evalE β T g) *
      Algebra.leftMulMatrix β (evalE β T g)⁻¹).det = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hg, map_one, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Directional derivative identity for a cleared affine quotient `g * N = D • f`. -/
private lemma diffQ_zero_of_affine_rel {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (f₀ f₁ g₀ g₁ : E) (N : EPoly k) (D : MvPolynomial (Fin 7) k)
    (hrel : epolyMul β (epolyAffine β g₀ g₁) N = D • epolyAffine β f₀ f₁)
    (T : Fin 7 → k) (hd : MvPolynomial.eval T D ≠ 0)
    (v : Fin 7 → k)
    (hv : ∀ c : Fin 7, ∑ j : Fin 7, ratDiff N D T c j * v j = 0) :
    β.equivFun.symm v * (f₁ * g₀ - g₁ * f₀) = 0 := by
  set d := MvPolynomial.eval T D
  set t := β.equivFun.symm T
  set G := g₀ + t * g₁
  set F := f₀ + t * f₁
  set Nv := evalE β T N
  have hGN : G * Nv = d • F := by
    have h := congrArg (evalE β T) hrel
    rwa [evalE_mul, evalE_smul, evalE_affine, evalE_affine] at h
  let qDeriv : Fin 7 → E := fun j =>
    β.equivFun.symm fun c => ratDiff N D T c j
  have hq : ∀ j : Fin 7, G ^ 2 * qDeriv j = β j * (f₁ * G - g₁ * F) := by
    intro j
    set dj := MvPolynomial.eval T (MvPolynomial.pderiv j D)
    set Nj := evalE β T (epolyPDeriv j N)
    have hpd := congrArg (evalE β T) (congrArg (epolyPDeriv j) hrel)
    rw [epolyPDeriv_mul, epolyPDeriv_smul, evalE_add, evalE_add, evalE_mul, evalE_mul,
      evalE_smul, evalE_smul, evalE_affine, evalE_affine,
      evalE_epolyPDeriv_affine, evalE_epolyPDeriv_affine] at hpd
    have hdq : d • qDeriv j = Nj - (dj / d) • Nv := by
      apply β.repr.injective
      ext c
      simp only [qDeriv, map_smul, map_sub, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, repr_equivFun_symm, repr_evalE, epolyPDeriv, ratDiff, Nv, Nj]
      change d * ((MvPolynomial.eval T (MvPolynomial.pderiv j (N c)) -
          MvPolynomial.eval T (N c) / d * dj) / d) =
        MvPolynomial.eval T (MvPolynomial.pderiv j (N c)) - dj / d * MvPolynomial.eval T (N c)
      rw [mul_div_cancel₀ _ hd]; ring
    have h1 : d • (G * qDeriv j) = d • (β j * f₁) - β j * g₁ * Nv := by
      calc d • (G * qDeriv j)
          = G * (d • qDeriv j) := (mul_smul_comm d G _).symm
        _ = G * Nj - (dj / d) • (G * Nv) := by rw [hdq, mul_sub, mul_smul_comm]
        _ = G * Nj - dj • F := by
              rw [hGN, smul_smul, div_mul_cancel₀ dj hd]
        _ = d • (β j * f₁) - β j * g₁ * Nv := by
              apply sub_eq_of_eq_add
              linear_combination hpd
    have h2 : d • (G ^ 2 * qDeriv j) = d • (β j * (f₁ * G - g₁ * F)) := by
      calc d • (G ^ 2 * qDeriv j)
          = G * (d • (G * qDeriv j)) := by rw [sq, mul_assoc, mul_smul_comm]
        _ = G * (d • (β j * f₁) - β j * g₁ * Nv) := by rw [h1]
        _ = d • (β j * f₁ * G) - d • (β j * g₁ * F) := by
              rw [mul_sub, mul_smul_comm,
                show G * (β j * f₁) = β j * f₁ * G by ring,
                show G * (β j * g₁ * Nv) = β j * g₁ * (G * Nv) by ring, hGN, mul_smul_comm]
        _ = d • (β j * (f₁ * G - g₁ * F)) := by rw [← smul_sub]; congr 1; ring
    exact smul_right_injective E hd h2
  have hsum_zero : ∑ j : Fin 7, v j • qDeriv j = 0 := by
    apply β.repr.injective
    ext c
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, qDeriv,
      repr_equivFun_symm]
    simp_rw [mul_comm (v _) _]
    exact hv c
  have hprod : G ^ 2 * (∑ j : Fin 7, v j • qDeriv j) =
      β.equivFun.symm v * (f₁ * g₀ - g₁ * f₀) := by
    rw [Finset.mul_sum, Basis.equivFun_symm_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, hq j, smul_mul_assoc]
    congr 1
    simp only [G, F]
    ring
  rw [hsum_zero, mul_zero] at hprod
  -- Note: `f₁ * G - g₁ * F = f₁ * g₀ - g₁ * f₀`
  exact hprod.symm

private lemma eq_zero_of_diffQ_affine_indep {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) {n : ℕ} (i₀ : Fin n) (h₀ h₁ : Fin n → E)
    (hind : ∀ c₀ c₁ : E, c₀ • h₀ + c₁ • h₁ = 0 → c₀ = 0 ∧ c₁ = 0)
    (N : Fin n → EPoly k) (D : MvPolynomial (Fin 7) k)
    (hrel : ∀ a : Fin n, epolyMul β (epolyAffine β (h₀ i₀) (h₁ i₀)) (N a) =
      D • epolyAffine β (h₀ a) (h₁ a))
    (T : Fin 7 → k) (hd : MvPolynomial.eval T D ≠ 0)
    (hg : h₀ i₀ + β.equivFun.symm T * h₁ i₀ ≠ 0)
    (v : Fin 7 → k)
    (hv : ∀ a : Fin n, ∀ c : Fin 7, ∑ j : Fin 7, ratDiff (N a) D T c j * v j = 0) :
    v = 0 := by
  by_contra hv0
  have hδ : β.equivFun.symm v ≠ 0 := fun h =>
    hv0 (by rw [← β.equivFun.apply_symm_apply v, h, map_zero])
  have hcomb : (-h₁ i₀) • h₀ + (h₀ i₀) • h₁ = 0 := by
    funext a
    have ha := diffQ_zero_of_affine_rel β (h₀ a) (h₁ a) (h₀ i₀) (h₁ i₀) (N a) D (hrel a) T hd v
      (hv a)
    have hfa := (mul_eq_zero.mp ha).resolve_left hδ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination hfa
  rcases hind (-h₁ i₀) (h₀ i₀) hcomb with ⟨hc0, hc1⟩
  have hh1 : h₁ i₀ = 0 := neg_eq_zero.mp hc0
  exact hg (by rw [hc1, hh1, mul_zero, add_zero])

end EPolyCramer

/-! ### 3. Affine chart of `W(E)`, Plücker coordinates, and `k^{70}` edge encoding -/

section AffineChart

/-- Affine chart points `P(x₁, y₀, y₁) = span {(1, x₁, y₀, y₁)}`. -/
private abbrev ChartPt (E : Type*) := Fin 3 → E

/-- Affine chart lines `L(s₀, s₁, s₂) = span {(1, 0, s₀, s₁), (0, 1, s₁, s₂)}`. -/
private abbrev ChartLine (E : Type*) := Fin 3 → E

private def chartPtVec {E : Type*} [Field E] (P : ChartPt E) : V4 E :=
  ![1, P 0, P 1, P 2]

private def chartLineU {E : Type*} [Field E] (L : ChartLine E) : V4 E :=
  ![1, 0, L 0, L 1]

private def chartLineV {E : Type*} [Field E] (L : ChartLine E) : V4 E :=
  ![0, 1, L 1, L 2]

private def chartAdj {E : Type*} [Field E] (P : ChartPt E) (L : ChartLine E) : Prop :=
  P 1 = L 0 + P 0 * L 1 ∧ P 2 = L 1 + P 0 * L 2

private lemma chartPtVec_ne_zero {E : Type*} [Field E] (P : ChartPt E) : chartPtVec P ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [chartPtVec] at this

private noncomputable def chartPtToSymp {E : Type*} [Field E] (P : ChartPt E) : SympPt E :=
  ⟨Submodule.span E ({chartPtVec P} : Set (V4 E)), finrank_span_singleton (chartPtVec_ne_zero P)⟩

private noncomputable def chartLineToSymp {E : Type*} [Field E] (L : ChartLine E) : SympLine E := by
  refine ⟨Submodule.span E ({chartLineU L, chartLineV L} : Set (V4 E)), ?_, ?_⟩
  · have hlin : LinearIndependent E ![chartLineU L, chartLineV L] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      simp [Fin.sum_univ_two, chartLineU, chartLineV] at h0 h1
      fin_cases i <;> assumption
    have hrg : Set.range ![chartLineU L, chartLineV L] = {chartLineU L, chartLineV L} := by
      ext x; simp [or_comm]
    rw [← hrg, finrank_span_eq_card hlin, Fintype.card_fin]
  · intro u hu v hv
    obtain ⟨a0, a1, rfl⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨b0, b1, rfl⟩ := Submodule.mem_span_pair.mp hv
    simp only [sympForm, chartLineU, chartLineV, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma chartPtToSymp_inj {E : Type*} [Field E] :
    Function.Injective (chartPtToSymp (E := E)) := by
  intro P₁ P₂ h
  have hmem : chartPtVec P₁ ∈ Submodule.span E ({chartPtVec P₂} : Set (V4 E)) := by
    have heq : (chartPtToSymp P₁).1 = (chartPtToSymp P₂).1 := congrArg Subtype.val h
    change chartPtVec P₁ ∈ (chartPtToSymp P₂).1
    rw [← heq]
    exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  have h3 := congrFun hc 3
  simp [chartPtVec] at h0 h1 h2 h3
  ext i; fin_cases i <;> simp_all

private lemma chartLineToSymp_inj {E : Type*} [Field E] :
    Function.Injective (chartLineToSymp (E := E)) := by
  intro L₁ L₂ h
  have heq : (chartLineToSymp L₁).1 = (chartLineToSymp L₂).1 := congrArg Subtype.val h
  obtain ⟨a0, a1, ha⟩ := Submodule.mem_span_pair.mp
    (heq ▸ Submodule.subset_span (Or.inl rfl) : chartLineU L₁ ∈ (chartLineToSymp L₂).1)
  obtain ⟨b0, b1, hb⟩ := Submodule.mem_span_pair.mp
    (heq ▸ Submodule.subset_span (Or.inr rfl) : chartLineV L₁ ∈ (chartLineToSymp L₂).1)
  have ha0 := congrFun ha 0; have ha1 := congrFun ha 1
  have ha2 := congrFun ha 2; have ha3 := congrFun ha 3
  have hb0 := congrFun hb 0; have hb1 := congrFun hb 1; have hb3 := congrFun hb 3
  simp [chartLineU, chartLineV] at ha0 ha1 ha2 ha3 hb0 hb1 hb3
  ext i; fin_cases i <;> simp_all

private lemma chartInc_iff {E : Type*} [Field E] (P : ChartPt E) (L : ChartLine E) :
    (chartPtToSymp P).1 ≤ (chartLineToSymp L).1 ↔ chartAdj P L := by
  constructor
  · intro h
    obtain ⟨a0, a1, ha⟩ := Submodule.mem_span_pair.mp (h (Submodule.subset_span rfl))
    have h0 := congrFun ha 0; have h1 := congrFun ha 1
    have h2 := congrFun ha 2; have h3 := congrFun ha 3
    simp [chartPtVec, chartLineU, chartLineV] at h0 h1 h2 h3
    subst a0; subst a1
    exact ⟨by linear_combination -h2, by linear_combination -h3⟩
  · rintro ⟨h1, h2⟩
    rw [chartPtToSymp, Submodule.span_le]
    rintro _ rfl
    refine Submodule.mem_span_pair.mpr ⟨1, P 0, ?_⟩
    ext i; fin_cases i <;> simp [chartPtVec, chartLineU, chartLineV, h1, h2]

private def pluckerPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def pluckerVec {E : Type*} [CommRing E] (u v : V4 E) : Fin 6 → E :=
  fun a => u (pluckerPairs a).1 * v (pluckerPairs a).2 - u (pluckerPairs a).2 * v (pluckerPairs a).1

private lemma chartPt_coords_of_span {E : Type*} [Field E] {w : V4 E} {P : ChartPt E}
    (h : (chartPtToSymp P).1 = Submodule.span E ({w} : Set (V4 E))) :
    w 0 ≠ 0 ∧ ∀ i : Fin 4, chartPtVec P i = w i / w 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (h ▸ Submodule.subset_span rfl : chartPtVec P ∈ Submodule.span E ({w} : Set (V4 E)))
  have h0 : c * w 0 = 1 := by simpa [chartPtVec] using congrFun hc 0
  have hw0 : w 0 ≠ 0 := right_ne_zero_of_mul_eq_one h0
  have hc_eq : c = (w 0)⁻¹ := eq_inv_of_mul_eq_one_left h0
  refine ⟨hw0, fun i => ?_⟩
  have hi : c * w i = chartPtVec P i := by simpa using congrFun hc i
  rw [← hi, hc_eq, div_eq_inv_mul]

private lemma chartLine_coords_of_span {E : Type*} [Field E] {u v : V4 E} {L : ChartLine E}
    (h : (chartLineToSymp L).1 = Submodule.span E ({u, v} : Set (V4 E))) :
    pluckerVec u v 0 ≠ 0 ∧
      ∀ a : Fin 6, pluckerVec (chartLineU L) (chartLineV L) a =
        pluckerVec u v a / pluckerVec u v 0 := by
  have hmem_coords : ∀ w : V4 E, w ∈ (chartLineToSymp L).1 →
      w 2 = w 0 * L 0 + w 1 * L 1 ∧ w 3 = w 0 * L 1 + w 1 * L 2 := by
    intro w hw
    obtain ⟨c0, c1, hc⟩ := Submodule.mem_span_pair.mp hw
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    have h2 := congrFun hc 2; have h3 := congrFun hc 3
    simp [chartLineU, chartLineV] at h0 h1 h2 h3
    subst c0; subst c1
    exact ⟨h2.symm, h3.symm⟩
  obtain ⟨hu2, hu3⟩ := hmem_coords u (h.symm ▸ Submodule.subset_span (Or.inl rfl))
  obtain ⟨hv2, hv3⟩ := hmem_coords v (h.symm ▸ Submodule.subset_span (Or.inr rfl))
  obtain ⟨a0, a1, ha⟩ := Submodule.mem_span_pair.mp
    (h ▸ Submodule.subset_span (Or.inl rfl) : chartLineU L ∈ Submodule.span E ({u, v} : Set (V4 E)))
  obtain ⟨b0, b1, hb⟩ := Submodule.mem_span_pair.mp
    (h ▸ Submodule.subset_span (Or.inr rfl) : chartLineV L ∈ Submodule.span E ({u, v} : Set (V4 E)))
  have ha0 : a0 * u 0 + a1 * v 0 = 1 := by simpa [chartLineU] using congrFun ha 0
  have ha1 : a0 * u 1 + a1 * v 1 = 0 := by simpa [chartLineU] using congrFun ha 1
  have hb0 : b0 * u 0 + b1 * v 0 = 0 := by simpa [chartLineV] using congrFun hb 0
  have hb1 : b0 * u 1 + b1 * v 1 = 1 := by simpa [chartLineV] using congrFun hb 1
  have hdet : (a0 * b1 - a1 * b0) * pluckerVec u v 0 = 1 := by
    calc (a0 * b1 - a1 * b0) * pluckerVec u v 0
        = (a0 * u 0 + a1 * v 0) * (b0 * u 1 + b1 * v 1) -
          (a0 * u 1 + a1 * v 1) * (b0 * u 0 + b1 * v 0) := by
          simp only [pluckerVec, pluckerPairs, Matrix.cons_val_zero]; ring
      _ = 1 := by rw [ha0, hb1, ha1, hb0]; ring
  have hp0 : pluckerVec u v 0 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  refine ⟨hp0, fun a => ?_⟩
  rw [eq_div_iff hp0]
  fin_cases a <;>
    simp [pluckerVec, pluckerPairs, chartLineU, chartLineV, hu2, hu3, hv2, hv3] <;> ring

private lemma pluckerVec_add_smul {E : Type*} [CommRing E] (u v₀ v₁ : V4 E) (c₀ c₁ : E) :
    pluckerVec u (c₀ • v₀ + c₁ • v₁) = c₀ • pluckerVec u v₀ + c₁ • pluckerVec u v₁ := by
  funext a; simp only [pluckerVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma pluckerVec_eq_zero_imp_smul {E : Type*} [Field E] {u w : V4 E}
    (hu : u ≠ 0) (hp : pluckerVec u w = 0) : ∃ γ : E, w = γ • u := by
  have hex : ∃ i₀ : Fin 4, u i₀ ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨i₀, hi₀⟩ := hex
  have h01 : u 0 * w 1 - u 1 * w 0 = 0 := by simpa [pluckerVec, pluckerPairs] using congrFun hp 0
  have h02 : u 0 * w 2 - u 2 * w 0 = 0 := by simpa [pluckerVec, pluckerPairs] using congrFun hp 1
  have h03 : u 0 * w 3 - u 3 * w 0 = 0 := by simpa [pluckerVec, pluckerPairs] using congrFun hp 2
  have h12 : u 1 * w 2 - u 2 * w 1 = 0 := by simpa [pluckerVec, pluckerPairs] using congrFun hp 3
  have h13 : u 1 * w 3 - u 3 * w 1 = 0 := by simpa [pluckerVec, pluckerPairs] using congrFun hp 4
  have h23 : u 2 * w 3 - u 3 * w 2 = 0 := by simpa [pluckerVec, pluckerPairs] using congrFun hp 5
  have hall : ∀ i j : Fin 4, u i * w j - u j * w i = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | ring
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | linear_combination -h01 | linear_combination -h02 | linear_combination -h03
      | linear_combination -h12 | linear_combination -h13 | linear_combination -h23
  refine ⟨w i₀ / u i₀, ?_⟩
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := hall i₀ j
  field_simp
  linear_combination h

private abbrev ChartEdge (E : Type*) [Field E] :=
  { e : ChartPt E × ChartLine E // chartAdj e.1 e.2 }

private lemma card_chartPt_on_line {E : Type*} [Field E] [Fintype E] (L : ChartLine E)
    [Fintype { P : ChartPt E // chartAdj P L }] :
    Fintype.card { P : ChartPt E // chartAdj P L } = Fintype.card E := by
  let e : E ≃ { P : ChartPt E // chartAdj P L } :=
    { toFun := fun x => ⟨![x, L 0 + x * L 1, L 1 + x * L 2], by simp [chartAdj]⟩
      invFun := fun P => P.1 0
      left_inv := fun _ => rfl
      right_inv := fun ⟨P, h1, h2⟩ => by
        apply Subtype.ext; ext i; fin_cases i <;> simp [h1, h2] }
  exact (Fintype.card_congr e).symm

private lemma card_chartLine_on_pt {E : Type*} [Field E] [Fintype E] (P : ChartPt E)
    [Fintype { L : ChartLine E // chartAdj P L }] :
    Fintype.card { L : ChartLine E // chartAdj P L } = Fintype.card E := by
  let e : E ≃ { L : ChartLine E // chartAdj P L } :=
    { toFun := fun s2 =>
        ⟨![P 1 - P 0 * (P 2 - P 0 * s2), P 2 - P 0 * s2, s2], by simp [chartAdj]⟩
      invFun := fun L => L.1 2
      left_inv := fun _ => rfl
      right_inv := fun ⟨L, h1, h2⟩ => by
        apply Subtype.ext; ext i; fin_cases i <;> simp [h1, h2] }
  exact (Fintype.card_congr e).symm

private lemma card_chartEdge {E : Type*} [Field E] [Fintype E] [Fintype (ChartEdge E)] :
    Fintype.card (ChartEdge E) = Fintype.card E ^ 4 := by
  let e : E × ChartLine E ≃ ChartEdge E :=
    { toFun := fun ⟨x, L⟩ => ⟨(![x, L 0 + x * L 1, L 1 + x * L 2], L), by simp [chartAdj]⟩
      invFun := fun p => (p.1.1 0, p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨P, L⟩, h1, h2⟩ => by
        dsimp only at h1 h2
        apply Subtype.ext; apply Prod.ext
        · ext i; fin_cases i <;> simp [h1, h2]
        · rfl }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

private def edgeIdx : (Fin 4 ⊕ Fin 6) × Fin 7 ≃ Fin 70 :=
  (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private def encodeE {E : Type*} [Field E] (P : ChartPt E) (L : ChartLine E) : Fin 4 ⊕ Fin 6 → E :=
  Sum.elim (chartPtVec P) (pluckerVec (chartLineU L) (chartLineV L))

private noncomputable def encodeK {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (P : ChartPt E) (L : ChartLine E) : Fin 70 → k :=
  fun idx => β.repr (encodeE P L (edgeIdx.symm idx).1) (edgeIdx.symm idx).2

private lemma encodeK_injective {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) :
    Function.Injective (fun p : ChartPt E × ChartLine E => encodeK β p.1 p.2) := by
  rintro ⟨P₁, L₁⟩ ⟨P₂, L₂⟩ h
  have hE : encodeE P₁ L₁ = encodeE P₂ L₂ := by
    funext s
    apply β.repr.injective
    ext c
    have hc := congrFun h (edgeIdx (s, c))
    simpa [encodeK] using hc
  apply Prod.ext
  · ext i
    fin_cases i
    · simpa [encodeE, chartPtVec] using congrFun hE (Sum.inl 1)
    · simpa [encodeE, chartPtVec] using congrFun hE (Sum.inl 2)
    · simpa [encodeE, chartPtVec] using congrFun hE (Sum.inl 3)
  · ext i
    fin_cases i
    · have := congrFun hE (Sum.inr 3)
      simp [encodeE, pluckerVec, pluckerPairs, chartLineU, chartLineV] at this
      exact this
    · simpa [encodeE, pluckerVec, pluckerPairs, chartLineU, chartLineV] using congrFun hE (Sum.inr 1)
    · simpa [encodeE, pluckerVec, pluckerPairs, chartLineU, chartLineV] using congrFun hE (Sum.inr 2)

/-- A rational map `k^7 ⇢ k^{70}` with common denominator and all `k`-degrees `≤ 21`. -/
private structure RatMap70 (k : Type*) [CommRing k] where
  num : Fin 70 → MvPolynomial (Fin 7) k
  den : MvPolynomial (Fin 7) k
  hnum : ∀ l : Fin 70, (num l).totalDegree ≤ 21
  hden : den.totalDegree ≤ 21

private noncomputable def combinePtLineRat {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E)
    (pPoly : Fin 4 → EPoly k) (hp : ∀ i, EPolyDegLe (pPoly i) 1)
    (mPoly : Fin 6 → EPoly k) (hm : ∀ a, EPolyDegLe (mPoly a) 2) : RatMap70 k :=
  let dP := cramerDen β (pPoly 0)
  let adjP := cramerAdj β (pPoly 0)
  let dL := cramerDen β (mPoly 0)
  let adjL := cramerAdj β (mPoly 0)
  let numE : Fin 4 ⊕ Fin 6 → EPoly k :=
    Sum.elim (fun i => dL • epolyMul β (pPoly i) adjP)
      (fun a => dP • epolyMul β (mPoly a) adjL)
  { num := fun idx => numE (edgeIdx.symm idx).1 (edgeIdx.symm idx).2
    den := dP * dL
    hnum := fun idx => by
      have hdP : dP.totalDegree ≤ 7 := cramerDen_deg β (hp 0)
      have haP : EPolyDegLe adjP 6 := cramerAdj_deg β (hp 0)
      have hdL : dL.totalDegree ≤ 14 := cramerDen_deg β (hm 0)
      have haL : EPolyDegLe adjL 12 := cramerAdj_deg β (hm 0)
      rcases hs : (edgeIdx.symm idx).1 with i | a <;> simp only [numE, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul]
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add hdL (epolyDegLe_mul β (hp i) haP _))
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add hdP (epolyDegLe_mul β (hm a) haL _))
    hden := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (cramerDen_deg β (hp 0)) (cramerDen_deg β (hm 0))) }

private lemma combinePtLineRat_eval {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E)
    (pPoly : Fin 4 → EPoly k) (hp : ∀ i, EPolyDegLe (pPoly i) 1)
    (mPoly : Fin 6 → EPoly k) (hm : ∀ a, EPolyDegLe (mPoly a) 2)
    (T : Fin 7 → k) (P : ChartPt E) (L : ChartLine E)
    {w u v : V4 E}
    (hw_poly : ∀ i, evalE β T (pPoly i) = w i)
    (hm_poly : ∀ a, evalE β T (mPoly a) = pluckerVec u v a)
    (hP : (chartPtToSymp P).1 = Submodule.span E ({w} : Set (V4 E)))
    (hL : (chartLineToSymp L).1 = Submodule.span E ({u, v} : Set (V4 E))) :
    let R := combinePtLineRat β pPoly hp mPoly hm
    MvPolynomial.eval T R.den ≠ 0 ∧
      ∀ idx : Fin 70, MvPolynomial.eval T (R.num idx) / MvPolynomial.eval T R.den =
        encodeK β P L idx := by
  intro R
  obtain ⟨hw0, hw_div⟩ := chartPt_coords_of_span hP
  obtain ⟨hm0, hm_div⟩ := chartLine_coords_of_span hL
  have hdP0 : MvPolynomial.eval T (cramerDen β (pPoly 0)) ≠ 0 :=
    eval_cramerDen_ne_zero β (pPoly 0) T (by rwa [hw_poly 0])
  have hdL0 : MvPolynomial.eval T (cramerDen β (mPoly 0)) ≠ 0 :=
    eval_cramerDen_ne_zero β (mPoly 0) T (by rwa [hm_poly 0])
  have hden0 : MvPolynomial.eval T R.den ≠ 0 := by
    simp only [R, combinePtLineRat, map_mul]
    exact mul_ne_zero hdP0 hdL0
  refine ⟨hden0, fun idx => ?_⟩
  have hE_eq : ∀ s : Fin 4 ⊕ Fin 6, ∀ c : Fin 7,
      MvPolynomial.eval T (R.num (edgeIdx (s, c))) / MvPolynomial.eval T R.den =
        β.repr (encodeE P L s) c := by
    intro s c
    rcases s with i | a
    · have hcr := congrArg (evalE β T) (cramer_eq β (pPoly i) (pPoly 0))
      rw [evalE_mul, evalE_smul, hw_poly 0, hw_poly i] at hcr
      have hvec : (MvPolynomial.eval T (cramerDen β (pPoly 0)))⁻¹ •
          evalE β T (epolyMul β (pPoly i) (cramerAdj β (pPoly 0))) = w i / w 0 := by
        apply mul_left_cancel₀ hw0
        rw [mul_smul_comm, hcr, inv_smul_smul₀ hdP0, mul_div_cancel₀ _ hw0]
      have hc := congrArg (fun x : E => β.repr x c) hvec
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_evalE] at hc
      simp only [R, combinePtLineRat, Equiv.symm_apply_apply, Sum.elim_inl, Pi.smul_apply,
        smul_eq_mul, map_mul, encodeE, hw_div i]
      rw [← hc]
      field_simp
    · have hcr := congrArg (evalE β T) (cramer_eq β (mPoly a) (mPoly 0))
      rw [evalE_mul, evalE_smul, hm_poly 0, hm_poly a] at hcr
      have hvec : (MvPolynomial.eval T (cramerDen β (mPoly 0)))⁻¹ •
          evalE β T (epolyMul β (mPoly a) (cramerAdj β (mPoly 0))) =
            pluckerVec u v a / pluckerVec u v 0 := by
        apply mul_left_cancel₀ hm0
        rw [mul_smul_comm, hcr, inv_smul_smul₀ hdL0, mul_div_cancel₀ _ hm0]
      have hc := congrArg (fun x : E => β.repr x c) hvec
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_evalE] at hc
      simp only [R, combinePtLineRat, Equiv.symm_apply_apply, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul, map_mul, encodeE, hm_div a]
      rw [← hc]
      field_simp
  simpa [encodeK] using hE_eq (edgeIdx.symm idx).1 (edgeIdx.symm idx).2

private lemma epolyMul_smul_right {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (p : EPoly k) (s : MvPolynomial (Fin 7) k) (q : EPoly k) :
    epolyMul β p (s • q) = s • epolyMul β p q :=
  Matrix.mulVec_smul (mulMat β p) s q

private lemma combinePtLineRat_diff_inj_pt {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (h₀ h₁ : V4 E)
    (hind : ∀ c₀ c₁ : E, c₀ • h₀ + c₁ • h₁ = 0 → c₀ = 0 ∧ c₁ = 0)
    (mPoly : Fin 6 → EPoly k) (hm : ∀ a, EPolyDegLe (mPoly a) 2)
    (T : Fin 7 → k)
    (hg : h₀ 0 + β.equivFun.symm T * h₁ 0 ≠ 0)
    (hd : MvPolynomial.eval T (combinePtLineRat β (fun i => epolyAffine β (h₀ i) (h₁ i))
      (fun _ => epolyDegLe_affine β _ _) mPoly hm).den ≠ 0) :
    Function.Injective (Matrix.of (ratDiff
      (combinePtLineRat β (fun i => epolyAffine β (h₀ i) (h₁ i))
        (fun _ => epolyDegLe_affine β _ _) mPoly hm).num
      (combinePtLineRat β (fun i => epolyAffine β (h₀ i) (h₁ i))
        (fun _ => epolyDegLe_affine β _ _) mPoly hm).den T)).mulVecLin := by
  let pPoly := fun i => epolyAffine β (h₀ i) (h₁ i)
  let hp := fun i => epolyDegLe_affine β (h₀ i) (h₁ i)
  let R := combinePtLineRat β pPoly hp mPoly hm
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  let N : Fin 4 → EPoly k := fun i => cramerDen β (mPoly 0) • epolyMul β (pPoly i) (cramerAdj β (pPoly 0))
  refine eq_zero_of_diffQ_affine_indep β (0 : Fin 4) h₀ h₁ hind N R.den ?_ T hd hg v ?_
  · intro i
    change epolyMul β (pPoly 0) (cramerDen β (mPoly 0) • epolyMul β (pPoly i) (cramerAdj β (pPoly 0))) =
      (cramerDen β (pPoly 0) * cramerDen β (mPoly 0)) • pPoly i
    rw [epolyMul_smul_right, cramer_eq, smul_smul, mul_comm]
  · intro i c
    have hic := congrFun hv (edgeIdx (Sum.inl i, c))
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hic
    convert hic using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply, ratDiff, R, combinePtLineRat, Equiv.symm_apply_apply,
      Sum.elim_inl, N, pPoly]

private lemma combinePtLineRat_diff_inj_line {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E)
    (pPoly : Fin 4 → EPoly k) (hp : ∀ i, EPolyDegLe (pPoly i) 1)
    (m₀ m₁ : Fin 6 → E)
    (hm : ∀ a, EPolyDegLe (epolyAffine β (m₀ a) (m₁ a)) 2)
    (hind : ∀ c₀ c₁ : E, c₀ • m₀ + c₁ • m₁ = 0 → c₀ = 0 ∧ c₁ = 0)
    (T : Fin 7 → k)
    (hg : m₀ 0 + β.equivFun.symm T * m₁ 0 ≠ 0)
    (hd : MvPolynomial.eval T (combinePtLineRat β pPoly hp
      (fun a => epolyAffine β (m₀ a) (m₁ a)) hm).den ≠ 0) :
    Function.Injective (Matrix.of (ratDiff
      (combinePtLineRat β pPoly hp (fun a => epolyAffine β (m₀ a) (m₁ a)) hm).num
      (combinePtLineRat β pPoly hp (fun a => epolyAffine β (m₀ a) (m₁ a)) hm).den T)).mulVecLin := by
  let mPoly := fun a => epolyAffine β (m₀ a) (m₁ a)
  let R := combinePtLineRat β pPoly hp mPoly hm
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  let N : Fin 6 → EPoly k := fun a => cramerDen β (pPoly 0) • epolyMul β (mPoly a) (cramerAdj β (mPoly 0))
  refine eq_zero_of_diffQ_affine_indep β (0 : Fin 6) m₀ m₁ hind N R.den ?_ T hd hg v ?_
  · intro a
    change epolyMul β (mPoly 0) (cramerDen β (pPoly 0) • epolyMul β (mPoly a) (cramerAdj β (mPoly 0))) =
      (cramerDen β (pPoly 0) * cramerDen β (mPoly 0)) • mPoly a
    rw [epolyMul_smul_right, cramer_eq, smul_smul]
  · intro a c
    have hac := congrFun hv (edgeIdx (Sum.inr a, c))
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hac
    convert hac using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply, ratDiff, R, combinePtLineRat, Equiv.symm_apply_apply,
      Sum.elim_inr, N, mPoly]

end AffineChart

/-! ### 4. Cores, petals, the 7 edge maps, and 180-edge distinctness -/

section CoresAndPetals

/-- A valid line-oriented 5-edge core inside the affine chart of `W(E)`. -/
private structure ValidCore (E : Type*) [Field E] where
  y : ChartLine E
  z : ChartLine E
  u : ChartLine E
  lam : ChartPt E
  pUY : ChartPt E
  pUZ : ChartPt E
  hyz : y ≠ z
  huy : u ≠ y
  huz : u ≠ z
  hpne : pUY ≠ pUZ
  hlamY : lam ≠ pUY
  hlamZ : lam ≠ pUZ
  adj_pUY_u : chartAdj pUY u
  adj_pUY_y : chartAdj pUY y
  adj_pUZ_u : chartAdj pUZ u
  adj_pUZ_z : chartAdj pUZ z
  adj_lam_u : chartAdj lam u

private lemma ValidCore.ext' {E : Type*} [Field E] {C₁ C₂ : ValidCore E}
    (hy : C₁.y = C₂.y) (hz : C₁.z = C₂.z) (hu : C₁.u = C₂.u)
    (hlam : C₁.lam = C₂.lam) (hpUY : C₁.pUY = C₂.pUY) (hpUZ : C₁.pUZ = C₂.pUZ) :
    C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hy hz hu hlam hpUY hpUZ
  subst hy; subst hz; subst hu; subst hlam; subst hpUY; subst hpUZ; rfl

private lemma card_validCore_le {E : Type*} [Field E] [Fintype E] [Fintype (ValidCore E)] :
    Fintype.card (ValidCore E) ≤ Fintype.card E ^ 8 := by
  classical
  let T := Σ u : ChartLine E,
    (Σ pUY : { p : ChartPt E // chartAdj p u }, { y : ChartLine E // chartAdj pUY.1 y }) ×
    (Σ pUZ : { p : ChartPt E // chartAdj p u }, { z : ChartLine E // chartAdj pUZ.1 z }) ×
    { lam : ChartPt E // chartAdj lam u }
  let f : ValidCore E → T := fun C =>
    ⟨C.u, ⟨⟨C.pUY, C.adj_pUY_u⟩, ⟨C.y, C.adj_pUY_y⟩⟩,
      ⟨⟨C.pUZ, C.adj_pUZ_u⟩, ⟨C.z, C.adj_pUZ_z⟩⟩, ⟨C.lam, C.adj_lam_u⟩⟩
  have hf : Function.Injective f := by
    intro C₁ C₂ h
    cases C₁; cases C₂
    simp only [f] at h
    cases h
    rfl
  have hT : Fintype.card T = Fintype.card E ^ 8 := by
    simp only [T, Fintype.card_sigma, Fintype.card_prod, card_chartPt_on_line,
      card_chartLine_on_pt, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_fin]
    ring
  exact (Fintype.card_le_of_injective f hf).trans hT.le

private def ValidCore.coreEdge0 {E : Type*} [Field E] (C : ValidCore E) : ChartEdge E :=
  ⟨(C.pUY, C.u), C.adj_pUY_u⟩

private def ValidCore.coreEdges {E : Type*} [Field E] (C : ValidCore E) :
    Fin 5 → ChartPt E × ChartLine E :=
  ![(C.pUY, C.u), (C.pUY, C.y), (C.pUZ, C.u), (C.pUZ, C.z), (C.lam, C.u)]

private lemma ValidCore.coreEdges_adj {E : Type*} [Field E] (C : ValidCore E) (i : Fin 5) :
    chartAdj (C.coreEdges i).1 (C.coreEdges i).2 := by
  fin_cases i
  · exact C.adj_pUY_u
  · exact C.adj_pUY_y
  · exact C.adj_pUZ_u
  · exact C.adj_pUZ_z
  · exact C.adj_lam_u

private lemma ValidCore.exists_basis {E : Type*} [Field E] (C : ValidCore E) :
    ∃ (B : SympBasis E) (κ : E), κ ≠ 0 ∧
      (chartLineToSymp C.y).1 = Submodule.span E ({B.e1, B.e2} : Set (V4 E)) ∧
      (chartLineToSymp C.z).1 = Submodule.span E ({B.f1, B.f2} : Set (V4 E)) ∧
      (chartLineToSymp C.u).1 = Submodule.span E ({B.e2, B.f1} : Set (V4 E)) ∧
      (chartPtToSymp C.lam).1 = Submodule.span E ({B.e2 + κ • B.f1} : Set (V4 E)) ∧
      (chartPtToSymp C.pUY).1 = Submodule.span E ({B.e2} : Set (V4 E)) ∧
      (chartPtToSymp C.pUZ).1 = Submodule.span E ({B.f1} : Set (V4 E)) := by
  have hdisj := sympLine_disjoint_of_transversal
    (chartLineToSymp_inj.ne C.hyz) (chartLineToSymp_inj.ne C.huy) (chartLineToSymp_inj.ne C.huz)
    ((chartInc_iff _ _).mpr C.adj_pUY_u) ((chartInc_iff _ _).mpr C.adj_pUY_y)
    ((chartInc_iff _ _).mpr C.adj_pUZ_u) ((chartInc_iff _ _).mpr C.adj_pUZ_z)
    (chartPtToSymp_inj.ne C.hpne)
  exact exists_core_symp_basis hdisj
    ((chartInc_iff _ _).mpr C.adj_pUY_u) ((chartInc_iff _ _).mpr C.adj_pUY_y)
    ((chartInc_iff _ _).mpr C.adj_pUZ_u) ((chartInc_iff _ _).mpr C.adj_pUZ_z)
    ((chartInc_iff _ _).mpr C.adj_lam_u)
    (chartPtToSymp_inj.ne C.hlamY) (chartPtToSymp_inj.ne C.hlamZ)

private noncomputable def ValidCore.basis {E : Type*} [Field E] (C : ValidCore E) : SympBasis E :=
  C.exists_basis.choose

private noncomputable def ValidCore.kappa {E : Type*} [Field E] (C : ValidCore E) : E :=
  C.exists_basis.choose_spec.choose

private lemma ValidCore.kappa_ne {E : Type*} [Field E] (C : ValidCore E) : C.kappa ≠ 0 :=
  C.exists_basis.choose_spec.choose_spec.1

private lemma ValidCore.hy_sp {E : Type*} [Field E] (C : ValidCore E) :
    (chartLineToSymp C.y).1 = Submodule.span E ({C.basis.e1, C.basis.e2} : Set (V4 E)) :=
  C.exists_basis.choose_spec.choose_spec.2.1

private lemma ValidCore.hz_sp {E : Type*} [Field E] (C : ValidCore E) :
    (chartLineToSymp C.z).1 = Submodule.span E ({C.basis.f1, C.basis.f2} : Set (V4 E)) :=
  C.exists_basis.choose_spec.choose_spec.2.2.1

private lemma ValidCore.hu_sp {E : Type*} [Field E] (C : ValidCore E) :
    (chartLineToSymp C.u).1 = Submodule.span E ({C.basis.e2, C.basis.f1} : Set (V4 E)) :=
  C.exists_basis.choose_spec.choose_spec.2.2.2.1

private lemma ValidCore.hlam_sp {E : Type*} [Field E] (C : ValidCore E) :
    (chartPtToSymp C.lam).1 =
      Submodule.span E ({C.basis.e2 + C.kappa • C.basis.f1} : Set (V4 E)) :=
  C.exists_basis.choose_spec.choose_spec.2.2.2.2.1

private lemma ValidCore.hpUY_sp {E : Type*} [Field E] (C : ValidCore E) :
    (chartPtToSymp C.pUY).1 = Submodule.span E ({C.basis.e2} : Set (V4 E)) :=
  C.exists_basis.choose_spec.choose_spec.2.2.2.2.2.1

private lemma ValidCore.hpUZ_sp {E : Type*} [Field E] (C : ValidCore E) :
    (chartPtToSymp C.pUZ).1 = Submodule.span E ({C.basis.f1} : Set (V4 E)) :=
  C.exists_basis.choose_spec.choose_spec.2.2.2.2.2.2

/-- A chart petal extending `C` at parameter `t`. -/
private structure ValidPetal {E : Type*} [Field E] (C : ValidCore E) (t : E) where
  aPt : ChartPt E
  bPt : ChartPt E
  cPt : ChartPt E
  vLn : ChartLine E
  xLn : ChartLine E
  ha : (chartPtToSymp aPt).1 = Submodule.span E ({C.basis.e1 + t • C.basis.e2} : Set (V4 E))
  hb : (chartPtToSymp bPt).1 = Submodule.span E ({C.basis.f2 - t • C.basis.f1} : Set (V4 E))
  hv : (chartLineToSymp vLn).1 =
    Submodule.span E ({C.basis.e1 + t • C.basis.e2, C.basis.f2 - t • C.basis.f1} : Set (V4 E))
  hc : (chartPtToSymp cPt).1 =
    Submodule.span E
      ({(C.basis.e1 + t • C.basis.e2) + C.kappa • (C.basis.f2 - t • C.basis.f1)} : Set (V4 E))
  hx : (chartLineToSymp xLn).1 =
    Submodule.span E
      ({C.basis.e2 + C.kappa • C.basis.f1,
        (C.basis.e1 + t • C.basis.e2) + C.kappa • (C.basis.f2 - t • C.basis.f1)} : Set (V4 E))

private def ValidPetal.edges {E : Type*} [Field E] {C : ValidCore E} {t : E}
    (P : ValidPetal C t) : Fin 7 → ChartPt E × ChartLine E :=
  ![(P.aPt, C.y), (P.aPt, P.vLn), (P.bPt, C.z), (P.bPt, P.vLn),
    (P.cPt, P.vLn), (P.cPt, P.xLn), (C.lam, P.xLn)]

private lemma span_sing_ne_of_combo {E : Type*} [Field E] (B : SympBasis E)
    {a1 a2 b1 b2 a1' a2' b1' b2' : E}
    (h : ∀ r : E, ¬ (r * a1 = a1' ∧ r * a2 = a2' ∧ r * b1 = b1' ∧ r * b2 = b2')) :
    Submodule.span E ({B.combo a1 a2 b1 b2} : Set (V4 E)) ≠
      Submodule.span E ({B.combo a1' a2' b1' b2'} : Set (V4 E)) := by
  intro heq
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (by rw [heq]; exact Submodule.subset_span rfl)
  have h1 : r • B.combo a1 a2 b1 b2 = B.combo (r * a1) (r * a2) (r * b1) (r * b2) := by
    simp only [SympBasis.combo]; module
  rw [h1, B.combo_inj] at hr
  exact h r hr

private lemma span_pair_ne_of_combo {E : Type*} [Field E] (B : SympBasis E)
    {w₁ w₂ u v : V4 E} {a1 a2 b1 b2 c1 c2 d1 d2 x1 x2 y1 y2 : E}
    (hw1 : w₁ = B.combo a1 a2 b1 b2) (hw2 : w₂ = B.combo c1 c2 d1 d2)
    (hu : u = B.combo x1 x2 y1 y2)
    (h : ∀ α β : E, ¬ (α * a1 + β * c1 = x1 ∧ α * a2 + β * c2 = x2 ∧
        α * b1 + β * d1 = y1 ∧ α * b2 + β * d2 = y2)) :
    Submodule.span E ({w₁, w₂} : Set (V4 E)) ≠ Submodule.span E ({u, v} : Set (V4 E)) := by
  intro heq
  obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp
    (by rw [heq]; exact Submodule.subset_span (Or.inl rfl))
  rw [hw1, hw2, hu] at hab
  have h1 : α • B.combo a1 a2 b1 b2 + β • B.combo c1 c2 d1 d2 =
      B.combo (α * a1 + β * c1) (α * a2 + β * c2) (α * b1 + β * d1) (α * b2 + β * d2) := by
    simp only [SympBasis.combo]; module
  rw [h1, B.combo_inj] at hab
  exact h α β hab

private lemma petal_disjoint_core_pts {E : Type*} [Field E] (C : ValidCore E) {t : E}
    (P : ValidPetal C t) :
    P.aPt ≠ C.pUY ∧ P.aPt ≠ C.pUZ ∧ P.aPt ≠ C.lam ∧
    P.bPt ≠ C.pUY ∧ P.bPt ≠ C.pUZ ∧ P.bPt ≠ C.lam ∧
    P.cPt ≠ C.pUY ∧ P.cPt ≠ C.pUZ ∧ P.cPt ≠ C.lam := by
  set B := C.basis
  set κ := C.kappa
  have hca : B.e1 + t • B.e2 = B.combo 1 t 0 0 := by simp only [SympBasis.combo]; module
  have hcb : B.f2 - t • B.f1 = B.combo 0 0 (-t) 1 := by simp only [SympBasis.combo]; module
  have hcc : (B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1) = B.combo 1 t (-(κ * t)) κ := by
    simp only [SympBasis.combo]; module
  have hce2 : B.e2 = B.combo 0 1 0 0 := by simp only [SympBasis.combo]; module
  have hcf1 : B.f1 = B.combo 0 0 1 0 := by simp only [SympBasis.combo]; module
  have hcl : B.e2 + κ • B.f1 = B.combo 0 1 κ 0 := by simp only [SympBasis.combo]; module
  have ne_of : ∀ {p q : ChartPt E}, (chartPtToSymp p).1 ≠ (chartPtToSymp q).1 → p ≠ q :=
    fun h heq => h (by rw [heq])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply ne_of
    try rw [P.ha, hca]
    try rw [P.hb, hcb]
    try rw [P.hc, hcc]
    try rw [C.hpUY_sp, hce2]
    try rw [C.hpUZ_sp, hcf1]
    try rw [C.hlam_sp, hcl]
    apply span_sing_ne_of_combo B
    rintro r ⟨h1, h2, h3, h4⟩
    simp only [mul_one, mul_zero] at h1 h4
    have hr0 : r = 0 := by first | exact h1 | exact h4
    subst hr0
    simp at h2 h3

private lemma petal_disjoint_core_lns {E : Type*} [Field E] (C : ValidCore E) {t : E}
    (P : ValidPetal C t) :
    P.vLn ≠ C.y ∧ P.vLn ≠ C.z ∧ P.vLn ≠ C.u ∧
    P.xLn ≠ C.y ∧ P.xLn ≠ C.z ∧ P.xLn ≠ C.u := by
  set B := C.basis
  set κ := C.kappa
  have hca : B.e1 + t • B.e2 = B.combo 1 t 0 0 := by simp only [SympBasis.combo]; module
  have hcb : B.f2 - t • B.f1 = B.combo 0 0 (-t) 1 := by simp only [SympBasis.combo]; module
  have hcc : (B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1) = B.combo 1 t (-(κ * t)) κ := by
    simp only [SympBasis.combo]; module
  have hce1 : B.e1 = B.combo 1 0 0 0 := by simp only [SympBasis.combo]; module
  have hce2 : B.e2 = B.combo 0 1 0 0 := by simp only [SympBasis.combo]; module
  have hcf1 : B.f1 = B.combo 0 0 1 0 := by simp only [SympBasis.combo]; module
  have hcf2 : B.f2 = B.combo 0 0 0 1 := by simp only [SympBasis.combo]; module
  have ne_of : ∀ {p q : ChartLine E}, (chartLineToSymp q).1 ≠ (chartLineToSymp p).1 → p ≠ q :=
    fun h heq => h (by rw [heq])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ne_of; rw [C.hy_sp, P.hv]; conv_rhs => rw [Set.pair_comm]
    exact span_pair_ne_of_combo B hce1 hce2 hcb (by rintro α β ⟨_, _, _, h4⟩; simp at h4)
  · apply ne_of; rw [C.hz_sp, P.hv]
    exact span_pair_ne_of_combo B hcf1 hcf2 hca (by rintro α β ⟨h1, _, _, _⟩; simp at h1)
  · apply ne_of; rw [C.hu_sp, P.hv]
    exact span_pair_ne_of_combo B hce2 hcf1 hca (by rintro α β ⟨h1, _, _, _⟩; simp at h1)
  · apply ne_of; rw [C.hy_sp, P.hx]; conv_rhs => rw [Set.pair_comm]
    exact span_pair_ne_of_combo B hce1 hce2 hcc
      (by rintro α β ⟨_, _, _, h4⟩; simp at h4; exact C.kappa_ne h4.symm)
  · apply ne_of; rw [C.hz_sp, P.hx]; conv_rhs => rw [Set.pair_comm]
    exact span_pair_ne_of_combo B hcf1 hcf2 hcc (by rintro α β ⟨h1, _, _, _⟩; simp at h1)
  · apply ne_of; rw [C.hu_sp, P.hx]; conv_rhs => rw [Set.pair_comm]
    exact span_pair_ne_of_combo B hce2 hcf1 hcc (by rintro α β ⟨h1, _, _, _⟩; simp at h1)

private def candIdx : Fin 5 ⊕ (Fin 25 × Fin 7) ≃ Fin 180 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def candEdges {E : Type*} [Field E] (C : ValidCore E)
    (ts : Fin 25 → E) (ps : ∀ i : Fin 25, ValidPetal C (ts i)) :
    Fin 180 → ChartPt E × ChartLine E :=
  fun s => Sum.elim C.coreEdges (fun ij => (ps ij.1).edges ij.2) (candIdx.symm s)

private lemma candEdges_injective {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    (C : ValidCore E) (ts : Fin 25 → E) (hts : Function.Injective ts)
    (ps : ∀ i : Fin 25, ValidPetal C (ts i)) :
    Function.Injective (candEdges C ts ps) := by
  have hsum : Function.Injective
      (Sum.elim C.coreEdges (fun ij : Fin 25 × Fin 7 => (ps ij.1).edges ij.2)) := by
    have hcore_vs_petal : ∀ (a : Fin 5) (i : Fin 25) (j : Fin 7),
        C.coreEdges a ≠ (ps i).edges j := by
      intro a i j heq
      have hp := congrArg Prod.fst heq
      have hl := congrArg Prod.snd heq
      rcases petal_disjoint_core_pts C (ps i) with ⟨ha1, ha2, ha3, hb1, hb2, hb3, _, _, _⟩
      rcases petal_disjoint_core_lns C (ps i) with ⟨hv1, hv2, hv3, hx1, hx2, hx3⟩
      fin_cases a <;> fin_cases j <;>
        simp only [ValidCore.coreEdges, ValidPetal.edges, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.mk_one, Fin.reduceFinMk] at hp hl
      all_goals first | exact ha1 hp.symm | exact ha2 hp.symm | exact ha3 hp.symm
                      | exact hb1 hp.symm | exact hb2 hp.symm | exact hb3 hp.symm
                      | exact hv1 hl.symm | exact hv2 hl.symm | exact hv3 hl.symm
                      | exact hx1 hl.symm | exact hx2 hl.symm | exact hx3 hl.symm
    rintro (a₁ | ⟨i₁, j₁⟩) (a₂ | ⟨i₂, j₂⟩) heq
    · congr 1
      have hp := congrArg Prod.fst heq
      have hl := congrArg Prod.snd heq
      fin_cases a₁ <;> fin_cases a₂ <;> simp_all [ValidCore.coreEdges, C.huy, C.huy.symm,
        C.huz, C.huz.symm, C.hyz, C.hyz.symm, C.hpne, C.hpne.symm, C.hlamY, C.hlamY.symm,
        C.hlamZ, C.hlamZ.symm]
    · exact absurd heq (hcore_vs_petal a₁ i₂ j₂)
    · exact absurd heq.symm (hcore_vs_petal a₂ i₁ j₁)
    · dsimp only [Sum.elim_inr] at heq
      have hp := congrArg Prod.fst heq
      have hl := congrArg Prod.snd heq
      have hp1 := petal_disjoint_core_pts C (ps i₁)
      have hp2 := petal_disjoint_core_pts C (ps i₂)
      have hl1 := petal_disjoint_core_lns C (ps i₁)
      have hl2 := petal_disjoint_core_lns C (ps i₂)
      have hcr12 := petal_cross_distinct C.basis C.kappa_ne (ts i₁) (ts i₂)
      have hcr21 := petal_cross_distinct C.basis C.kappa_ne (ts i₂) (ts i₁)
      have hab : (ps i₁).aPt ≠ (ps i₂).bPt := fun h => hcr12.1 (by rw [← (ps i₁).ha, ← (ps i₂).hb, h])
      have hac : (ps i₁).aPt ≠ (ps i₂).cPt := fun h => hcr12.2.1 (by rw [← (ps i₁).ha, ← (ps i₂).hc, h])
      have hbc : (ps i₁).bPt ≠ (ps i₂).cPt := fun h => hcr12.2.2.1 (by rw [← (ps i₁).hb, ← (ps i₂).hc, h])
      have hvx : (ps i₁).vLn ≠ (ps i₂).xLn := fun h => hcr12.2.2.2 (by rw [← (ps i₁).hv, ← (ps i₂).hx, h])
      have hba : (ps i₁).bPt ≠ (ps i₂).aPt := fun h => hcr21.1 (by rw [← (ps i₂).ha, ← (ps i₁).hb, h])
      have hca : (ps i₁).cPt ≠ (ps i₂).aPt := fun h => hcr21.2.1 (by rw [← (ps i₂).ha, ← (ps i₁).hc, h])
      have hcb : (ps i₁).cPt ≠ (ps i₂).bPt := fun h => hcr21.2.2.1 (by rw [← (ps i₂).hb, ← (ps i₁).hc, h])
      have hxv : (ps i₁).xLn ≠ (ps i₂).vLn := fun h => hcr21.2.2.2 (by rw [← (ps i₂).hv, ← (ps i₁).hx, h])
      have hodd := fun hne : i₁ ≠ i₂ => petal_param_distinct_odd h2 C.basis C.kappa_ne (hts.ne hne)
      fin_cases j₁ <;> fin_cases j₂ <;>
        simp only [ValidPetal.edges, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.mk_one, Fin.reduceFinMk] at hp hl
      all_goals first
        | exact absurd hl C.hyz
        | exact absurd hl.symm C.hyz
        | exact absurd hl.symm hl1.1 | exact absurd hl.symm hl1.2.1
        | exact absurd hl.symm hl1.2.2.2.1 | exact absurd hl.symm hl1.2.2.2.2.1
        | exact absurd hl hl1.1 | exact absurd hl hl1.2.1
        | exact absurd hl hl1.2.2.2.1 | exact absurd hl hl1.2.2.2.2.1
        | exact absurd hl.symm hl2.1 | exact absurd hl.symm hl2.2.1
        | exact absurd hl.symm hl2.2.2.2.1 | exact absurd hl.symm hl2.2.2.2.2.1
        | exact absurd hl hl2.1 | exact absurd hl hl2.2.1
        | exact absurd hl hl2.2.2.2.1 | exact absurd hl hl2.2.2.2.2.1
        | exact absurd hl hvx | exact absurd hl hxv
        | exact absurd hp hab | exact absurd hp hac | exact absurd hp hbc
        | exact absurd hp hba | exact absurd hp hca | exact absurd hp hcb
        | exact absurd hp hp1.2.2.2.2.2.2.2.2 | exact absurd hp.symm hp2.2.2.2.2.2.2.2.2
        | (have hi : i₁ = i₂ := by_contra fun hne => (hodd hne).1 (by rw [← (ps i₁).ha, ← (ps i₂).ha, hp])
           subst hi; rfl)
        | (have hi : i₁ = i₂ := by_contra fun hne => (hodd hne).2.1 (by rw [← (ps i₁).hb, ← (ps i₂).hb, hp])
           subst hi; rfl)
        | (have hi : i₁ = i₂ := by_contra fun hne => (hodd hne).2.2.2.1 (by rw [← (ps i₁).hv, ← (ps i₂).hv, hl])
           subst hi; rfl)
        | (have hi : i₁ = i₂ := by_contra fun hne => (hodd hne).2.2.2.2 (by rw [← (ps i₁).hx, ← (ps i₂).hx, hl])
           subst hi; rfl)
  exact fun s₁ s₂ h => candIdx.symm.injective (hsum h)

private noncomputable def affV4 {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (u₀ u₁ : V4 E) : Fin 4 → EPoly k :=
  fun i => epolyAffine β (u₀ i) (u₁ i)

private noncomputable def pluckerPoly {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (u v : Fin 4 → EPoly k) : Fin 6 → EPoly k :=
  fun a => epolyMul β (u (pluckerPairs a).1) (v (pluckerPairs a).2) -
    epolyMul β (u (pluckerPairs a).2) (v (pluckerPairs a).1)

private lemma pluckerPoly_deg {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) {u v : Fin 4 → EPoly k}
    (hu : ∀ i, EPolyDegLe (u i) 1) (hv : ∀ i, EPolyDegLe (v i) 1) (a : Fin 6) :
    EPolyDegLe (pluckerPoly β u v a) 2 :=
  epolyDegLe_sub (epolyDegLe_mul β (hu _) (hv _)) (epolyDegLe_mul β (hu _) (hv _))

private lemma pluckerPoly_eval {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (u v : Fin 4 → EPoly k) (T : Fin 7 → k) (a : Fin 6) :
    evalE β T (pluckerPoly β u v a) =
      pluckerVec (fun i => evalE β T (u i)) (fun i => evalE β T (v i)) a := by
  simp [pluckerPoly, pluckerVec, evalE_sub, evalE_mul]

/-- The 7 rational edge maps `E_0, …, E_6` for a fixed valid core `C`. -/
private noncomputable def petalRatMaps {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (C : ValidCore E) : Fin 7 → RatMap70 k :=
  let B := C.basis
  let κ := C.kappa
  let lVec := B.e2 + κ • B.f1
  let c₀ := B.e1 + κ • B.f2
  let c₁ := B.e2 - κ • B.f1
  let aP := affV4 β B.e1 B.e2
  let bP := affV4 β B.f2 (-B.f1)
  let cP := affV4 β c₀ c₁
  let lP := affV4 β lVec 0
  let ha : ∀ i, EPolyDegLe (aP i) 1 := fun i => epolyDegLe_affine β _ _
  let hb : ∀ i, EPolyDegLe (bP i) 1 := fun i => epolyDegLe_affine β _ _
  let hc : ∀ i, EPolyDegLe (cP i) 1 := fun i => epolyDegLe_affine β _ _
  let hl : ∀ i, EPolyDegLe (lP i) 1 := fun i => epolyDegLe_affine β _ _
  let yM := pluckerPoly β (affV4 β B.e1 0) (affV4 β B.e2 0)
  let zM := pluckerPoly β (affV4 β B.f1 0) (affV4 β B.f2 0)
  let vM := pluckerPoly β aP bP
  let xM : Fin 6 → EPoly k := fun a =>
    epolyAffine β (pluckerVec lVec c₀ a) (pluckerVec lVec c₁ a)
  let hyM := pluckerPoly_deg β (fun _ => epolyDegLe_affine β _ _) (fun _ => epolyDegLe_affine β _ _)
  let hzM := pluckerPoly_deg β (fun _ => epolyDegLe_affine β _ _) (fun _ => epolyDegLe_affine β _ _)
  let hvM := pluckerPoly_deg β ha hb
  let hxM : ∀ a, EPolyDegLe (xM a) 2 := fun _ i => (epolyDegLe_affine β _ _ i).trans (by omega)
  fun
  | ⟨0, _⟩ => combinePtLineRat β aP ha yM hyM
  | ⟨1, _⟩ => combinePtLineRat β aP ha vM hvM
  | ⟨2, _⟩ => combinePtLineRat β bP hb zM hzM
  | ⟨3, _⟩ => combinePtLineRat β bP hb vM hvM
  | ⟨4, _⟩ => combinePtLineRat β cP hc vM hvM
  | ⟨5, _⟩ => combinePtLineRat β cP hc xM hxM
  | ⟨6, _⟩ => combinePtLineRat β lP hl xM hxM

private lemma petalRatMaps_eval {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (C : ValidCore E) {t : E} (P : ValidPetal C t) (j : Fin 7) :
    let T : Fin 7 → k := fun i => β.repr t i
    let R := petalRatMaps β C j
    MvPolynomial.eval T R.den ≠ 0 ∧
      ∀ idx : Fin 70, MvPolynomial.eval T (R.num idx) / MvPolynomial.eval T R.den =
        encodeK β (P.edges j).1 (P.edges j).2 idx := by
  intro T R
  have hT : β.equivFun.symm T = t := by
    have : T = β.equivFun t := rfl
    rw [this, LinearEquiv.symm_apply_apply]
  have haff : ∀ u₀ u₁ : V4 E, ∀ i : Fin 4, evalE β T (affV4 β u₀ u₁ i) = (u₀ + t • u₁) i := by
    intro u₀ u₁ i; simp [affV4, evalE_affine, hT]
  have hb_eq : C.basis.f2 + t • (-C.basis.f1) = C.basis.f2 - t • C.basis.f1 := by module
  have hc_eq : (C.basis.e1 + C.kappa • C.basis.f2) + t • (C.basis.e2 - C.kappa • C.basis.f1) =
      (C.basis.e1 + t • C.basis.e2) + C.kappa • (C.basis.f2 - t • C.basis.f1) := by module
  have hx_eq : ∀ a : Fin 6,
      evalE β T (epolyAffine β (pluckerVec (C.basis.e2 + C.kappa • C.basis.f1)
          (C.basis.e1 + C.kappa • C.basis.f2) a)
        (pluckerVec (C.basis.e2 + C.kappa • C.basis.f1)
          (C.basis.e2 - C.kappa • C.basis.f1) a)) =
      pluckerVec (C.basis.e2 + C.kappa • C.basis.f1)
        ((C.basis.e1 + t • C.basis.e2) + C.kappa • (C.basis.f2 - t • C.basis.f1)) a := by
    intro a
    rw [evalE_affine, hT, ← hc_eq]
    have h := congrFun (pluckerVec_add_smul (C.basis.e2 + C.kappa • C.basis.f1)
      (C.basis.e1 + C.kappa • C.basis.f2) (C.basis.e2 - C.kappa • C.basis.f1) 1 t) a
    simpa using h.symm
  have h0 : ∀ u : V4 E, u + t • (0 : V4 E) = u := fun u => by module
  have hev_a : ∀ i, evalE β T (affV4 β C.basis.e1 C.basis.e2 i) = (C.basis.e1 + t • C.basis.e2) i :=
    haff _ _
  have hev_b : ∀ i, evalE β T (affV4 β C.basis.f2 (-C.basis.f1) i) =
      (C.basis.f2 - t • C.basis.f1) i := fun i => by rw [haff, hb_eq]
  have hev_c : ∀ i, evalE β T (affV4 β (C.basis.e1 + C.kappa • C.basis.f2)
      (C.basis.e2 - C.kappa • C.basis.f1) i) =
      ((C.basis.e1 + t • C.basis.e2) + C.kappa • (C.basis.f2 - t • C.basis.f1)) i :=
    fun i => by rw [haff, hc_eq]
  have hev_l : ∀ i, evalE β T (affV4 β (C.basis.e2 + C.kappa • C.basis.f1) 0 i) =
      (C.basis.e2 + C.kappa • C.basis.f1) i := fun i => by rw [haff, h0]
  have hev_y : ∀ a, evalE β T (pluckerPoly β (affV4 β C.basis.e1 0) (affV4 β C.basis.e2 0) a) =
      pluckerVec C.basis.e1 C.basis.e2 a := fun a => by
    rw [pluckerPoly_eval]; simp only [haff, h0]
  have hev_z : ∀ a, evalE β T (pluckerPoly β (affV4 β C.basis.f1 0) (affV4 β C.basis.f2 0) a) =
      pluckerVec C.basis.f1 C.basis.f2 a := fun a => by
    rw [pluckerPoly_eval]; simp only [haff, h0]
  have hev_v : ∀ a, evalE β T (pluckerPoly β (affV4 β C.basis.e1 C.basis.e2)
      (affV4 β C.basis.f2 (-C.basis.f1)) a) =
      pluckerVec (C.basis.e1 + t • C.basis.e2) (C.basis.f2 - t • C.basis.f1) a := fun a => by
    rw [pluckerPoly_eval]; simp only [hev_a, hev_b]
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _, hj⟩
  · dsimp only [R, petalRatMaps]; exact combinePtLineRat_eval β _ _ _ _ T P.aPt C.y hev_a hev_y P.ha C.hy_sp
  · dsimp only [R, petalRatMaps]; exact combinePtLineRat_eval β _ _ _ _ T P.aPt P.vLn hev_a hev_v P.ha P.hv
  · dsimp only [R, petalRatMaps]; exact combinePtLineRat_eval β _ _ _ _ T P.bPt C.z hev_b hev_z P.hb C.hz_sp
  · dsimp only [R, petalRatMaps]; exact combinePtLineRat_eval β _ _ _ _ T P.bPt P.vLn hev_b hev_v P.hb P.hv
  · dsimp only [R, petalRatMaps]; exact combinePtLineRat_eval β _ _ _ _ T P.cPt P.vLn hev_c hev_v P.hc P.hv
  · dsimp only [R, petalRatMaps]; exact combinePtLineRat_eval β _ _ _ _ T P.cPt P.xLn hev_c hx_eq P.hc P.hx
  · dsimp only [R, petalRatMaps]; exact combinePtLineRat_eval β _ _ _ _ T C.lam P.xLn hev_l hx_eq C.hlam_sp P.hx
  · omega

private lemma petalRatMaps_diff_inj {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (h2 : (2 : E) ≠ 0) (C : ValidCore E) {t : E}
    (P : ValidPetal C t) (j : Fin 7) :
    let T : Fin 7 → k := fun i => β.repr t i
    let R := petalRatMaps β C j
    Function.Injective (Matrix.of (ratDiff R.num R.den T)).mulVecLin := by
  intro T R
  set B := C.basis
  set κ := C.kappa
  have hT : β.equivFun.symm T = t := by
    have : T = β.equivFun t := rfl
    rw [this, LinearEquiv.symm_apply_apply]
  have hd : MvPolynomial.eval T R.den ≠ 0 := (petalRatMaps_eval β C P j).1
  have ha0 : (B.e1 + t • B.e2) 0 ≠ 0 := (chartPt_coords_of_span P.ha).1
  have hb0 : (B.f2 - t • B.f1) 0 ≠ 0 := (chartPt_coords_of_span P.hb).1
  have hc0 : ((B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1)) 0 ≠ 0 := (chartPt_coords_of_span P.hc).1
  have hx0 : pluckerVec (B.e2 + κ • B.f1)
      ((B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1)) 0 ≠ 0 := (chartLine_coords_of_span P.hx).1
  have hia : ∀ α₀ α₁ : E, α₀ • B.e1 + α₁ • B.e2 = 0 → α₀ = 0 ∧ α₁ = 0 := by
    intro α₀ α₁ h
    have : B.combo α₀ α₁ 0 0 = 0 := by simp only [SympBasis.combo]; rw [← h]; module
    have := B.combo_eq_zero_iff.mp this; exact ⟨this.1, this.2.1⟩
  have hib : ∀ α₀ α₁ : E, α₀ • B.f2 + α₁ • (-B.f1) = 0 → α₀ = 0 ∧ α₁ = 0 := by
    intro α₀ α₁ h
    have : B.combo 0 0 (-α₁) α₀ = 0 := by simp only [SympBasis.combo]; rw [← h]; module
    have := B.combo_eq_zero_iff.mp this; exact ⟨this.2.2.2, neg_eq_zero.mp this.2.2.1⟩
  have hic : ∀ α₀ α₁ : E, α₀ • (B.e1 + κ • B.f2) + α₁ • (B.e2 - κ • B.f1) = 0 →
      α₀ = 0 ∧ α₁ = 0 := by
    intro α₀ α₁ h
    have : B.combo α₀ α₁ (-(α₁ * κ)) (α₀ * κ) = 0 := by simp only [SympBasis.combo]; rw [← h]; module
    have := B.combo_eq_zero_iff.mp this; exact ⟨this.1, this.2.1⟩
  have hix : ∀ α₀ α₁ : E,
      α₀ • pluckerVec (B.e2 + κ • B.f1) (B.e1 + κ • B.f2) +
      α₁ • pluckerVec (B.e2 + κ • B.f1) (B.e2 - κ • B.f1) = 0 → α₀ = 0 ∧ α₁ = 0 := by
    intro α₀ α₁ h
    rw [← pluckerVec_add_smul] at h
    have hl_ne : B.e2 + κ • B.f1 ≠ 0 := by
      intro h0
      have : B.combo 0 1 κ 0 = 0 := by simp only [SympBasis.combo]; rw [← h0]; module
      exact one_ne_zero (B.combo_eq_zero_iff.mp this).2.1
    obtain ⟨γ, hγ⟩ := pluckerVec_eq_zero_imp_smul hl_ne h
    have hcb : B.combo α₀ α₁ (-(α₁ * κ)) (α₀ * κ) = B.combo 0 γ (γ * κ) 0 := by
      calc B.combo α₀ α₁ (-(α₁ * κ)) (α₀ * κ)
          = α₀ • (B.e1 + κ • B.f2) + α₁ • (B.e2 - κ • B.f1) := by simp only [SympBasis.combo]; module
        _ = γ • (B.e2 + κ • B.f1) := hγ
        _ = B.combo 0 γ (γ * κ) 0 := by simp only [SympBasis.combo]; module
    rcases B.combo_inj.mp hcb with ⟨hα0, hαγ, h3, _⟩
    have hmul : (2 * κ) * α₁ = 0 := by linear_combination -h3 + κ * hαγ
    exact ⟨hα0, (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 C.kappa_ne)⟩
  have hba0 : B.f2 0 + β.equivFun.symm T * (-B.f1) 0 ≠ 0 := by
    simpa [hT, sub_eq_add_neg] using hb0
  have hca0 : (B.e1 + κ • B.f2) 0 + β.equivFun.symm T * (B.e2 - κ • B.f1) 0 ≠ 0 := by
    intro h0
    rw [hT] at h0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 hc0
    exact hc0 (by linear_combination h0)
  have hxa0 : pluckerVec (B.e2 + κ • B.f1) (B.e1 + κ • B.f2) 0 +
      β.equivFun.symm T * pluckerVec (B.e2 + κ • B.f1) (B.e2 - κ • B.f1) 0 ≠ 0 := by
    have hc_eq : (B.e1 + κ • B.f2) + t • (B.e2 - κ • B.f1) =
        (B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1) := by module
    have hp := congrFun (pluckerVec_add_smul (B.e2 + κ • B.f1)
      (B.e1 + κ • B.f2) (B.e2 - κ • B.f1) 1 t) 0
    simp only [one_smul, hc_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
    simpa [hT, ← hp] using hx0
  have haa0 : B.e1 0 + β.equivFun.symm T * B.e2 0 ≠ 0 := by simpa [hT] using ha0
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _, hj⟩
  · dsimp only [R, petalRatMaps] at hd ⊢
    exact combinePtLineRat_diff_inj_pt β _ _ hia _ _ T haa0 hd
  · dsimp only [R, petalRatMaps] at hd ⊢
    exact combinePtLineRat_diff_inj_pt β _ _ hia _ _ T haa0 hd
  · dsimp only [R, petalRatMaps] at hd ⊢
    exact combinePtLineRat_diff_inj_pt β _ _ hib _ _ T hba0 hd
  · dsimp only [R, petalRatMaps] at hd ⊢
    exact combinePtLineRat_diff_inj_pt β _ _ hib _ _ T hba0 hd
  · dsimp only [R, petalRatMaps] at hd ⊢
    exact combinePtLineRat_diff_inj_pt β _ _ hic _ _ T hca0 hd
  · dsimp only [R, petalRatMaps] at hd ⊢
    exact combinePtLineRat_diff_inj_pt β _ _ hic _ _ T hca0 hd
  · dsimp only [R, petalRatMaps] at hd ⊢
    exact combinePtLineRat_diff_inj_line β _ _ _ _ _ hix T hxa0 hd
  · omega

private noncomputable def clearedSystem {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (C : ValidCore E) (F : PolyLe 70 k 359) :
    Fin 7 → MvPolynomial (Fin 7) k :=
  fun j => clearDenom 359 F.1 (petalRatMaps β C j).num (petalRatMaps β C j).den

private lemma clearedSystem_deg {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (C : ValidCore E) (F : PolyLe 70 k 359) (j : Fin 7) :
    (clearedSystem β C F j).totalDegree ≤ 7539 := by
  have hF : F.1.totalDegree ≤ 359 := (MvPolynomial.mem_restrictTotalDegree _ _ F.1).mp F.2
  exact (totalDegree_clearDenom_le 359 21 F.1 hF _ _
    (petalRatMaps β C j).hnum (petalRatMaps β C j).hden).trans (by norm_num)

private lemma clearedSystem_eval_and_jac {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (C : ValidCore E) (F : PolyLe 70 k 359)
    {t : E} (P : ValidPetal C t)
    (hsurv : ∀ j : Fin 7, MvPolynomial.eval (encodeK β (P.edges j).1 (P.edges j).2) F.1 = 0) :
    let T : Fin 7 → k := fun i => β.repr t i
    (∀ j : Fin 7, MvPolynomial.eval T (clearedSystem β C F j) = 0) ∧
    (¬ IsUnit (jacobianAt (clearedSystem β C F) T).det ↔
      (Matrix.of fun a j : Fin 7 =>
        (Matrix.of (ratDiff (petalRatMaps β C a).num (petalRatMaps β C a).den T)).vecMul
          (fun l => MvPolynomial.eval (encodeK β (P.edges a).1 (P.edges a).2)
            (MvPolynomial.pderiv l F.1)) j).det = 0) := by
  intro T
  have hF : F.1.totalDegree ≤ 359 := (MvPolynomial.mem_restrictTotalDegree _ _ F.1).mp F.2
  have hpair : ∀ a : Fin 7,
      MvPolynomial.eval T (clearedSystem β C F a) = 0 ∧
      ∀ j : Fin 7, MvPolynomial.eval T (MvPolynomial.pderiv j (clearedSystem β C F a)) =
        MvPolynomial.eval T (petalRatMaps β C a).den ^ 359 *
          (Matrix.of (ratDiff (petalRatMaps β C a).num (petalRatMaps β C a).den T)).vecMul
            (fun l => MvPolynomial.eval (encodeK β (P.edges a).1 (P.edges a).2)
              (MvPolynomial.pderiv l F.1)) j := by
    intro a
    obtain ⟨hd, hdiv⟩ := petalRatMaps_eval β C P a
    have heq : (fun l => MvPolynomial.eval T ((petalRatMaps β C a).num l) /
        MvPolynomial.eval T (petalRatMaps β C a).den) =
      encodeK β (P.edges a).1 (P.edges a).2 := funext hdiv
    obtain ⟨hv, hpd⟩ := eval_and_pderiv_clearDenom 359 F.1 hF
      (petalRatMaps β C a).num (petalRatMaps β C a).den T hd
    rw [heq, hsurv a] at hv hpd
    refine ⟨by simpa [clearedSystem] using hv, fun j => ?_⟩
    simpa [clearedSystem, Matrix.vecMul, dotProduct] using hpd rfl j
  refine ⟨fun a => (hpair a).1, ?_⟩
  let M : Matrix (Fin 7) (Fin 7) k := Matrix.of fun a j : Fin 7 =>
    (Matrix.of (ratDiff (petalRatMaps β C a).num (petalRatMaps β C a).den T)).vecMul
      (fun l => MvPolynomial.eval (encodeK β (P.edges a).1 (P.edges a).2)
        (MvPolynomial.pderiv l F.1)) j
  let D : Matrix (Fin 7) (Fin 7) k :=
    Matrix.diagonal fun a => MvPolynomial.eval T (petalRatMaps β C a).den ^ 359
  have hjac : jacobianAt (clearedSystem β C F) T = D * M := by
    ext a j
    simp [jacobianAt, D, M, (hpair a).2 j]
  have hD0 : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ =>
      pow_ne_zero 359 (petalRatMaps_eval β C P a).1
  rw [hjac, Matrix.det_mul, isUnit_iff_ne_zero, not_not, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hD0, Or.inr⟩

end CoresAndPetals

/-! ### 5. Exact counting over `PolyLe 70 k 359` and existence of `F` -/

section Counting

private lemma vecMul_surjective_of_mulVec_injective {k : Type*} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) (hA : Function.Injective A.mulVecLin) :
    Function.Surjective A.vecMul := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot.mpr hA)
  intro r
  refine ⟨fun l => ∑ j : Fin n, r j * g (Pi.single l 1) j, ?_⟩
  funext j₀
  calc A.vecMul (fun l => ∑ j : Fin n, r j * g (Pi.single l 1) j) j₀
      = ∑ l : Fin m, (∑ j : Fin n, r j * g (Pi.single l 1) j) * A l j₀ := rfl
    _ = ∑ j : Fin n, r j * (∑ l : Fin m, A l j₀ * g (Pi.single l 1) j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ j : Fin n, r j * g (∑ l : Fin m, A l j₀ • Pi.single l 1) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; rw [map_sum]; simp [map_smul]
    _ = ∑ j : Fin n, r j * g (A.mulVecLin (Pi.single j₀ 1)) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          exact congrArg (fun x => g x j) (by
            ext l; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply])
    _ = ∑ j : Fin n, r j * (Pi.single j₀ (1 : k) : Fin n → k) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h := congrArg (fun f : (Fin n → k) →ₗ[k] (Fin n → k) => f (Pi.single j₀ 1) j) hg
          exact congrArg (r j * ·) h
    _ = r j₀ := by simp [Pi.single_apply]

private lemma exists_row_mem_span_prev_of_det_eq_zero {k : Type*} [Field k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) (hM : M.det = 0) :
    ∃ i : Fin n, M i ∈ Submodule.span k (M '' { j : Fin n | j < i }) := by
  classical
  have hnot : ¬ Function.Injective M.transpose.mulVecLin := by
    intro hinj
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective M.transpose.mulVecLin
      (LinearMap.ker_eq_bot.mpr hinj)
    let B : Matrix (Fin n) (Fin n) k := fun i l => g (Pi.single l 1) i
    have hmul : B * M.transpose = 1 := by
      ext i j
      have h := congrArg (fun f : (Fin n → k) →ₗ[k] (Fin n → k) => f (Pi.single j 1) i) hg
      have hcol : M.transpose.mulVec (Pi.single j 1) =
          ∑ l : Fin n, M.transpose l j • (Pi.single l (1 : k) : Fin n → k) := by
        ext l; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply, hcol, map_sum,
        map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [B, Pi.single_apply, mul_comm, eq_comm] using h
    have h1 : (B * M.transpose).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, hM, mul_zero] at h1
    exact zero_ne_one h1
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot
  push Not at hnot
  obtain ⟨v, hv_ker, hv0⟩ := hnot
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_ker
  let S : Finset (Fin n) := Finset.univ.filter fun i => v i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ := S.max' hS
  have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hS
  have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hsum : ∑ i ∈ S, v i • M i = 0 := by
    funext c
    have hc := congrFun hv_ker c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hfilt : ∑ i ∈ S, v i * M i c = ∑ i : Fin n, v i * M i c := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have : v i = 0 := by
        by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [this]
    rw [hfilt]
    simpa [mul_comm] using hc
  rw [← Finset.add_sum_erase S (fun i => v i • M i) hi₀_mem] at hsum
  have hMi₀ : M i₀ = ∑ i ∈ S.erase i₀, (-(v i₀)⁻¹ * v i) • M i := by
    have h1 : v i₀ • M i₀ = - ∑ i ∈ S.erase i₀, v i • M i := eq_neg_of_add_eq_zero_left hsum
    calc M i₀ = (v i₀)⁻¹ • (v i₀ • M i₀) := (inv_smul_smul₀ hvi₀ _).symm
      _ = (v i₀)⁻¹ • (- ∑ i ∈ S.erase i₀, v i • M i) := by rw [h1]
      _ = ∑ i ∈ S.erase i₀, (-(v i₀)⁻¹ * v i) • M i := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by funext c; simp [mul_assoc, neg_mul]
  refine ⟨i₀, ?_⟩
  rw [hMi₀]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
  exact ⟨i, lt_of_le_of_ne (Finset.le_max' S i hiS) hne, rfl⟩

private lemma card_singular_mat7 {k : Type*} [Field k] [Fintype k]
    [Fintype { M : Matrix (Fin 7) (Fin 7) k // M.det = 0 }] :
    Fintype.card { M : Matrix (Fin 7) (Fin 7) k // M.det = 0 } ≤ 2 * Fintype.card k ^ 48 := by
  classical
  set q := Fintype.card k
  have hrow : ∀ i : Fin 7,
      (Finset.univ.filter fun M : Matrix (Fin 7) (Fin 7) k =>
        M i ∈ Submodule.span k (M '' { j : Fin 7 | j < i })).card ≤ q ^ i.val * q ^ 42 := by
    intro i
    let Rest := { j : Fin 7 // j ≠ i } → (Fin 7 → k)
    let W : Rest → Submodule k (Fin 7 → k) := fun R =>
      Submodule.span k (Set.range fun j : { j : Fin 7 // j < i } => R ⟨j.1, ne_of_lt j.2⟩)
    let toSig : { M : Matrix (Fin 7) (Fin 7) k //
        M i ∈ Submodule.span k (M '' { j : Fin 7 | j < i }) } → Σ R : Rest, W R := fun ⟨M, hM⟩ =>
      ⟨fun j => M j.1, ⟨M i, by
        convert hM using 2
        ext x
        exact ⟨fun ⟨⟨a, ha⟩, hx⟩ => ⟨a, ha, hx⟩, fun ⟨a, ha, hx⟩ => ⟨⟨a, ha⟩, hx⟩⟩⟩⟩
    have hinj : Function.Injective toSig := by
      rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ heq
      have hr : (fun j : { j : Fin 7 // j ≠ i } => M₁ j.1) =
          (fun j : { j : Fin 7 // j ≠ i } => M₂ j.1) := congrArg Sigma.fst heq
      have hv : M₁ i = M₂ i := by
        change (toSig ⟨M₁, h₁⟩).2.1 = (toSig ⟨M₂, h₂⟩).2.1
        rw [heq]
      apply Subtype.ext; ext a b
      by_cases hai : a = i
      · subst hai; exact congrFun hv b
      · exact congrFun (congrFun hr ⟨a, hai⟩) b
    have hcard_W : ∀ R : Rest, Fintype.card (W R) ≤ q ^ i.val := by
      intro R
      let b := Module.finBasis k (W R)
      have hc : Fintype.card (W R) = q ^ Module.finrank k (W R) := by
        simpa [q, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr b.equivFun.toEquiv
      have hlt_card : Fintype.card { j : Fin 7 // j < i } = i.val := by
        let e : { j : Fin 7 // j < i } ≃ Fin i.val :=
          { toFun := fun j => ⟨j.1.val, j.2⟩
            invFun := fun j => ⟨⟨j.val, lt_trans j.2 i.2⟩, j.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_fin]
      have hfr : Module.finrank k (W R) ≤ i.val := by
        calc Module.finrank k (W R)
            ≤ (Set.range fun j : { j : Fin 7 // j < i } => R ⟨j.1, ne_of_lt j.2⟩).toFinset.card :=
              finrank_span_le_card _
          _ ≤ Fintype.card { j : Fin 7 // j < i } := by
              rw [Set.toFinset_range]; exact Finset.card_image_le
          _ = i.val := hlt_card
      rw [hc]
      exact Nat.pow_le_pow_right Fintype.card_pos hfr
    have hcard_Rest : Fintype.card Rest = q ^ 42 := by
      simp only [Rest, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_unique, q]
      ring
    have hle := Fintype.card_le_of_injective toSig hinj
    rw [Fintype.card_sigma] at hle
    calc (Finset.univ.filter fun M : Matrix (Fin 7) (Fin 7) k =>
            M i ∈ Submodule.span k (M '' { j : Fin 7 | j < i })).card
        = Fintype.card { M : Matrix (Fin 7) (Fin 7) k //
            M i ∈ Submodule.span k (M '' { j : Fin 7 | j < i }) } :=
          (Fintype.card_subtype _).symm
      _ ≤ ∑ R : Rest, Fintype.card (W R) := hle
      _ ≤ ∑ _R : Rest, q ^ i.val := Finset.sum_le_sum fun R _ => hcard_W R
      _ = q ^ i.val * q ^ 42 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_Rest, mul_comm]
  have hsub : (Finset.univ.filter fun M : Matrix (Fin 7) (Fin 7) k => M.det = 0) ⊆
      Finset.univ.biUnion fun i : Fin 7 =>
        Finset.univ.filter fun M : Matrix (Fin 7) (Fin 7) k =>
          M i ∈ Submodule.span k (M '' { j : Fin 7 | j < i }) := by
    intro M hM
    obtain ⟨i, hi⟩ := exists_row_mem_span_prev_of_det_eq_zero M (Finset.mem_filter.mp hM).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hi⟩⟩
  have hgeom : ∑ i : Fin 7, q ^ i.val ≤ 2 * q ^ 6 := by
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    rw [Fin.sum_univ_seven]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    have hmul : (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6) * (q - 1) ≤ (2 * q ^ 6) * (q - 1) := by
      zify [show 1 ≤ q by omega]
      have hq6 : (0 : ℤ) ≤ (q : ℤ) ^ 6 := by positivity
      have hq2z : (2 : ℤ) ≤ q := by exact_mod_cast hq2
      nlinarith
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  calc Fintype.card { M : Matrix (Fin 7) (Fin 7) k // M.det = 0 }
      = (Finset.univ.filter fun M : Matrix (Fin 7) (Fin 7) k => M.det = 0).card :=
        Fintype.card_subtype _
    _ ≤ ∑ i : Fin 7, (Finset.univ.filter fun M : Matrix (Fin 7) (Fin 7) k =>
          M i ∈ Submodule.span k (M '' { j : Fin 7 | j < i })).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ i : Fin 7, q ^ i.val * q ^ 42 := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin 7, q ^ i.val) * q ^ 42 := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * q ^ 6) * q ^ 42 := Nat.mul_le_mul_right _ hgeom
    _ = 2 * q ^ 48 := by ring

private lemma card_filter_bad_cand {k : Type*} [Field k] [Fintype k]
    (pts : Fin 180 → (Fin 70 → k)) (hpts : Function.Injective pts)
    (dR : Fin 25 → Fin 7 → Matrix (Fin 70) (Fin 7) k)
    (hdR : ∀ a j, Function.Injective (dR a j).mulVecLin)
    [DecidablePred fun F : PolyLe 70 k 359 =>
      (∀ s : Fin 180, MvPolynomial.eval (pts s) F.1 = 0) ∧
      ∀ a : Fin 25, (Matrix.of fun j : Fin 7 =>
        (dR a j).vecMul (fun l => MvPolynomial.eval (pts (candIdx (Sum.inr (a, j))))
          (MvPolynomial.pderiv l F.1))).det = 0] :
    (Finset.univ.filter fun F : PolyLe 70 k 359 =>
      (∀ s : Fin 180, MvPolynomial.eval (pts s) F.1 = 0) ∧
      ∀ a : Fin 25, (Matrix.of fun j : Fin 7 =>
        (dR a j).vecMul (fun l => MvPolynomial.eval (pts (candIdx (Sum.inr (a, j))))
          (MvPolynomial.pderiv l F.1))).det = 0).card * Fintype.card k ^ 205 ≤
    2 ^ 25 * Fintype.card (PolyLe 70 k 359) := by
  classical
  set q := Fintype.card k
  let W := (Fin 180 → k) × (Fin 25 → Matrix (Fin 7) (Fin 7) k)
  let proj : (Fin 180 → k × (Fin 70 → k)) →ₗ[k] W :=
    { toFun := fun y =>
        (fun s => (y s).1, fun a => Matrix.of fun j => (dR a j).vecMul (y (candIdx (Sum.inr (a, j)))).2)
      map_add' := fun y₁ y₂ => by
        apply Prod.ext
        · rfl
        · funext a; ext j c
          change ∑ l : Fin 70, ((y₁ _).2 l + (y₂ _).2 l) * dR a j l c =
            (∑ l : Fin 70, (y₁ _).2 l * dR a j l c) + ∑ l : Fin 70, (y₂ _).2 l * dR a j l c
          simp_rw [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        apply Prod.ext
        · rfl
        · funext a; ext j c
          change ∑ l : Fin 70, (r * (y _).2 l) * dR a j l c =
            r * ∑ l : Fin 70, (y _).2 l * dR a j l c
          simp_rw [mul_assoc, ← Finset.mul_sum] }
  have hproj : Function.Surjective proj := by
    rintro ⟨vals, mats⟩
    have hpre : ∀ a : Fin 25, ∀ j : Fin 7, ∃ g : Fin 70 → k, (dR a j).vecMul g = mats a j :=
      fun a j => vecMul_surjective_of_mulVec_injective (dR a j) (hdR a j) (mats a j)
    choose g hg using hpre
    refine ⟨fun s => (vals s, Sum.elim (fun _ => 0) (fun aj => g aj.1 aj.2) (candIdx.symm s)), ?_⟩
    apply Prod.ext
    · rfl
    · funext a; ext j c
      simp [proj, hg a j]
  let L : PolyLe 70 k 359 →ₗ[k] W := proj.comp (jetEvalLinear 359 pts)
  have hL : Function.Surjective L :=
    hproj.comp (jetEvalLinear_surjective 359 (by omega) pts hpts)
  let BadW : Finset W := Finset.univ.filter fun w => w.1 = 0 ∧ ∀ a : Fin 25, (w.2 a).det = 0
  have hBadW_card : BadW.card ≤ 2 ^ 25 * (q ^ 48) ^ 25 := by
    let e : (Fin 25 → { M : Matrix (Fin 7) (Fin 7) k // M.det = 0 }) ≃
        { w : W // w.1 = 0 ∧ ∀ a : Fin 25, (w.2 a).det = 0 } :=
      { toFun := fun f => ⟨(0, fun a => (f a).1), rfl, fun a => (f a).2⟩
        invFun := fun w a => ⟨w.1.2 a, w.2.2 a⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨v, m⟩, hv, hm⟩ => by cases hv; rfl }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    calc Fintype.card { M : Matrix (Fin 7) (Fin 7) k // M.det = 0 } ^ 25
        ≤ (2 * q ^ 48) ^ 25 := Nat.pow_le_pow_left card_singular_mat7 25
      _ = 2 ^ 25 * (q ^ 48) ^ 25 := mul_pow _ _ _
  have hW_card : Fintype.card W = q ^ 205 * (q ^ 48) ^ 25 := by
    change Fintype.card ((Fin 180 → k) × (Fin 25 → Fin 7 → Fin 7 → k)) = q ^ 205 * (q ^ 48) ^ 25
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    change q ^ 180 * ((q ^ 7) ^ 7) ^ 25 = q ^ 205 * (q ^ 48) ^ 25
    rw [← pow_mul q 7 7, show (7 : ℕ) * 7 = 48 + 1 by rfl, pow_succ' q 48, mul_pow, ← mul_assoc,
      ← pow_add]
  let BadF : Finset (PolyLe 70 k 359) := Finset.univ.filter fun F => L F ∈ BadW
  have hfib : BadF.card = ∑ w ∈ BadW, (BadF.filter fun F => L F = w).card :=
    Finset.card_eq_sum_card_fiberwise fun F hF => (Finset.mem_filter.mp hF).2
  have hmul : BadF.card * Fintype.card W ≤ 2 ^ 25 * (q ^ 48) ^ 25 * Fintype.card (PolyLe 70 k 359) := by
    rw [hfib, Finset.sum_mul]
    have hterm : ∀ w ∈ BadW, (BadF.filter fun F => L F = w).card * Fintype.card W =
        Fintype.card (PolyLe 70 k 359) := by
      intro w hw
      have hset : (BadF.filter fun F => L F = w).card = Fintype.card { F : PolyLe 70 k 359 // L F = w } := by
        rw [Fintype.card_subtype]
        congr 1; ext F
        simp only [BadF, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro h; rwa [h]
      rw [hset]
      exact surjective_linearMap_fiber_card L hL w
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hBadW_card
  have hBadF_eq : BadF.card = (Finset.univ.filter fun F : PolyLe 70 k 359 =>
      (∀ s : Fin 180, MvPolynomial.eval (pts s) F.1 = 0) ∧
      ∀ a : Fin 25, (Matrix.of fun j : Fin 7 =>
        (dR a j).vecMul (fun l => MvPolynomial.eval (pts (candIdx (Sum.inr (a, j))))
          (MvPolynomial.pderiv l F.1))).det = 0).card := by
    congr 1; ext F
    simp [BadF, BadW, L, proj, jetEvalLinear, funext_iff]
  rw [← hBadF_eq]
  rw [hW_card] at hmul
  have hqpos : 0 < (q ^ 48) ^ 25 := pow_pos (pow_pos Fintype.card_pos 48) 25
  have hmul' : (BadF.card * q ^ 205) * (q ^ 48) ^ 25 ≤
      (2 ^ 25 * Fintype.card (PolyLe 70 k 359)) * (q ^ 48) ^ 25 := by
    rwa [mul_assoc, mul_right_comm (2 ^ 25)]
  exact Nat.le_of_mul_le_mul_right hmul' hqpos

private lemma card_filter_vanish_single {k : Type*} [Field k] [Fintype k] (x : Fin 70 → k)
    [DecidablePred fun F : PolyLe 70 k 359 => MvPolynomial.eval x F.1 = 0] :
    (Finset.univ.filter fun F : PolyLe 70 k 359 => MvPolynomial.eval x F.1 = 0).card *
      Fintype.card k = Fintype.card (PolyLe 70 k 359) := by
  let ev : PolyLe 70 k 359 →ₗ[k] k :=
    { toFun := fun F => MvPolynomial.eval x F.1
      map_add' := fun F G => by simp
      map_smul' := fun c F => by simp }
  have hev : Function.Surjective ev := fun c =>
    ⟨⟨MvPolynomial.C c, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩, by simp [ev]⟩
  rw [← Fintype.card_subtype]
  exact surjective_linearMap_fiber_card ev hev 0

/-- A core is bad for `F` if all 5 core edges survive and 25 distinct petals survive with singular
Jacobian of their cleared 7-equation system. -/
private def IsBadCore {k E : Type*} [Field k] [Field E] [Algebra k E]
    (β : Basis (Fin 7) k E) (F : PolyLe 70 k 359) (C : ValidCore E) : Prop :=
  (∀ i : Fin 5, MvPolynomial.eval (encodeK β (C.coreEdges i).1 (C.coreEdges i).2) F.1 = 0) ∧
  ∃ ts : Fin 25 → E, Function.Injective ts ∧
    ∀ a : Fin 25, ∃ P : ValidPetal C (ts a),
      (∀ j : Fin 7, MvPolynomial.eval (encodeK β (P.edges j).1 (P.edges j).2) F.1 = 0) ∧
      ¬ IsUnit (jacobianAt (clearedSystem β C F) (fun i => β.repr (ts a) i)).det

private lemma exists_good_poly {k E : Type*} [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] (β : Basis (Fin 7) k E) (h2 : (2 : E) ≠ 0) (hq : 2 ^ 26 ≤ Fintype.card k)
    [Fintype (ChartEdge E)] [Fintype (ValidCore E)]
    [∀ F, DecidablePred (IsBadCore β F)]
    [∀ F : PolyLe 70 k 359, DecidablePred fun e : ChartEdge E =>
      MvPolynomial.eval (encodeK β e.1.1 e.1.2) F.1 = 0] :
    ∃ F : PolyLe 70 k 359,
      2 * (Finset.univ.filter (IsBadCore β F)).card + Fintype.card k ^ 27 ≤
        2 * (Finset.univ.filter fun e : ChartEdge E =>
          MvPolynomial.eval (encodeK β e.1.1 e.1.2) F.1 = 0).card := by
  classical
  set q := Fintype.card k
  set NP := Fintype.card (PolyLe 70 k 359)
  have hQ : Fintype.card E = q ^ 7 := by
    simpa [q, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr β.equivFun.toEquiv
  have hq_pos : 0 < q := Fintype.card_pos
  have hsum_edges :
      ∑ F : PolyLe 70 k 359, (Finset.univ.filter fun e : ChartEdge E =>
        MvPolynomial.eval (encodeK β e.1.1 e.1.2) F.1 = 0).card = q ^ 27 * NP := by
    have hmul : (∑ F : PolyLe 70 k 359, (Finset.univ.filter fun e : ChartEdge E =>
        MvPolynomial.eval (encodeK β e.1.1 e.1.2) F.1 = 0).card) * q = (q ^ 27 * NP) * q := by
      have hswap : ∑ F : PolyLe 70 k 359, (Finset.univ.filter fun e : ChartEdge E =>
            MvPolynomial.eval (encodeK β e.1.1 e.1.2) F.1 = 0).card =
          ∑ e : ChartEdge E, (Finset.univ.filter fun F : PolyLe 70 k 359 =>
            MvPolynomial.eval (encodeK β e.1.1 e.1.2) F.1 = 0).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      have hsing : ∀ e : ChartEdge E,
          (Finset.univ.filter fun F : PolyLe 70 k 359 =>
            MvPolynomial.eval (encodeK β e.1.1 e.1.2) F.1 = 0).card * q = NP := fun e =>
        card_filter_vanish_single _
      rw [hswap, Finset.sum_mul, Finset.sum_congr rfl fun e _ => hsing e, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, card_chartEdge, hQ]
      ring
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
  let BadCand := { p : ValidCore E × (Fin 25 → E) //
    Function.Injective p.2 ∧ ∀ a : Fin 25, Nonempty (ValidPetal p.1 (p.2 a)) }
  let _ : Fintype BadCand := Fintype.ofFinite _
  have hCand_card : Fintype.card BadCand ≤ q ^ 231 := by
    calc Fintype.card BadCand
        ≤ Fintype.card (ValidCore E × (Fin 25 → E)) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = Fintype.card (ValidCore E) * Fintype.card E ^ 25 := by simp
      _ ≤ Fintype.card E ^ 8 * Fintype.card E ^ 25 := Nat.mul_le_mul_right _ card_validCore_le
      _ = q ^ 231 := by rw [hQ]; ring
  let isHit : BadCand → PolyLe 70 k 359 → Prop := fun bc F =>
    let ps : ∀ a : Fin 25, ValidPetal bc.1.1 (bc.1.2 a) := fun a => Classical.choice (bc.2.2 a)
    let pts : Fin 180 → (Fin 70 → k) := fun s =>
      encodeK β (candEdges bc.1.1 bc.1.2 ps s).1 (candEdges bc.1.1 bc.1.2 ps s).2
    let dR : Fin 25 → Fin 7 → Matrix (Fin 70) (Fin 7) k := fun a j =>
      Matrix.of (ratDiff (petalRatMaps β bc.1.1 j).num (petalRatMaps β bc.1.1 j).den
        (fun i => β.repr (bc.1.2 a) i))
    (∀ s : Fin 180, MvPolynomial.eval (pts s) F.1 = 0) ∧
    ∀ a : Fin 25, (Matrix.of fun j : Fin 7 =>
      (dR a j).vecMul (fun l => MvPolynomial.eval (pts (candIdx (Sum.inr (a, j))))
        (MvPolynomial.pderiv l F.1))).det = 0
  have hhit_le : ∀ bc : BadCand,
      (Finset.univ.filter (isHit bc)).card * q ^ 205 ≤ 2 ^ 25 * NP := by
    intro bc
    let ps : ∀ a : Fin 25, ValidPetal bc.1.1 (bc.1.2 a) := fun a => Classical.choice (bc.2.2 a)
    let pts : Fin 180 → (Fin 70 → k) := fun s =>
      encodeK β (candEdges bc.1.1 bc.1.2 ps s).1 (candEdges bc.1.1 bc.1.2 ps s).2
    have hpts : Function.Injective pts :=
      (encodeK_injective β).comp (candEdges_injective h2 bc.1.1 bc.1.2 bc.2.1 ps)
    exact card_filter_bad_cand pts hpts _ fun a j => petalRatMaps_diff_inj β h2 bc.1.1 (ps a) j
  have hcore_le_hit : ∀ F : PolyLe 70 k 359,
      (Finset.univ.filter (IsBadCore β F)).card ≤
        (Finset.univ.filter fun bc : BadCand => isHit bc F).card := by
    intro F
    have hex : ∀ C : { C : ValidCore E // IsBadCore β F C },
        ∃ bc : BadCand, bc.1.1 = C.1 ∧ isHit bc F := by
      rintro ⟨C, hcore, ts, hts, hpet⟩
      let bc : BadCand := ⟨(C, ts), hts, fun a => ⟨(hpet a).choose⟩⟩
      refine ⟨bc, rfl, ?_, ?_⟩
      · intro s
        rcases hs : candIdx.symm s with i | ⟨a, j⟩
        · simpa [candEdges, hs] using hcore i
        · obtain ⟨P, hPsurv, _⟩ := hpet a
          have hPeq : Classical.choice (bc.2.2 a) = P := by
            rcases Classical.choice (bc.2.2 a) with ⟨a1, b1, c1, v1, x1, ha1, hb1, hv1, hc1, hx1⟩
            rcases P with ⟨a2, b2, c2, v2, x2, ha2, hb2, hv2, hc2, hx2⟩
            have ha := chartPtToSymp_inj (Subtype.ext (ha1.trans ha2.symm))
            have hb := chartPtToSymp_inj (Subtype.ext (hb1.trans hb2.symm))
            have hc := chartPtToSymp_inj (Subtype.ext (hc1.trans hc2.symm))
            have hv := chartLineToSymp_inj (Subtype.ext (hv1.trans hv2.symm))
            have hx := chartLineToSymp_inj (Subtype.ext (hx1.trans hx2.symm))
            subst ha; subst hb; subst hc; subst hv; subst hx; rfl
          simpa [candEdges, hs, hPeq] using hPsurv j
      · intro a
        obtain ⟨P, hPsurv, hPsing⟩ := hpet a
        have hPeq : Classical.choice (bc.2.2 a) = P := by
          rcases Classical.choice (bc.2.2 a) with ⟨a1, b1, c1, v1, x1, ha1, hb1, hv1, hc1, hx1⟩
          rcases P with ⟨a2, b2, c2, v2, x2, ha2, hb2, hv2, hc2, hx2⟩
          have ha := chartPtToSymp_inj (Subtype.ext (ha1.trans ha2.symm))
          have hb := chartPtToSymp_inj (Subtype.ext (hb1.trans hb2.symm))
          have hc := chartPtToSymp_inj (Subtype.ext (hc1.trans hc2.symm))
          have hv := chartLineToSymp_inj (Subtype.ext (hv1.trans hv2.symm))
          have hx := chartLineToSymp_inj (Subtype.ext (hx1.trans hx2.symm))
          subst ha; subst hb; subst hc; subst hv; subst hx; rfl
        have hdet := (clearedSystem_eval_and_jac β C F P hPsurv).2.mp hPsing
        simpa [candEdges, hPeq] using hdet
    choose toBc htoBc1 htoBc2 using hex
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_le_of_injective (fun C => ⟨toBc C, htoBc2 C⟩) fun C₁ C₂ h => ?_
    apply Subtype.ext
    rw [← htoBc1 C₁, ← htoBc1 C₂]
    exact congrArg (fun x => x.1.1.1) h
  have hsum_bad :
      ∑ F : PolyLe 70 k 359, (Finset.univ.filter (IsBadCore β F)).card ≤ 2 ^ 25 * q ^ 26 * NP := by
    have hmul : (∑ F : PolyLe 70 k 359, (Finset.univ.filter (IsBadCore β F)).card) * q ^ 205 ≤
        (2 ^ 25 * q ^ 26 * NP) * q ^ 205 := by
      calc (∑ F : PolyLe 70 k 359, (Finset.univ.filter (IsBadCore β F)).card) * q ^ 205
          ≤ (∑ F : PolyLe 70 k 359, (Finset.univ.filter fun bc : BadCand => isHit bc F).card) *
              q ^ 205 := Nat.mul_le_mul_right _ (Finset.sum_le_sum fun F _ => hcore_le_hit F)
        _ = (∑ bc : BadCand, (Finset.univ.filter (isHit bc)).card) * q ^ 205 := by
              congr 1; simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ = ∑ bc : BadCand, (Finset.univ.filter (isHit bc)).card * q ^ 205 := Finset.sum_mul _ _ _
        _ ≤ ∑ _bc : BadCand, 2 ^ 25 * NP := Finset.sum_le_sum fun bc _ => hhit_le bc
        _ = Fintype.card BadCand * (2 ^ 25 * NP) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ q ^ 231 * (2 ^ 25 * NP) := Nat.mul_le_mul_right _ hCand_card
        _ = (2 ^ 25 * q ^ 26 * NP) * q ^ 205 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq_pos 205)
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (PolyLe 70 k 359)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun F _ => hall F
  rw [← Finset.mul_sum, hsum_edges, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  have hlt' : 2 * (q ^ 27 * NP) <
      2 * (∑ F : PolyLe 70 k 359, (Finset.univ.filter (IsBadCore β F)).card) + NP * q ^ 27 := hlt
  have h27 : 2 ^ 26 * q ^ 26 ≤ q ^ 27 := by
    calc 2 ^ 26 * q ^ 26 ≤ q * q ^ 26 := Nat.mul_le_mul_right _ hq
      _ = q ^ 27 := by ring
  have hbound : 2 * (∑ F : PolyLe 70 k 359, (Finset.univ.filter (IsBadCore β F)).card) +
      NP * q ^ 27 ≤ 2 * (q ^ 27 * NP) := by
    calc 2 * (∑ F : PolyLe 70 k 359, (Finset.univ.filter (IsBadCore β F)).card) + NP * q ^ 27
        ≤ 2 * (2 ^ 25 * q ^ 26 * NP) + NP * q ^ 27 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsum_bad) _
      _ = (2 ^ 26 * q ^ 26) * NP + q ^ 27 * NP := by ring
      _ ≤ q ^ 27 * NP + q ^ 27 * NP := Nat.add_le_add_right (Nat.mul_le_mul_right NP h27) _
      _ = 2 * (q ^ 27 * NP) := by ring
  exact Nat.not_lt_of_ge hbound hlt'

end Counting

/-! ### 6. Final thinned graph and `ex_triple_lower` -/

section FinalGraph

private lemma adj_bip_inl_iff {V₁ V₂ : Type*} {G : BipGraph V₁ V₂} {P : V₁} {w : V₁ ⊕ V₂} :
    G.toSimpleGraph.Adj (Sum.inl P) w ↔ ∃ L : V₂, w = Sum.inr L ∧ G.adj P L := by
  cases w <;> simp [BipGraph.toSimpleGraph]

private lemma adj_bip_inr_iff {V₁ V₂ : Type*} {G : BipGraph V₁ V₂} {L : V₂} {w : V₁ ⊕ V₂} :
    G.toSimpleGraph.Adj (Sum.inr L) w ↔ ∃ P : V₁, w = Sum.inl P ∧ G.adj P L := by
  cases w <;> simp [BipGraph.toSimpleGraph]

private lemma exists_thinned_graph {k E : Type*} [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] (β : Basis (Fin 7) k E) (h2 : (2 : E) ≠ 0) (hq : 2 ^ 26 ≤ Fintype.card k) :
    ∃ G : SimpleGraph (ChartPt E ⊕ ChartLine E),
      IsHFree cycle6 G ∧ IsHFree graphK G ∧ IsHFree (graphH m0Threshold) G ∧
      Fintype.card k ^ 27 ≤ 2 * G.edgeSet.ncard := by
  classical
  have _ : Finite (ValidCore E) := Finite.of_injective
    (fun C : ValidCore E => (C.y, C.z, C.u, C.lam, C.pUY, C.pUZ))
    fun C₁ C₂ h => by
      simp only [Prod.mk.injEq] at h
      exact ValidCore.ext' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  let _ : Fintype (ValidCore E) := Fintype.ofFinite _
  obtain ⟨F, hF⟩ := exists_good_poly β h2 hq
  let surv : Finset (ChartEdge E) := Finset.univ.filter fun e =>
    MvPolynomial.eval (encodeK β e.1.1 e.1.2) F.1 = 0
  let bad : Finset (ValidCore E) := Finset.univ.filter (IsBadCore β F)
  let del : Finset (ChartEdge E) := bad.image ValidCore.coreEdge0
  let finalEdges : Finset (ChartEdge E) := surv \ del
  let Gbip : BipGraph (ChartPt E) (ChartLine E) :=
    ⟨fun P L => ∃ h : chartAdj P L, (⟨(P, L), h⟩ : ChartEdge E) ∈ finalEdges⟩
  let G : SimpleGraph (ChartPt E ⊕ ChartLine E) := Gbip.toSimpleGraph
  let toSymp : G.Copy (sympGraph E) :=
    { toHom :=
        { toFun := Sum.map chartPtToSymp chartLineToSymp
          map_rel' := fun {a b} hab => by
            rcases a with P | L <;> rcases b with P' | L' <;>
              simp only [G, BipGraph.toSimpleGraph, Gbip, sympGraph, sympBip, Sum.map_inl,
                Sum.map_inr] at hab ⊢
            · exact (chartInc_iff P L').mpr hab.1
            · exact (chartInc_iff P' L).mpr hab.1 }
      injective' := Sum.map_injective.mpr ⟨chartPtToSymp_inj, chartLineToSymp_inj⟩ }
  have hC6 : IsHFree cycle6 G := ⟨fun φ => (sympGraph_C6_free E).elim (toSymp.comp φ)⟩
  have hK : IsHFree graphK G := ⟨fun φ => (sympGraph_no_K_odd h2).elim (toSymp.comp φ)⟩
  have hsurv_of : ∀ {P L}, Gbip.adj P L → MvPolynomial.eval (encodeK β P L) F.1 = 0 :=
    fun ⟨_, hmem⟩ => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
  have hHm : IsHFree (graphH m0Threshold) G := by
    refine ⟨fun φ => ?_⟩
    let ψ := toSymp.comp φ
    have hm2 : 2 ≤ m0Threshold := by
      have : 0 ≤ 7540 ^ 7 := Nat.zero_le _
      unfold m0Threshold; omega
    rcases hy : φ HVert.coreY with yP | y
    · exact sympGraph_no_Hm_point_bases hm2 ψ
        (show ψ HVert.coreY = Sum.inl (chartPtToSymp yP) by
          change toSymp (φ HVert.coreY) = _; rw [hy]; rfl)
    have hadj : ∀ a b : HVert m0Threshold, hDir a b → G.Adj (φ a) (φ b) :=
      fun _ _ h => φ.toHom.map_rel (Or.inl h)
    have hne : ∀ a b : HVert m0Threshold, a ≠ b → φ a ≠ φ b := fun _ _ h heq => h (φ.injective heq)
    obtain ⟨pUY, hpUY, hpUY_y⟩ := adj_bip_inr_iff.mp
      (hy ▸ SimpleGraph.Adj.symm (hadj .coreMidY .coreY trivial))
    obtain ⟨u, hu, hpUY_u⟩ := adj_bip_inl_iff.mp
      (hpUY ▸ SimpleGraph.Adj.symm (hadj .coreU .coreMidY trivial))
    obtain ⟨pUZ, hpUZ, hpUZ_u⟩ := adj_bip_inr_iff.mp (hu ▸ hadj .coreU .coreMidZ trivial)
    obtain ⟨z, hz, hpUZ_z⟩ := adj_bip_inl_iff.mp (hpUZ ▸ hadj .coreMidZ .coreZ trivial)
    obtain ⟨lam, hlam, hlam_u⟩ := adj_bip_inr_iff.mp (hu ▸ hadj .coreU .coreLam trivial)
    let C : ValidCore E :=
      { y := y, z := z, u := u, lam := lam, pUY := pUY, pUZ := pUZ
        hyz := fun h => hne .coreY .coreZ (by simp) (by simp [hy, hz, h])
        huy := fun h => hne .coreU .coreY (by simp) (by simp [hu, hy, h])
        huz := fun h => hne .coreU .coreZ (by simp) (by simp [hu, hz, h])
        hpne := fun h => hne .coreMidY .coreMidZ (by simp) (by simp [hpUY, hpUZ, h])
        hlamY := fun h => hne .coreLam .coreMidY (by simp) (by simp [hlam, hpUY, h])
        hlamZ := fun h => hne .coreLam .coreMidZ (by simp) (by simp [hlam, hpUZ, h])
        adj_pUY_u := hpUY_u.1, adj_pUY_y := hpUY_y.1, adj_pUZ_u := hpUZ_u.1,
        adj_pUZ_z := hpUZ_z.1, adj_lam_u := hlam_u.1 }
    have hC_not_bad : ¬ IsBadCore β F C := by
      intro hbad
      have hmem_del : C.coreEdge0 ∈ del := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hbad⟩)
      exact (Finset.mem_sdiff.mp hpUY_u.2).2 hmem_del
    have hC_core_surv : ∀ i : Fin 5,
        MvPolynomial.eval (encodeK β (C.coreEdges i).1 (C.coreEdges i).2) F.1 = 0 := by
      intro i; fin_cases i
      · exact hsurv_of hpUY_u
      · exact hsurv_of hpUY_y
      · exact hsurv_of hpUZ_u
      · exact hsurv_of hpUZ_z
      · exact hsurv_of hlam_u
    have hpet : ∀ i : Fin m0Threshold, ∃ (t : E) (P : ValidPetal C t),
        φ (.petalMidY i) = Sum.inl P.aPt ∧
        ∀ j : Fin 7, MvPolynomial.eval (encodeK β (P.edges j).1 (P.edges j).2) F.1 = 0 := by
      intro i
      obtain ⟨aPt, haPt, ha_y⟩ := adj_bip_inr_iff.mp
        (hy ▸ SimpleGraph.Adj.symm (hadj (.petalMidY i) .coreY trivial))
      obtain ⟨vLn, hvLn, ha_v⟩ := adj_bip_inl_iff.mp
        (haPt ▸ SimpleGraph.Adj.symm (hadj (.petalV i) (.petalMidY i) rfl))
      obtain ⟨bPt, hbPt, hb_v⟩ := adj_bip_inr_iff.mp (hvLn ▸ hadj (.petalV i) (.petalMidZ i) rfl)
      obtain ⟨z', hz', hb_z⟩ := adj_bip_inl_iff.mp
        (hbPt ▸ hadj (.petalMidZ i) .coreZ trivial)
      have hz_eq : z' = z := Sum.inr.inj (hz'.symm.trans hz); subst z'
      obtain ⟨cPt, hcPt, hc_v⟩ := adj_bip_inr_iff.mp (hvLn ▸ hadj (.petalV i) (.petalC i) rfl)
      obtain ⟨xLn, hxLn, hc_x⟩ := adj_bip_inl_iff.mp (hcPt ▸ hadj (.petalC i) (.petalX i) rfl)
      obtain ⟨lam', hlam', hlam_x⟩ := adj_bip_inr_iff.mp (hxLn ▸ hadj (.petalX i) .coreLam trivial)
      have hlam_eq : lam' = lam := Sum.inl.inj (hlam'.symm.trans hlam); subst lam'
      obtain ⟨t, ⟨⟨_, hpa⟩, ⟨_, hpb⟩, ⟨_, hpv⟩, ⟨_, hpc⟩, ⟨_, hpx⟩⟩, _⟩ :=
        petal_param_of_basis C.basis C.hy_sp C.hz_sp C.hu_sp C.hlam_sp C.hpUY_sp C.hpUZ_sp
          (restrictPetal ψ i)
          (by change toSymp (φ .coreY) = _; rw [hy]; rfl)
          (by change toSymp (φ .coreZ) = _; rw [hz]; rfl)
          (by change toSymp (φ .coreU) = _; rw [hu]; rfl)
          (by change toSymp (φ .coreLam) = _; rw [hlam]; rfl)
      have spa : (chartPtToSymp aPt).1 = _ :=
        congrArg Subtype.val (Sum.inl.inj ((show restrictPetal ψ i (.petalMidY 0) =
          Sum.inl (chartPtToSymp aPt) by
            change toSymp (φ (.petalMidY i)) = _; rw [haPt]; rfl).symm.trans hpa))
      have spb : (chartPtToSymp bPt).1 = _ :=
        congrArg Subtype.val (Sum.inl.inj ((show restrictPetal ψ i (.petalMidZ 0) =
          Sum.inl (chartPtToSymp bPt) by
            change toSymp (φ (.petalMidZ i)) = _; rw [hbPt]; rfl).symm.trans hpb))
      have spv : (chartLineToSymp vLn).1 = _ :=
        congrArg Subtype.val (Sum.inr.inj ((show restrictPetal ψ i (.petalV 0) =
          Sum.inr (chartLineToSymp vLn) by
            change toSymp (φ (.petalV i)) = _; rw [hvLn]; rfl).symm.trans hpv))
      have spc : (chartPtToSymp cPt).1 = _ :=
        congrArg Subtype.val (Sum.inl.inj ((show restrictPetal ψ i (.petalC 0) =
          Sum.inl (chartPtToSymp cPt) by
            change toSymp (φ (.petalC i)) = _; rw [hcPt]; rfl).symm.trans hpc))
      have spx : (chartLineToSymp xLn).1 = _ :=
        congrArg Subtype.val (Sum.inr.inj ((show restrictPetal ψ i (.petalX 0) =
          Sum.inr (chartLineToSymp xLn) by
            change toSymp (φ (.petalX i)) = _; rw [hxLn]; rfl).symm.trans hpx))
      refine ⟨t, ⟨aPt, bPt, cPt, vLn, xLn, spa, spb, spv, spc, spx⟩, haPt, fun j => ?_⟩
      fin_cases j
      · exact hsurv_of ha_y
      · exact hsurv_of ha_v
      · exact hsurv_of hb_z
      · exact hsurv_of hb_v
      · exact hsurv_of hc_v
      · exact hsurv_of hc_x
      · exact hsurv_of hlam_x
    choose t P hPa hPsurv using hpet
    have ht_inj : Function.Injective t := by
      intro i₁ i₂ heq
      have ha_eq : (P i₁).aPt = (P i₂).aPt :=
        chartPtToSymp_inj (Subtype.ext (by rw [(P i₁).ha, (P i₂).ha, heq]))
      have hφ : HVert.petalMidY i₁ = HVert.petalMidY i₂ :=
        φ.injective (show φ (.petalMidY i₁) = φ (.petalMidY i₂) by rw [hPa i₁, hPa i₂, ha_eq])
      cases hφ; rfl
    let isNS : Fin m0Threshold → Prop := fun i =>
      IsUnit (jacobianAt (clearedSystem β C F) (fun c => β.repr (t i) c)).det
    let NS := Finset.univ.filter isNS
    let SG := Finset.univ.filter fun i => ¬ isNS i
    have hsplit : NS.card + SG.card = 7540 ^ 7 + 25 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m0Threshold)))
        isNS
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact (congrArg (NS.card + ·) (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))).trans h
    have hNS : NS.card ≤ 7540 ^ 7 := by
      obtain ⟨_, hZcard⟩ := lemma_nonsingular 7 7539 (clearedSystem β C F)
        (clearedSystem_deg β C F)
      let fNS : NS → { T : Fin 7 → k //
          (∀ j, MvPolynomial.eval T (clearedSystem β C F j) = 0) ∧
          IsUnit (jacobianAt (clearedSystem β C F) T).det } := fun i =>
        ⟨fun c => β.repr (t i.1) c,
          (clearedSystem_eval_and_jac β C F (P i.1) (hPsurv i.1)).1,
          (Finset.mem_filter.mp i.2).2⟩
      have hfNS : Function.Injective fNS := by
        intro i₁ i₂ h
        apply Subtype.ext; apply ht_inj; apply β.repr.injective; ext c
        exact congrFun (congrArg Subtype.val h) c
      calc NS.card = Nat.card NS := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ ≤ Nat.card { T : Fin 7 → k //
              (∀ j, MvPolynomial.eval T (clearedSystem β C F j) = 0) ∧
              IsUnit (jacobianAt (clearedSystem β C F) T).det } :=
            Nat.card_le_card_of_injective fNS hfNS
        _ = { T : Fin 7 → k |
              (∀ j, MvPolynomial.eval T (clearedSystem β C F j) = 0) ∧
              IsUnit (jacobianAt (clearedSystem β C F) T).det }.ncard := Nat.card_coe_set_eq _
        _ ≤ 7540 ^ 7 := hZcard
    have hSG : SG.card < 25 := by
      by_contra hge
      push Not at hge
      let emb : Fin 25 → SG := fun r => SG.equivFin.symm (Fin.castLE hge r)
      have hemb : Function.Injective emb := SG.equivFin.symm.injective.comp (Fin.castLE_injective hge)
      exact hC_not_bad ⟨hC_core_surv, fun r => t (emb r).1,
        ht_inj.comp (Subtype.val_injective.comp hemb),
        fun r => ⟨P (emb r).1, hPsurv (emb r).1, (Finset.mem_filter.mp (emb r).2).2⟩⟩
    exact Nat.not_lt_of_ge hsplit.ge (Nat.add_lt_add_of_le_of_lt hNS hSG)
  have hedge : Fintype.card k ^ 27 ≤ 2 * G.edgeSet.ncard := by
    let f : finalEdges → G.edgeSet := fun e => ⟨s(Sum.inl e.1.1.1, Sum.inr e.1.1.2), e.1.2, e.2⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨⟨P₁, L₁⟩, _⟩, _⟩ ⟨⟨⟨P₂, L₂⟩, _⟩, _⟩ heq
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext (Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)))
        · cases h1
      · rintro ⟨e, he⟩
        refine Sym2.ind (fun u v huv => ?_) e he
        rcases u with P | L <;> rcases v with P' | L'
        · cases huv
        · exact ⟨⟨⟨(P, L'), huv.1⟩, huv.2⟩, rfl⟩
        · exact ⟨⟨⟨(P', L), huv.1⟩, huv.2⟩, Subtype.ext Sym2.eq_swap⟩
        · cases huv
    have hnc : G.edgeSet.ncard = finalEdges.card := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij),
        Nat.card_eq_fintype_card, Fintype.card_coe]
    have hdiff : surv.card ≤ finalEdges.card + del.card := by
      have h1 := Finset.card_sdiff_add_card_inter surv del
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := surv) (s₂ := del))
      change finalEdges.card + (surv ∩ del).card = surv.card at h1
      omega
    have hdel : del.card ≤ bad.card := Finset.card_image_le
    have hF' : 2 * bad.card + Fintype.card k ^ 27 ≤ 2 * surv.card := hF
    rw [hnc]
    omega
  exact ⟨G, hC6, hK, hHm, hedge⟩

private lemma exists_thinned_prime (p : ℕ) [hp : Fact p.Prime] (hp_ge : 2 ^ 26 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 2 * p ^ 21 ∧
      IsHFree cycle6 G ∧ IsHFree graphK G ∧ IsHFree (graphH m0Threshold) G ∧
      p ^ 27 ≤ 2 * G.edgeSet.ncard := by
  let E := GaloisField p 7
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = p ^ 7 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 7 (by decide)
  let _ : Module.Finite (ZMod p) E :=
    ⟨Finset.univ, Submodule.eq_top_iff'.mpr fun x => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_univ x))⟩
  have hfin : Module.finrank (ZMod p) E = 7 := by
    let b := Module.finBasis (ZMod p) E
    have hc : Fintype.card E = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) E := by
      simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr b.equivFun.toEquiv
    rw [hcardE, ZMod.card] at hc
    exact (Nat.pow_right_injective hp.out.two_le hc).symm
  let β : Basis (Fin 7) (ZMod p) E := (Module.finBasis (ZMod p) E).reindex (finCongr hfin)
  have h2 : (2 : E) ≠ 0 := by
    have hc : CharP E p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
    intro h
    have hd : p ∣ 2 := (hc.cast_eq_zero_iff 2).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have h4 : 2 ^ 2 ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨G, hC6, hK, hHm, hedge⟩ := exists_thinned_graph β h2 (by simpa [ZMod.card] using hp_ge)
  rw [ZMod.card] at hedge
  refine ⟨ChartPt E ⊕ ChartLine E, inferInstance, G, ?_, hC6, hK, hHm, hedge⟩
  simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, hcardE]
  ring

private def graphHCopyOfLe {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : (graphH m₁).Copy (graphH m₂) :=
  let f : HVert m₁ → HVert m₂ := fun
    | .coreU => .coreU
    | .coreY => .coreY
    | .coreZ => .coreZ
    | .coreLam => .coreLam
    | .coreMidY => .coreMidY
    | .coreMidZ => .coreMidZ
    | .petalV i => .petalV (Fin.castLE h i)
    | .petalMidY i => .petalMidY (Fin.castLE h i)
    | .petalMidZ i => .petalMidZ (Fin.castLE h i)
    | .petalC i => .petalC (Fin.castLE h i)
    | .petalX i => .petalX (Fin.castLE h i)
  have hdir : ∀ {u v}, hDir u v → hDir (f u) (f v) := fun {u v} huv => by
    cases u <;> cases v <;> first | exact trivial | exact False.elim huv | exact congrArg _ huv
  { toHom := { toFun := f, map_rel' := fun huv => huv.elim (Or.inl ∘ hdir) (Or.inr ∘ hdir) }
    injective' := fun u v huv => by
      change f u = f v at huv
      cases u <;> cases v <;> simp only [f, reduceCtorEq] at huv
      all_goals first | rfl | exact congrArg _ (Fin.castLE_injective h (by injection huv)) }

private lemma bddAbove_extremalTriple {W₁ W₂ W₃ : Type*} (n : ℕ)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃) :
    BddAbove { m : ℕ | ∃ G : SimpleGraph (Fin n),
      IsHFree H₁ G ∧ IsHFree H₂ G ∧ IsHFree H₃ G ∧ G.edgeSet.ncard = m } := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro _ ⟨G, _, _, _, rfl⟩
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard (Set.subset_univ G.edgeSet) (Set.toFinite _)

private lemma isHFree_pushforward {V U W : Type*} {G : SimpleGraph V}
    {e : V ↪ U} {G' : SimpleGraph U}
    (hG' : ∀ a b, G'.Adj a b → ∃ u v : V, e u = a ∧ e v = b ∧ G.Adj u v)
    {H : SimpleGraph W} (hno : ∀ w : W, ∃ w', H.Adj w w') (hf : IsHFree H G) :
    IsHFree H G' := by
  refine ⟨fun φ => hf.elim ?_⟩
  have hmem : ∀ w : W, ∃ u : V, e u = φ w := fun w => by
    obtain ⟨w', hw'⟩ := hno w
    obtain ⟨u, _, hu, _, _⟩ := hG' _ _ (φ.toHom.map_rel hw')
    exact ⟨u, hu⟩
  exact
    { toHom :=
        { toFun := fun w => (hmem w).choose
          map_rel' := fun {w₁ w₂} h => by
            obtain ⟨u, v, hu, hv, huv⟩ := hG' _ _ (φ.toHom.map_rel h)
            rw [e.injective ((hmem w₁).choose_spec.trans hu.symm),
              e.injective ((hmem w₂).choose_spec.trans hv.symm)]
            exact huv }
      injective' := fun w₁ w₂ h => φ.injective (by
        change φ w₁ = φ w₂
        rw [← (hmem w₁).choose_spec, ← (hmem w₂).choose_spec]
        exact congrArg e h) }

private lemma extremalTriple_ge_of_embed {V W₁ W₂ W₃ : Type*} [Fintype V]
    {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃}
    {n : ℕ} (hcard : Fintype.card V ≤ n)
    (hno1 : ∀ w : W₁, ∃ w', H₁.Adj w w')
    (hno2 : ∀ w : W₂, ∃ w', H₂.Adj w w')
    (hno3 : ∀ w : W₃, ∃ w', H₃.Adj w w')
    (hf1 : IsHFree H₁ G) (hf2 : IsHFree H₂ G) (hf3 : IsHFree H₃ G) :
    G.edgeSet.ncard ≤ extremalTriple n H₁ H₂ H₃ := by
  let e : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcard)
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun a b => ∃ u v : V, e u = a ∧ e v = b ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨u, v, hu, hv, h⟩ => ⟨v, u, hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨u, v, hu, hv, h⟩ => by
        have := e.injective (hu.trans hv.symm); subst this; exact G.loopless.irrefl u h⟩ }
  let embCopy : G.Copy G' :=
    { toHom := { toFun := e, map_rel' := fun h => ⟨_, _, rfl, rfl, h⟩ }
      injective' := e.injective }
  have hedge : G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective embCopy.mapEdgeSet embCopy.mapEdgeSet.injective
  exact hedge.trans (le_csSup (bddAbove_extremalTriple n H₁ H₂ H₃)
    ⟨G', isHFree_pushforward (fun _ _ h => h) hno1 hf1,
      isHFree_pushforward (fun _ _ h => h) hno2 hf2,
      isHFree_pushforward (fun _ _ h => h) hno3 hf3, rfl⟩)

private lemma graphK_no_iso : ∀ v : KVert, ∃ w, graphK.Adj v w
  | .seam s => ⟨.seam (!s), ⟨s, Sum.inr (Sum.inl 0), Sum.inr (Sum.inr (0, 0)),
      by simp [oneSubdivK3], rfl, by simp [embS3InK]⟩⟩
  | .base s b => ⟨embS3InK s (Sum.inr (Sum.inr (b, 1))),
      ⟨s, Sum.inl b, Sum.inr (Sum.inr (b, 1)), by simp [oneSubdivK3], rfl, rfl⟩⟩
  | .centre s c => ⟨embS3InK s (Sum.inr (Sum.inr (0, c.succ))),
      ⟨s, Sum.inr (Sum.inl c.succ), Sum.inr (Sum.inr (0, c.succ)),
        by simp [oneSubdivK3], rfl, rfl⟩⟩
  | .sub s p => ⟨.base s p.1.1,
      ⟨s, Sum.inr (Sum.inr p.1), Sum.inl p.1.1, by simp [oneSubdivK3],
        by simp [embS3InK, p.2], rfl⟩⟩

private lemma graphH_no_iso (m : ℕ) : ∀ v : HVert m, ∃ w, (graphH m).Adj v w
  | .coreU => ⟨.coreLam, Or.inl trivial⟩
  | .coreY => ⟨.coreMidY, Or.inr trivial⟩
  | .coreZ => ⟨.coreMidZ, Or.inr trivial⟩
  | .coreLam => ⟨.coreU, Or.inr trivial⟩
  | .coreMidY => ⟨.coreY, Or.inl trivial⟩
  | .coreMidZ => ⟨.coreZ, Or.inl trivial⟩
  | .petalV i => ⟨.petalC i, Or.inl rfl⟩
  | .petalMidY _ => ⟨.coreY, Or.inl trivial⟩
  | .petalMidZ _ => ⟨.coreZ, Or.inl trivial⟩
  | .petalC i => ⟨.petalX i, Or.inl rfl⟩
  | .petalX _ => ⟨.coreLam, Or.inl trivial⟩

/-- Theorem 2 lower bound (`compactness.tex`, Section 9): for every `m ≥ m_0 = 7540^7 + 25`,
`ex(n, {C_6, K, H_m}) = Ω(n^{9/7})`. -/
theorem ex_triple_lower (m : ℕ) (hm : m0Threshold ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((9 : ℝ) / 7) ≤ (extremalTriple n cycle6 graphK (graphH m) : ℝ) := by
  have hC_pos : (0 : ℝ) < 2 * (4 : ℝ) ^ 27 := by positivity
  refine ⟨(2 * (4 : ℝ) ^ 27)⁻¹, inv_pos.mpr hC_pos, 2 * (2 * 2 ^ 26) ^ 21, fun n hn => ?_⟩
  have hex : ∃ r : ℕ, n < 2 * (2 * (r + 1)) ^ 21 := by
    refine ⟨n, ?_⟩
    have h1 : n + 1 ≤ 2 * (n + 1) := by omega
    have h2 : 2 * (n + 1) ≤ (2 * (n + 1)) ^ 21 := Nat.le_self_pow (by decide) _
    omega
  let M := Nat.find hex
  have hM_lt : n < 2 * (2 * (M + 1)) ^ 21 := Nat.find_spec hex
  have hM_ge : 2 ^ 26 ≤ M := by
    by_contra hlt
    have hle : 2 * (2 * (M + 1)) ^ 21 ≤ 2 * (2 * 2 ^ 26) ^ 21 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.lt_of_not_ge hlt)) 21)
    exact Nat.not_lt_of_ge (hle.trans hn) hM_lt
  have hM_pos : 0 < M := lt_of_lt_of_le (pow_pos Nat.two_pos 26) hM_ge
  have hM_le : 2 * (2 * M) ^ 21 ≤ n := by
    have hprev := Nat.find_min hex (Nat.sub_lt hM_pos Nat.one_pos)
    rw [Nat.sub_add_cancel hM_pos] at hprev
    exact Nat.le_of_not_lt hprev
  obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M hM_pos.ne'
  obtain ⟨V, _, G, hV, hC6, hK, hHm0, hedge⟩ := @exists_thinned_prime p ⟨hp⟩ (hM_ge.trans hMp.le)
  have hHm : IsHFree (graphH m) G :=
    ⟨fun φ => hHm0.elim (φ.comp (graphHCopyOfLe hm))⟩
  have hV_le : Fintype.card V ≤ n := by
    rw [hV]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp2M 21)).trans hM_le
  have hex_ge : G.edgeSet.ncard ≤ extremalTriple n cycle6 graphK (graphH m) :=
    extremalTriple_ge_of_embed hV_le
      (fun i => ⟨⟨(i.val + 1) % 6, by omega⟩, Or.inl rfl⟩) graphK_no_iso (graphH_no_iso m)
      hC6 hK hHm
  have hn_le_nat : n ≤ (4 * p) ^ 21 := by
    have h1 : 2 * (2 * (M + 1)) ^ 21 ≤ 2 * (2 * p) ^ 21 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hMp) 21)
    have h2 : 2 * (2 * p) ^ 21 ≤ (4 * p) ^ 21 := by
      have ha : 2 * (2 * p) ^ 21 = 2 ^ 22 * p ^ 21 := by ring
      have hb : (4 * p) ^ 21 = 2 ^ 42 * p ^ 21 := by ring
      rw [ha, hb]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (by decide))
    exact (hM_lt.trans_le (h1.trans h2)).le
  have hn_le_real : (n : ℝ) ≤ (4 * (p : ℝ)) ^ (21 : ℕ) := by exact_mod_cast hn_le_nat
  have hrpow : (n : ℝ) ^ ((9 : ℝ) / 7) ≤ (4 : ℝ) ^ 27 * (p : ℝ) ^ 27 := by
    have hnn : 0 ≤ 4 * (p : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg p)
    have hexp : ((21 : ℕ) : ℝ) * ((9 : ℝ) / 7) = ((27 : ℕ) : ℝ) := by norm_num
    calc (n : ℝ) ^ ((9 : ℝ) / 7)
        ≤ ((4 * (p : ℝ)) ^ (21 : ℕ)) ^ ((9 : ℝ) / 7) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_real (by norm_num)
      _ = ((4 * (p : ℝ)) ^ ((21 : ℕ) : ℝ)) ^ ((9 : ℝ) / 7) := by rw [Real.rpow_natCast]
      _ = (4 * (p : ℝ)) ^ (((21 : ℕ) : ℝ) * ((9 : ℝ) / 7)) := (Real.rpow_mul hnn _ _).symm
      _ = (4 * (p : ℝ)) ^ ((27 : ℕ) : ℝ) := by rw [hexp]
      _ = (4 * (p : ℝ)) ^ (27 : ℕ) := Real.rpow_natCast _ 27
      _ = (4 : ℝ) ^ 27 * (p : ℝ) ^ 27 := mul_pow _ _ _
  have hp27_le : (p : ℝ) ^ 27 ≤ 2 * (extremalTriple n cycle6 graphK (graphH m) : ℝ) := by
    exact_mod_cast hedge.trans (Nat.mul_le_mul_left 2 hex_ge)
  rw [inv_mul_le_iff₀ hC_pos]
  calc (n : ℝ) ^ ((9 : ℝ) / 7)
      ≤ (4 : ℝ) ^ 27 * (p : ℝ) ^ 27 := hrpow
    _ ≤ (4 : ℝ) ^ 27 * (2 * (extremalTriple n cycle6 graphK (graphH m) : ℝ)) :=
        mul_le_mul_of_nonneg_left hp27_le (by positivity)
    _ = 2 * (4 : ℝ) ^ 27 * (extremalTriple n cycle6 graphK (graphH m) : ℝ) := by ring

end FinalGraph

end Compactness
