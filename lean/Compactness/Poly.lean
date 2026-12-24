import Compactness.Defs
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Polynomial interpolation and nonsingular common zeros

Formalizes Section 8 of `compactness.tex`:
- `lemma_interpolation`: prescribing values and first derivatives at `s` distinct
  points of `k^r` by a polynomial of total degree at most `2 * s - 1`.
- `jetEvalLinear_surjective` and `jetEval_fiber_card`: uniform surjectivity of
  the jet evaluation map on `PolyLe r k d₀` over a finite field when `2 * s - 1 ≤ d₀`.
- `lemma_nonsingular`: a system of `r` polynomials of total degree at most `D` in
  `r` variables over an arbitrary field `k` has at most `(D + 1) ^ r` common zeros
  with invertible Jacobian.
-/

namespace Compactness

section Interpolation

private lemma totalDegree_sum_le_of_forall {σ k ι : Type*} [CommSemiring k]
    (t : Finset ι) (g : ι → MvPolynomial σ k) (d : ℕ)
    (hg : ∀ i ∈ t, (g i).totalDegree ≤ d) :
    (∑ i ∈ t, g i).totalDegree ≤ d := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hg a (Finset.mem_insert_self a t))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_prod_le_card {σ k ι : Type*} [CommSemiring k]
    (t : Finset ι) (g : ι → MvPolynomial σ k)
    (hg : ∀ i ∈ t, (g i).totalDegree ≤ 1) :
    (∏ i ∈ t, g i).totalDegree ≤ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hg a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private lemma totalDegree_affine_le {k : Type*} [CommRing k] [Nontrivial k] {r : ℕ}
    (a b : k) (c : Fin r) :
    (MvPolynomial.C a * (MvPolynomial.X c - MvPolynomial.C b)).totalDegree ≤ 1 := by
  calc
    (MvPolynomial.C a * (MvPolynomial.X c - MvPolynomial.C b)).totalDegree
        ≤ (MvPolynomial.C a : MvPolynomial (Fin r) k).totalDegree +
            (MvPolynomial.X c + -MvPolynomial.C b).totalDegree := by
          rw [sub_eq_add_neg]; exact MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + max (MvPolynomial.X c : MvPolynomial (Fin r) k).totalDegree
            (-MvPolynomial.C b : MvPolynomial (Fin r) k).totalDegree :=
          Nat.add_le_add (by simp) (MvPolynomial.totalDegree_add _ _)
    _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, ← map_neg]

private lemma exists_lagrange_basis {k : Type*} [Field k] {r s : ℕ}
    (pts : Fin s → (Fin r → k)) (hpts : Function.Injective pts) (i : Fin s) :
    ∃ L : MvPolynomial (Fin r) k,
      L.totalDegree ≤ s - 1 ∧
      MvPolynomial.eval (pts i) L = 1 ∧
      ∀ i' : Fin s, i' ≠ i → MvPolynomial.eval (pts i') L = 0 := by
  have hsep : ∀ t : { t : Fin s // t ≠ i }, ∃ c : Fin r, pts i c ≠ pts t.1 c := by
    intro t
    by_contra hall
    push Not at hall
    exact t.2 (hpts (funext hall)).symm
  choose coord hcoord using hsep
  let fac : { t : Fin s // t ≠ i } → MvPolynomial (Fin r) k :=
    fun t => MvPolynomial.C (pts i (coord t) - pts t.1 (coord t))⁻¹ *
      (MvPolynomial.X (coord t) - MvPolynomial.C (pts t.1 (coord t)))
  refine ⟨∏ t : { t : Fin s // t ≠ i }, fac t, ?_, ?_, ?_⟩
  · have hdeg := totalDegree_prod_le_card Finset.univ fac fun t _ =>
      totalDegree_affine_le _ _ _
    simpa [Fintype.card_subtype_compl, Fintype.card_unique] using hdeg
  · rw [map_prod]
    apply Finset.prod_eq_one
    intro t _
    simp [fac, sub_ne_zero.mpr (hcoord t)]
  · intro i' hi'
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i', hi'⟩ : { t : Fin s // t ≠ i }))
      (by simp [fac])

/-- Lemma `interpolation` (`compactness.tex`, Section 8): at `s` distinct points of `k^r`,
one can prescribe all values and first derivatives of a polynomial of total degree at most
`2 * s - 1`. -/
theorem lemma_interpolation {k : Type*} [Field k] (r s : ℕ)
    (pts : Fin s → (Fin r → k)) (hpts : Function.Injective pts)
    (vals : Fin s → k) (grads : Fin s → (Fin r → k)) :
    ∃ F : MvPolynomial (Fin r) k,
      F.totalDegree ≤ 2 * s - 1 ∧
      (∀ i : Fin s, MvPolynomial.eval (pts i) F = vals i) ∧
      (∀ i : Fin s, ∀ j : Fin r,
        MvPolynomial.eval (pts i) (MvPolynomial.pderiv j F) = grads i j) := by
  have hsingle : ∀ i : Fin s, ∃ P : MvPolynomial (Fin r) k,
      P.totalDegree ≤ 2 * s - 1 ∧
      (∀ i' : Fin s, MvPolynomial.eval (pts i') P = if i' = i then vals i else 0) ∧
      (∀ i' : Fin s, ∀ j : Fin r,
        MvPolynomial.eval (pts i') (MvPolynomial.pderiv j P) =
          if i' = i then grads i j else 0) := by
    intro i
    obtain ⟨L, hLdeg, hLi, hLne⟩ := exists_lagrange_basis pts hpts i
    let S : MvPolynomial (Fin r) k := L * L
    let g : Fin r → k := fun j => MvPolynomial.eval (pts i) (MvPolynomial.pderiv j S)
    let A : MvPolynomial (Fin r) k :=
      MvPolynomial.C (vals i) +
        ∑ l : Fin r, MvPolynomial.C (grads i l - vals i * g l) *
          (MvPolynomial.X l - MvPolynomial.C (pts i l))
    have hAdeg : A.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact totalDegree_sum_le_of_forall Finset.univ _ 1 fun l _ =>
        totalDegree_affine_le _ _ _
    have hSdeg : S.totalDegree ≤ 2 * (s - 1) := by
      have h := MvPolynomial.totalDegree_mul L L
      dsimp only [S]
      omega
    have hAi : MvPolynomial.eval (pts i) A = vals i := by
      simp [A]
    have hdAi : ∀ j : Fin r,
        MvPolynomial.eval (pts i) (MvPolynomial.pderiv j A) = grads i j - vals i * g j := by
      intro j
      simp [A, MvPolynomial.pderiv_X, Pi.single_apply]
    have hSi : MvPolynomial.eval (pts i) S = 1 := by
      simp [S, hLi]
    have hSne : ∀ i' : Fin s, i' ≠ i → MvPolynomial.eval (pts i') S = 0 := by
      intro i' hi'
      simp [S, hLne i' hi']
    have hdSne : ∀ i' : Fin s, i' ≠ i → ∀ j : Fin r,
        MvPolynomial.eval (pts i') (MvPolynomial.pderiv j S) = 0 := by
      intro i' hi' j
      simp [S, hLne i' hi']
    refine ⟨A * S, ?_, ?_, ?_⟩
    · have hs : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
      exact (MvPolynomial.totalDegree_mul A S).trans (by omega)
    · intro i'
      by_cases hi' : i' = i
      · subst hi'; simp [hAi, hSi]
      · simp [hi', hSne i' hi']
    · intro i' j
      by_cases hi' : i' = i
      · subst hi'
        simp only [↓reduceIte, MvPolynomial.pderiv_mul, map_add, map_mul, hAi, hSi, hdAi j]
        dsimp only [g]
        ring
      · simp [hi', hSne i' hi', hdSne i' hi' j]
  choose P hPdeg hPval hPgrad using hsingle
  refine ⟨∑ i : Fin s, P i,
    totalDegree_sum_le_of_forall Finset.univ P (2 * s - 1) fun i _ => hPdeg i, ?_, ?_⟩
  · intro i'
    simp [map_sum, hPval]
  · intro i' j
    simp [map_sum, hPgrad]

/-- Submodule of `r`-variable polynomials over `k` of total degree at most `d₀`. -/
noncomputable abbrev PolyLe (r : ℕ) (k : Type*) [CommSemiring k] (d₀ : ℕ) :
    Submodule k (MvPolynomial (Fin r) k) :=
  MvPolynomial.restrictTotalDegree (Fin r) k d₀

noncomputable instance instFintypePolyLe {r : ℕ} {k : Type*} [CommRing k] [Finite k] {d₀ : ℕ} :
    Fintype (PolyLe r k d₀) :=
  let _ : Finite (PolyLe r k d₀) := Module.finite_of_finite k
  Fintype.ofFinite _

/-- The `k`-linear map sending a polynomial of total degree at most `d₀` to its values and
first derivatives at `pts`. -/
noncomputable def jetEvalLinear {k : Type*} [CommRing k] {r s : ℕ} (d₀ : ℕ)
    (pts : Fin s → (Fin r → k)) :
    PolyLe r k d₀ →ₗ[k] (Fin s → k × (Fin r → k)) where
  toFun F i :=
    (MvPolynomial.eval (pts i) F.1, fun j => MvPolynomial.eval (pts i) (MvPolynomial.pderiv j F.1))
  map_add' F G := by
    funext i; apply Prod.ext
    · simp
    · funext j; simp
  map_smul' c F := by
    funext i; apply Prod.ext
    · simp
    · funext j; simp

/-- `jetEvalLinear` is surjective whenever `pts` is injective and `2 * s - 1 ≤ d₀`. -/
theorem jetEvalLinear_surjective {k : Type*} [Field k] {r s : ℕ} (d₀ : ℕ)
    (hd : 2 * s - 1 ≤ d₀) (pts : Fin s → (Fin r → k)) (hpts : Function.Injective pts) :
    Function.Surjective (jetEvalLinear d₀ pts) := by
  intro y
  obtain ⟨F, hdeg, hval, hgrad⟩ :=
    lemma_interpolation r s pts hpts (fun i => (y i).1) (fun i => (y i).2)
  refine ⟨⟨F, (MvPolynomial.mem_restrictTotalDegree _ _ F).mpr (hdeg.trans hd)⟩, ?_⟩
  funext i; apply Prod.ext
  · exact hval i
  · funext j; exact hgrad i j

/-- Every fiber of a surjective linear map between finite modules has the same cardinality. -/
theorem surjective_linearMap_fiber_card {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Fintype V] [Fintype W] (L : V →ₗ[k] W) (hL : Function.Surjective L) (y : W)
    [Fintype { v : V // L v = y }] :
    Fintype.card { v : V // L v = y } * Fintype.card W = Fintype.card V := by
  classical
  obtain ⟨v₀, rfl⟩ := hL y
  let eFiber : LinearMap.ker L ≃ { v : V // L v = L v₀ } :=
    { toFun := fun u => ⟨v₀ + u.1, by simp [LinearMap.mem_ker.mp u.2]⟩
      invFun := fun v => ⟨v.1 - v₀, by simp [LinearMap.mem_ker, v.2]⟩
      left_inv := fun u => by ext; simp
      right_inv := fun v => by ext; simp }
  have h1 : Fintype.card { v : V // L v = L v₀ } = Fintype.card (LinearMap.ker L) :=
    (Fintype.card_congr eFiber).symm
  have h2 : Fintype.card W = Fintype.card (V ⧸ LinearMap.ker L) :=
    (Fintype.card_congr (L.quotKerEquivOfSurjective hL).toEquiv).symm
  have h3 : Fintype.card V = Fintype.card (V ⧸ LinearMap.ker L) * Fintype.card (LinearMap.ker L) := by
    simp only [← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker L).toAddSubgroup
  rw [h1, h2, mul_comm, ← h3]

/-- Uniformity of `jetEvalLinear` fibers over a finite field. -/
theorem jetEval_fiber_card {k : Type*} [Field k] [Fintype k] (r s d₀ : ℕ)
    (hd : 2 * s - 1 ≤ d₀) (pts : Fin s → (Fin r → k)) (hpts : Function.Injective pts)
    (y : Fin s → k × (Fin r → k))
    [Fintype (PolyLe r k d₀)]
    [Fintype { F : PolyLe r k d₀ // jetEvalLinear d₀ pts F = y }] :
    Fintype.card { F : PolyLe r k d₀ // jetEvalLinear d₀ pts F = y } *
      (Fintype.card k) ^ (s * (r + 1)) = Fintype.card (PolyLe r k d₀) := by
  have h := surjective_linearMap_fiber_card (jetEvalLinear d₀ pts)
    (jetEvalLinear_surjective d₀ hd pts hpts) y
  have hcard : Fintype.card (Fin s → k × (Fin r → k)) = (Fintype.card k) ^ (s * (r + 1)) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_succ', ← pow_mul, mul_comm]
  rwa [hcard] at h

end Interpolation

section Nonsingular

/-- Jacobian matrix of `f : Fin r → MvPolynomial (Fin r) k` evaluated at `x`. -/
noncomputable def jacobianAt {k : Type*} [CommRing k] {r : ℕ}
    (f : Fin r → MvPolynomial (Fin r) k) (x : Fin r → k) : Matrix (Fin r) (Fin r) k :=
  Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i))

private def AgreeUpto {k : Type*} [CommRing k] (m : ℕ) (a b : PowerSeries k) : Prop :=
  ∀ t ≤ m, PowerSeries.coeff t b = PowerSeries.coeff t a

private lemma agreeUpto_mul {k : Type*} [CommRing k] {m : ℕ} {a₁ a₂ b₁ b₂ : PowerSeries k}
    (h₁ : AgreeUpto m a₁ b₁) (h₂ : AgreeUpto m a₂ b₂) :
    AgreeUpto m (a₁ * a₂) (b₁ * b₂) := by
  intro t ht
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  rw [Finset.mem_antidiagonal] at hpq
  rw [h₁ p (by omega), h₂ q (by omega)]

private lemma agreeUpto_pow {k : Type*} [CommRing k] {m : ℕ} {a b : PowerSeries k}
    (h : AgreeUpto m a b) : ∀ n : ℕ, AgreeUpto m (a ^ n) (b ^ n)
  | 0 => fun _ _ => rfl
  | n + 1 => by simpa [pow_succ] using agreeUpto_mul (agreeUpto_pow h n) h

private def HasShift {k : Type*} [CommRing k] (n : ℕ) (a b : PowerSeries k) (d : k) : Prop :=
  AgreeUpto n a b ∧ PowerSeries.coeff (n + 1) b = PowerSeries.coeff (n + 1) a + d

private lemma hasShift_C {k : Type*} [CommRing k] (n : ℕ) (c : k) :
    HasShift n (PowerSeries.C c) (PowerSeries.C c) 0 :=
  ⟨fun _ _ => rfl, by simp⟩

private lemma hasShift_add {k : Type*} [CommRing k] {n : ℕ}
    {a₁ a₂ b₁ b₂ : PowerSeries k} {d₁ d₂ : k}
    (h₁ : HasShift n a₁ b₁ d₁) (h₂ : HasShift n a₂ b₂ d₂) :
    HasShift n (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) := by
  refine ⟨fun t ht => by simp [h₁.1 t ht, h₂.1 t ht], ?_⟩
  simp [h₁.2, h₂.2]
  ring

private lemma hasShift_mul {k : Type*} [CommRing k] {n : ℕ}
    {a₁ a₂ b₁ b₂ : PowerSeries k} {d₁ d₂ : k}
    (h₁ : HasShift n a₁ b₁ d₁) (h₂ : HasShift n a₂ b₂ d₂) :
    HasShift n (a₁ * a₂) (b₁ * b₂)
      (d₁ * PowerSeries.coeff 0 a₂ + PowerSeries.coeff 0 a₁ * d₂) := by
  refine ⟨agreeUpto_mul h₁.1 h₂.1, ?_⟩
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hdiff :
      ∑ pq ∈ Finset.antidiagonal (n + 1),
        (PowerSeries.coeff pq.1 b₁ * PowerSeries.coeff pq.2 b₂ -
          PowerSeries.coeff pq.1 a₁ * PowerSeries.coeff pq.2 a₂) =
      d₁ * PowerSeries.coeff 0 a₂ + PowerSeries.coeff 0 a₁ * d₂ := by
    rw [← Finset.add_sum_erase _ _ (by simp : (n + 1, 0) ∈ Finset.antidiagonal (n + 1))]
    rw [← Finset.add_sum_erase _ _
      (by simp : (0, n + 1) ∈ (Finset.antidiagonal (n + 1)).erase (n + 1, 0))]
    have hrest :
        ∑ pq ∈ ((Finset.antidiagonal (n + 1)).erase (n + 1, 0)).erase (0, n + 1),
          (PowerSeries.coeff pq.1 b₁ * PowerSeries.coeff pq.2 b₂ -
            PowerSeries.coeff pq.1 a₁ * PowerSeries.coeff pq.2 a₂) = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hpq
      rw [h₁.1 p (by omega), h₂.1 q (by omega), sub_self]
    rw [hrest, h₁.2, h₂.2, h₁.1 0 (Nat.zero_le n), h₂.1 0 (Nat.zero_le n)]
    ring
  rw [Finset.sum_sub_distrib] at hdiff
  rw [← hdiff]
  ring

private lemma coeff_zero_aeval {k : Type*} [CommRing k] {r : ℕ}
    (v : Fin r → PowerSeries k) (p : MvPolynomial (Fin r) k) :
    PowerSeries.coeff 0 (MvPolynomial.aeval v p) =
      MvPolynomial.eval (fun j => PowerSeries.coeff 0 (v j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp [map_mul, PowerSeries.coeff_mul, hp]

private lemma hasShift_aeval {k : Type*} [CommRing k] {r n : ℕ}
    {v u : Fin r → PowerSeries k} {c : Fin r → k}
    (hvu : ∀ j, HasShift n (v j) (u j) (c j))
    (p : MvPolynomial (Fin r) k) :
    HasShift n (MvPolynomial.aeval v p) (MvPolynomial.aeval u p)
      (∑ j : Fin r, c j * MvPolynomial.eval (fun l => PowerSeries.coeff 0 (v l))
        (MvPolynomial.pderiv j p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using hasShift_C n a
  | add p q hp hq =>
    simpa [map_add, mul_add, Finset.sum_add_distrib] using hasShift_add hp hq
  | mul_X p i hp =>
    have h := hasShift_mul hp (hvu i)
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨h.1, ?_⟩
    rw [h.2, coeff_zero_aeval]
    congr 1
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_zero,
      mul_ite, mul_one, mul_zero, mul_add, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_mul]
    have hsum :
        ∑ j : Fin r, c j * MvPolynomial.eval (fun l => PowerSeries.coeff 0 (v l))
            (MvPolynomial.pderiv j p) * PowerSeries.coeff 0 (v i) =
          ∑ j : Fin r, c j * (MvPolynomial.eval (fun l => PowerSeries.coeff 0 (v l))
            (MvPolynomial.pderiv j p) * PowerSeries.coeff 0 (v i)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring

private noncomputable def liftCoeff {k : Type*} [Field k] {r : ℕ} (D : ℕ)
    (f : Fin r → MvPolynomial (Fin r) k) (x : Fin r → k) (Jinv : Matrix (Fin r) (Fin r) k) :
    ℕ → (Fin r → k)
  | 0 => x
  | m + 1 =>
    let prev : Fin r → PowerSeries k :=
      fun j => PowerSeries.mk fun t => if t < m + 1 then liftCoeff D f x Jinv t j else 0
    (-Matrix.mulVec Jinv fun i =>
      PowerSeries.coeff (m + 1) (MvPolynomial.aeval prev (f i)) +
        PowerSeries.coeff m (prev i ^ (D + 1)))
termination_by n => n

private lemma exists_powerSeries_lift {k : Type*} [Field k] {r : ℕ} (D : ℕ)
    (f : Fin r → MvPolynomial (Fin r) k) (x : Fin r → k)
    (hzero : ∀ i, MvPolynomial.eval x (f i) = 0)
    (hjac : IsUnit (jacobianAt f x).det) :
    ∃ xhat : Fin r → PowerSeries k,
      (∀ j, PowerSeries.coeff 0 (xhat j) = x j) ∧
      ∀ i, MvPolynomial.aeval xhat (f i) + PowerSeries.X * xhat i ^ (D + 1) = 0 := by
  let J := jacobianAt f x
  let Jinv := J⁻¹
  have hJJ : J * Jinv = 1 := Matrix.mul_nonsing_inv J hjac
  let a := liftCoeff D f x Jinv
  let xhat : Fin r → PowerSeries k := fun j => PowerSeries.mk fun t => a t j
  refine ⟨xhat, fun j => by simp [xhat, a, liftCoeff], fun i => ?_⟩
  ext n
  rw [map_add, map_zero]
  cases n with
  | zero =>
    rw [coeff_zero_aeval, PowerSeries.coeff_zero_X_mul, add_zero]
    have hx : (fun j => PowerSeries.coeff 0 (xhat j)) = x := by
      ext j; simp [xhat, a, liftCoeff]
    rw [hx, hzero i]
  | succ m =>
    let prev : Fin r → PowerSeries k :=
      fun j => PowerSeries.mk fun t => if t < m + 1 then a t j else 0
    have hshift : ∀ j, HasShift m (prev j) (xhat j) (a (m + 1) j) := by
      intro j
      refine ⟨fun t ht => ?_, ?_⟩
      · simp only [prev, xhat, PowerSeries.coeff_mk, Nat.lt_succ_of_le ht, ↓reduceIte]
      · simp [prev, xhat]
    have hf := (hasShift_aeval hshift (f i)).2
    have hprev0 : (fun l => PowerSeries.coeff 0 (prev l)) = x := by
      ext l; simp [prev, a, liftCoeff]
    rw [hprev0] at hf
    have hpow : PowerSeries.coeff m (xhat i ^ (D + 1)) = PowerSeries.coeff m (prev i ^ (D + 1)) :=
      agreeUpto_pow (hshift i).1 (D + 1) m le_rfl
    have hX : PowerSeries.coeff (m + 1) (PowerSeries.X * xhat i ^ (D + 1)) =
        PowerSeries.coeff m (xhat i ^ (D + 1)) :=
      PowerSeries.coeff_succ_X_mul _ _
    let b : Fin r → k := fun l =>
      PowerSeries.coeff (m + 1) (MvPolynomial.aeval prev (f l)) +
        PowerSeries.coeff m (prev l ^ (D + 1))
    have ha_succ : a (m + 1) = -Matrix.mulVec Jinv b := by
      dsimp only [a, b, prev]
      rw [liftCoeff]
    have hJmul :
        ∑ j : Fin r, a (m + 1) j * MvPolynomial.eval x (MvPolynomial.pderiv j (f i)) = -b i := by
      calc
        ∑ j : Fin r, a (m + 1) j * MvPolynomial.eval x (MvPolynomial.pderiv j (f i))
            = Matrix.mulVec J (a (m + 1)) i := by
              simp [J, jacobianAt, Matrix.mulVec, dotProduct, mul_comm]
        _ = Matrix.mulVec J (-Matrix.mulVec Jinv b) i := by rw [ha_succ]
        _ = -(Matrix.mulVec (J * Jinv) b i) := by simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        _ = -b i := by rw [hJJ, Matrix.one_mulVec]
    rw [hf, hX, hpow, hJmul]
    dsimp only [b]
    ring

private lemma totalDegree_map_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro α hα
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e)
    (MvPolynomial.support_map_subset φ p hα)

private lemma nonsingular_finset_card_le {k : Type*} [Field k] (r D : ℕ)
    (f : Fin r → MvPolynomial (Fin r) k) (hdeg : ∀ i : Fin r, (f i).totalDegree ≤ D)
    (S : Finset (Fin r → k))
    (hS : ∀ x ∈ S, (∀ i, MvPolynomial.eval x (f i) = 0) ∧ IsUnit (jacobianAt f x).det) :
    S.card ≤ (D + 1) ^ r := by
  let K := FractionRing (PowerSeries k)
  let ι : PowerSeries k →+* K := algebraMap (PowerSeries k) K
  have hι : Function.Injective ι := IsFractionRing.injective (PowerSeries k) K
  let τ : K := ι PowerSeries.X
  have hτ : τ ≠ 0 := by
    intro h0
    have hX0 : (PowerSeries.X : PowerSeries k) = 0 := hι (by simpa [τ] using h0)
    have h1 := congrArg (PowerSeries.coeff 1) hX0
    simp at h1
  let s := S.card
  let e : Fin s ≃ S := S.equivFin.symm
  have hlift : ∀ a : Fin s, ∃ xhat : Fin r → PowerSeries k,
      (∀ j, PowerSeries.coeff 0 (xhat j) = (e a).1 j) ∧
      ∀ i, MvPolynomial.aeval xhat (f i) + PowerSeries.X * xhat i ^ (D + 1) = 0 :=
    fun a => exists_powerSeries_lift D f (e a).1 (hS (e a).1 (e a).2).1 (hS (e a).1 (e a).2).2
  choose xhat hxhat0 hxhat_sol using hlift
  let pts : Fin s → (Fin r → K) := fun a j => ι (xhat a j)
  have hpts : Function.Injective pts := by
    intro a b hab
    apply e.injective
    ext j
    have h1 : ι (xhat a j) = ι (xhat b j) := congrFun hab j
    have h2 : xhat a j = xhat b j := hι h1
    rw [← hxhat0 a j, ← hxhat0 b j, h2]
  let fK : Fin r → MvPolynomial (Fin r) K :=
    fun i => MvPolynomial.map (ι.comp PowerSeries.C) (f i)
  have hfK_deg : ∀ i, (fK i).totalDegree ≤ D :=
    fun i => (totalDegree_map_le _ (f i)).trans (hdeg i)
  have hfK_sol : ∀ a i, MvPolynomial.eval (pts a) (fK i) + τ * (pts a i) ^ (D + 1) = 0 := by
    intro a i
    have hev : MvPolynomial.eval (pts a) (fK i) = ι (MvPolynomial.aeval (xhat a) (f i)) := by
      dsimp only [fK, pts]
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, PowerSeries.algebraMap_eq]
      exact (MvPolynomial.hom_eval₂ (f i) PowerSeries.C ι (xhat a)).symm
    calc
      MvPolynomial.eval (pts a) (fK i) + τ * (pts a i) ^ (D + 1)
          = ι (MvPolynomial.aeval (xhat a) (f i) + PowerSeries.X * xhat a i ^ (D + 1)) := by
            simp [hev, τ, pts, map_add, map_mul, map_pow]
      _ = 0 := by rw [hxhat_sol a i, map_zero]
  let ev : MvPolynomial (Fin r) K →ₗ[K] (Fin s → K) :=
    { toFun := fun p a => MvPolynomial.eval (pts a) p
      map_add' := fun p q => by ext a; simp
      map_smul' := fun c p => by ext a; simp [Algebra.smul_def] }
  let Φ : (Fin r → Fin (D + 1)) → (Fin s → K) :=
    fun β => ev (∏ i : Fin r, MvPolynomial.X i ^ (β i).val)
  let W : Submodule K (Fin s → K) := Submodule.span K (Set.range Φ)
  have hmono_mem : ∀ d : ℕ, ∀ α : Fin r →₀ ℕ,
      (α.sum fun _ n => n) ≤ d → ev (MvPolynomial.monomial α 1) ∈ W := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro α hαd
      by_cases hlt : ∀ i : Fin r, α i < D + 1
      · let β : Fin r → Fin (D + 1) := fun i => ⟨α i, hlt i⟩
        have hm : MvPolynomial.monomial α (1 : K) = ∏ i : Fin r, MvPolynomial.X i ^ (β i).val := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [hm]
        exact Submodule.subset_span ⟨β, rfl⟩
      · push Not at hlt
        obtain ⟨i, hi⟩ := hlt
        let α' : Fin r →₀ ℕ := α - Finsupp.single i (D + 1)
        have hα : α = α' + Finsupp.single i (D + 1) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [α']; omega
          · simp [α', hj]
        have hα_sum : (α'.sum fun _ n => n) + (D + 1) = α.sum fun _ n => n := by
          rw [hα, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        have hm_split : MvPolynomial.monomial α (1 : K) =
            MvPolynomial.monomial α' 1 * MvPolynomial.X i ^ (D + 1) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hα]
        have hev_eq : ev (MvPolynomial.monomial α 1) =
            (-τ⁻¹) • ev (MvPolynomial.monomial α' 1 * fK i) := by
          rw [hm_split]
          ext a
          simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            map_mul, map_pow, MvPolynomial.eval_X]
          have hpow_eq : (pts a i) ^ (D + 1) = -τ⁻¹ * MvPolynomial.eval (pts a) (fK i) := by
            have h1 : τ * (pts a i) ^ (D + 1) = -MvPolynomial.eval (pts a) (fK i) :=
              eq_neg_of_add_eq_zero_right (hfK_sol a i)
            calc
              (pts a i) ^ (D + 1) = τ⁻¹ * (τ * (pts a i) ^ (D + 1)) := by
                rw [inv_mul_cancel_left₀ hτ]
              _ = -τ⁻¹ * MvPolynomial.eval (pts a) (fK i) := by rw [h1]; ring
          rw [hpow_eq]
          ring
        rw [hev_eq]
        refine Submodule.smul_mem W _ ?_
        have hexp : MvPolynomial.monomial α' 1 * fK i =
            ∑ γ ∈ (fK i).support, (fK i).coeff γ • MvPolynomial.monomial (α' + γ) 1 := by
          conv_lhs => rw [(fK i).as_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro γ _
          rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.smul_monomial,
            smul_eq_mul, mul_one]
        rw [hexp, map_sum]
        refine Submodule.sum_mem W fun γ hγ => ?_
        rw [map_smul]
        refine Submodule.smul_mem W _ ?_
        have hγ_sum : (γ.sum fun _ n => n) ≤ D :=
          (Finset.le_sup (f := fun t : Fin r →₀ ℕ => t.sum fun _ e => e) hγ).trans (hfK_deg i)
        have hsum_lt : ((α' + γ).sum fun _ n => n) < d := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          omega
        exact ih _ hsum_lt (α' + γ) le_rfl
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨F, _, hFval, _⟩ := lemma_interpolation r s pts hpts v (fun _ _ => 0)
    have hFv : ev F = v := funext hFval
    rw [← hFv, F.as_sum, map_sum]
    refine Submodule.sum_mem W fun α _ => ?_
    have hterm : MvPolynomial.monomial α (F.coeff α) = F.coeff α • MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hterm, map_smul]
    exact Submodule.smul_mem W _ (hmono_mem _ α le_rfl)
  classical
  have hfin_top : Module.finrank K W = s := by
    rw [hW_top, finrank_top, Module.finrank_fin_fun]
  have hfin_le : Module.finrank K W ≤ (Set.range Φ).toFinset.card :=
    finrank_span_le_card (Set.range Φ)
  have hcard_le : (Set.range Φ).toFinset.card ≤ Fintype.card (Fin r → Fin (D + 1)) := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le
  have htot : s ≤ Fintype.card (Fin r → Fin (D + 1)) := (hfin_top ▸ hfin_le).trans hcard_le
  simpa [s] using htot

/-- Lemma `nonsingular` (`compactness.tex`, Section 8): `r` polynomials of total degree at
most `D` in `r` variables over an arbitrary field `k` have finitely many common zeros with
invertible Jacobian, and in fact at most `(D + 1) ^ r` of them. -/
theorem lemma_nonsingular {k : Type*} [Field k] (r D : ℕ)
    (f : Fin r → MvPolynomial (Fin r) k) (hdeg : ∀ i : Fin r, (f i).totalDegree ≤ D) :
    let Z : Set (Fin r → k) :=
      { x | (∀ i, MvPolynomial.eval x (f i) = 0) ∧ IsUnit (jacobianAt f x).det }
    Z.Finite ∧ Z.ncard ≤ (D + 1) ^ r := by
  intro Z
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hSZ, hScard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq ((D + 1) ^ r + 1)
    have hle := nonsingular_finset_card_le r D f hdeg S fun x hx => hSZ hx
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hfin]
  exact nonsingular_finset_card_le r D f hdeg hfin.toFinset fun x hx =>
    (hfin.mem_toFinset).mp hx

/-- Multivariable chain rule for `MvPolynomial.pderiv` applied to `MvPolynomial.bind₁`,
evaluated at `x`. -/
theorem eval_pderiv_bind₁ {k : Type*} [CommRing k] {m r : ℕ}
    (F : MvPolynomial (Fin m) k) (g : Fin m → MvPolynomial (Fin r) k)
    (x : Fin r → k) (j : Fin r) :
    MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.bind₁ g F)) =
      ∑ l : Fin m,
        MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) (MvPolynomial.pderiv l F) *
          MvPolynomial.eval x (MvPolynomial.pderiv j (g l)) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hbind : MvPolynomial.eval x (MvPolynomial.bind₁ g p) =
        MvPolynomial.eval (fun l => MvPolynomial.eval x (g l)) p := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X p₁ l h₁ => simp [h₁]
    simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.pderiv_X, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_zero,
      mul_ite, mul_one, mul_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, MvPolynomial.eval_X, hp, hbind,
      Finset.sum_mul]
    have hsum :
        ∑ l : Fin m,
          MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) (MvPolynomial.pderiv l p) *
            MvPolynomial.eval x (MvPolynomial.pderiv j (g l)) * MvPolynomial.eval x (g i) =
        ∑ l : Fin m,
          MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) (MvPolynomial.pderiv l p) *
            MvPolynomial.eval x (g i) * MvPolynomial.eval x (MvPolynomial.pderiv j (g l)) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]

end Nonsingular

end Compactness
