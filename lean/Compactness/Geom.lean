import Compactness.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Symplectic quadrangles and individual lower bounds

Formalization of Section 7 of `compactness.tex`: the classical symplectic
generalized quadrangle `W(E)` over a field `E` (vertex/edge counts, girth at
least 8, exclusion of point-oriented `H_m` in all characteristics, exclusion of
`H_m` and `J` in characteristic 2, exclusion of `K` in characteristic ≠ 2, and
the explicit dual-basis parametrization of line-oriented petals), together with
the resulting `Ω(n^{4/3})` individual and pair lower bounds.
-/

namespace Compactness

/-! ### Standard 4-dimensional symplectic space and `W(E)` -/

/-- Standard 4-dimensional coordinate vector space `E^4`. -/
abbrev V4 (E : Type*) := Fin 4 → E

/-- Standard nondegenerate alternating form on `E^4`:
`⟨(a, b), (a', b')⟩ = a · b' - a' · b`. -/
def sympForm {E : Type*} [CommRing E] (u v : V4 E) : E :=
  u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1

/-- Projective points of `W(E)`: 1-dimensional subspaces of `E^4`. -/
abbrev SympPt (E : Type*) [Field E] :=
  { P : Submodule E (V4 E) // Module.finrank E P = 1 }

/-- Totally isotropic projective lines of `W(E)`: 2-dimensional isotropic
subspaces of `E^4`. -/
abbrev SympLine (E : Type*) [Field E] :=
  { L : Submodule E (V4 E) //
    Module.finrank E L = 2 ∧ ∀ u ∈ L, ∀ v ∈ L, sympForm u v = 0 }

/-- Incidence bipartite graph between points and lines of `W(E)`. -/
def sympBip (E : Type*) [Field E] : BipGraph (SympPt E) (SympLine E) where
  adj P L := P.1 ≤ L.1

/-- Underlying simple graph of the symplectic generalized quadrangle `W(E)`. -/
def sympGraph (E : Type*) [Field E] : SimpleGraph (SympPt E ⊕ SympLine E) :=
  (sympBip E).toSimpleGraph

private instance instFiniteSubmoduleV4 (E : Type*) [Field E] [Fintype E] :
    Finite (Submodule E (V4 E)) :=
  Finite.of_injective (fun S : Submodule E (V4 E) => (S : Set (V4 E))) SetLike.coe_injective

noncomputable instance instFintypeSympPt (E : Type*) [Field E] [Fintype E] :
    Fintype (SympPt E) :=
  Fintype.ofFinite _

noncomputable instance instFintypeSympLine (E : Type*) [Field E] [Fintype E] :
    Fintype (SympLine E) :=
  Fintype.ofFinite _

/-! ### Basic bilinear algebra on `V4 E` -/

private lemma sympForm_self {E : Type*} [Field E] (u : V4 E) : sympForm u u = 0 := by
  simp only [sympForm]; ring

private lemma sympForm_skew {E : Type*} [Field E] (u v : V4 E) :
    sympForm v u = -sympForm u v := by
  simp only [sympForm]; ring

private lemma sympForm_add_left {E : Type*} [Field E] (u₁ u₂ v : V4 E) :
    sympForm (u₁ + u₂) v = sympForm u₁ v + sympForm u₂ v := by
  simp only [sympForm, Pi.add_apply]; ring

private lemma sympForm_add_right {E : Type*} [Field E] (u v₁ v₂ : V4 E) :
    sympForm u (v₁ + v₂) = sympForm u v₁ + sympForm u v₂ := by
  simp only [sympForm, Pi.add_apply]; ring

private lemma sympForm_sub_left {E : Type*} [Field E] (u₁ u₂ v : V4 E) :
    sympForm (u₁ - u₂) v = sympForm u₁ v - sympForm u₂ v := by
  simp only [sympForm, Pi.sub_apply]; ring

private lemma sympForm_neg_right {E : Type*} [Field E] (u v : V4 E) :
    sympForm u (-v) = -sympForm u v := by
  simp only [sympForm, Pi.neg_apply]; ring

private lemma sympForm_smul_left {E : Type*} [Field E] (c : E) (u v : V4 E) :
    sympForm (c • u) v = c * sympForm u v := by
  simp only [sympForm, Pi.smul_apply, smul_eq_mul]; ring

private lemma sympForm_smul_right {E : Type*} [Field E] (c : E) (u v : V4 E) :
    sympForm u (c • v) = c * sympForm u v := by
  simp only [sympForm, Pi.smul_apply, smul_eq_mul]; ring

private lemma sympForm_zero_left {E : Type*} [Field E] (v : V4 E) : sympForm 0 v = 0 := by
  simp only [sympForm, Pi.zero_apply]; ring

private lemma sympForm_zero_right {E : Type*} [Field E] (u : V4 E) : sympForm u 0 = 0 := by
  simp only [sympForm, Pi.zero_apply]; ring

private def sympBilin (E : Type*) [Field E] : V4 E →ₗ[E] Module.Dual E (V4 E) where
  toFun u :=
    { toFun := fun v => sympForm u v
      map_add' := sympForm_add_right u
      map_smul' := fun c v => sympForm_smul_right c u v }
  map_add' u₁ u₂ := LinearMap.ext (sympForm_add_left u₁ u₂)
  map_smul' c u := LinearMap.ext (sympForm_smul_left c u)

private lemma sympBilin_apply {E : Type*} [Field E] (u v : V4 E) :
    sympBilin E u v = sympForm u v := rfl

private lemma sympBilin_injective (E : Type*) [Field E] :
    Function.Injective (sympBilin E) := by
  intro u v huv
  have h : ∀ w : V4 E, sympForm u w = sympForm v w := fun w =>
    congrArg (fun f : Module.Dual E (V4 E) => f w) huv
  have h0 := h (Pi.single 2 1)
  have h1 := h (Pi.single 3 1)
  have h2 := h (Pi.single 0 1)
  have h3 := h (Pi.single 1 1)
  simp [sympForm] at h0 h1 h2 h3
  ext i
  fin_cases i <;> assumption

private lemma sympBilin_surjective (E : Type*) [Field E] :
    Function.Surjective (sympBilin E) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (sympBilin_injective E)
  exact Subspace.dual_finrank_eq.symm

/-- Symplectic orthogonal complement of a subspace of `E^4`. -/
private def sympOrth {E : Type*} [Field E] (S : Submodule E (V4 E)) : Submodule E (V4 E) where
  carrier := { v | ∀ u ∈ S, sympForm u v = 0 }
  add_mem' {v₁ v₂} h₁ h₂ u hu := by rw [sympForm_add_right, h₁ u hu, h₂ u hu, add_zero]
  zero_mem' u _ := sympForm_zero_right u
  smul_mem' c {v} hv u hu := by rw [sympForm_smul_right, hv u hu, mul_zero]

private lemma mem_sympOrth {E : Type*} [Field E] {S : Submodule E (V4 E)} {v : V4 E} :
    v ∈ sympOrth S ↔ ∀ u ∈ S, sympForm u v = 0 := Iff.rfl

private lemma finrank_V4 (E : Type*) [Field E] : Module.finrank E (V4 E) = 4 := by
  simp [V4]

private lemma finrank_sympOrth_add {E : Type*} [Field E] (S : Submodule E (V4 E)) :
    Module.finrank E (sympOrth S) + Module.finrank E S = 4 := by
  let res : V4 E →ₗ[E] Module.Dual E S :=
    S.subtype.dualMap.comp (sympBilin E)
  have hker : LinearMap.ker res = sympOrth S := by
    ext v
    simp only [LinearMap.mem_ker, res, LinearMap.comp_apply, mem_sympOrth]
    constructor
    · intro hv u hu
      have h := congrArg (fun f : Module.Dual E S => f ⟨u, hu⟩) hv
      simp only [LinearMap.dualMap_apply, Submodule.subtype_apply, sympBilin_apply,
        LinearMap.zero_apply] at h
      rw [sympForm_skew, h, neg_zero]
    · intro hv
      apply LinearMap.ext
      rintro ⟨u, hu⟩
      simp only [LinearMap.dualMap_apply, Submodule.subtype_apply, sympBilin_apply,
        LinearMap.zero_apply]
      rw [sympForm_skew, hv u hu, neg_zero]
  have hsurj_dual : Function.Surjective S.subtype.dualMap := fun f => f.exists_extend
  have hrange : LinearMap.range res = ⊤ :=
    LinearMap.range_eq_top.mpr (hsurj_dual.comp (sympBilin_surjective E))
  have hrk := LinearMap.finrank_range_add_finrank_ker res
  rw [hker, hrange, finrank_top, Subspace.dual_finrank_eq, finrank_V4, add_comm] at hrk
  exact hrk

private lemma finrank_le_two_of_isotropic {E : Type*} [Field E] (S : Submodule E (V4 E))
    (hS : ∀ u ∈ S, ∀ v ∈ S, sympForm u v = 0) : Module.finrank E S ≤ 2 := by
  have hle : S ≤ sympOrth S := fun v hv u hu => hS u hu v hv
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_sympOrth_add S
  omega

private lemma eq_zero_of_sympForm_eq_zero {E : Type*} [Field E] {u : V4 E}
    (hu : ∀ v : V4 E, sympForm u v = 0) : u = 0 := by
  apply sympBilin_injective E
  apply LinearMap.ext
  intro v
  simpa [sympBilin_apply] using hu v

private lemma sup_le_sympOrth {E : Type*} [Field E] {A B : Submodule E (V4 E)} :
    sympOrth (A ⊔ B) = sympOrth A ⊓ sympOrth B := by
  ext v
  simp only [mem_sympOrth, Submodule.mem_inf]
  constructor
  · intro hv
    exact ⟨fun u hu => hv u (Submodule.mem_sup_left hu),
      fun u hu => hv u (Submodule.mem_sup_right hu)⟩
  · rintro ⟨hA, hB⟩ u hu
    rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
    rw [sympForm_add_left, hA a ha, hB b hb, add_zero]

private lemma sympOrth_symm {E : Type*} [Field E] {A B : Submodule E (V4 E)}
    (h : A ≤ sympOrth B) : B ≤ sympOrth A := fun b hb a ha => by
  rw [sympForm_skew, h ha b hb, neg_zero]

/-! ### Elementary subspace helpers for points and lines -/

private lemma exists_ne_zero_of_finrank_one {E : Type*} [Field E]
    {P : Submodule E (V4 E)} (hP : Module.finrank E P = 1) :
    ∃ v : V4 E, v ∈ P ∧ v ≠ 0 := by
  have hne : P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hP
    omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private lemma eq_span_singleton_of_mem {E : Type*} [Field E]
    {P : Submodule E (V4 E)} (hP : Module.finrank E P = 1)
    {v : V4 E} (hv : v ∈ P) (hv0 : v ≠ 0) :
    P = Submodule.span E ({v} : Set (V4 E)) := by
  have hle : Submodule.span E ({v} : Set (V4 E)) ≤ P :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have hfr : Module.finrank E (Submodule.span E ({v} : Set (V4 E))) = 1 :=
    finrank_span_singleton hv0
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma span_pair_eq_sup {E : Type*} [Field E] (u v : V4 E) :
    Submodule.span E ({u, v} : Set (V4 E)) =
      Submodule.span E ({u} : Set (V4 E)) ⊔ Submodule.span E ({v} : Set (V4 E)) := by
  rw [Submodule.span_insert]

private lemma finrank_sup_eq_two_of_ne {E : Type*} [Field E] {P₁ P₂ : SympPt E}
    (hne : P₁ ≠ P₂) : Module.finrank E (↥(P₁.1 ⊔ P₂.1)) = 2 := by
  have hinf : P₁.1 ⊓ P₂.1 = ⊥ := by
    by_contra hbot
    have hpos : 0 < Module.finrank E (↥(P₁.1 ⊓ P₂.1)) := by
      let : Nontrivial ↥(P₁.1 ⊓ P₂.1) := Submodule.nontrivial_iff_ne_bot.mpr hbot
      exact Module.finrank_pos
    have hle1 := Submodule.finrank_mono (inf_le_left : P₁.1 ⊓ P₂.1 ≤ P₁.1)
    have hle2 := Submodule.finrank_mono (inf_le_right : P₁.1 ⊓ P₂.1 ≤ P₂.1)
    have heq1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : P₁.1 ⊓ P₂.1 ≤ P₁.1)
      (by have := P₁.2; omega)
    have heq2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : P₁.1 ⊓ P₂.1 ≤ P₂.1)
      (by have := P₂.2; omega)
    exact hne (Subtype.ext (heq1.symm.trans heq2))
  have h := Submodule.finrank_sup_add_finrank_inf_eq P₁.1 P₂.1
  rw [hinf, finrank_bot, P₁.2, P₂.2] at h
  omega

private lemma pt_sup_eq_line {E : Type*} [Field E] {P₁ P₂ : SympPt E} {L : SympLine E}
    (hne : P₁ ≠ P₂) (h1 : P₁.1 ≤ L.1) (h2 : P₂.1 ≤ L.1) :
    P₁.1 ⊔ P₂.1 = L.1 := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le h1 h2)
  rw [finrank_sup_eq_two_of_ne hne, L.2.1]

private lemma line_eq_of_two_pts {E : Type*} [Field E] {P₁ P₂ : SympPt E} {L₁ L₂ : SympLine E}
    (hne : P₁ ≠ P₂) (h11 : P₁.1 ≤ L₁.1) (h21 : P₂.1 ≤ L₁.1)
    (h12 : P₁.1 ≤ L₂.1) (h22 : P₂.1 ≤ L₂.1) : L₁ = L₂ :=
  Subtype.ext ((pt_sup_eq_line hne h11 h21).symm.trans (pt_sup_eq_line hne h12 h22))

private lemma pt_eq_of_two_lines {E : Type*} [Field E] {P₁ P₂ : SympPt E} {L₁ L₂ : SympLine E}
    (hne : L₁ ≠ L₂) (h11 : P₁.1 ≤ L₁.1) (h12 : P₁.1 ≤ L₂.1)
    (h21 : P₂.1 ≤ L₁.1) (h22 : P₂.1 ≤ L₂.1) : P₁ = P₂ := by
  by_contra hp
  exact hne (line_eq_of_two_pts hp h11 h21 h12 h22)

private lemma no_line_triangle {E : Type*} [Field E]
    {P₁ P₂ P₃ : SympPt E} {L₁ L₂ L₃ : SympLine E}
    (hP12 : P₁ ≠ P₂) (hP13 : P₁ ≠ P₃) (hL12 : L₁ ≠ L₂)
    (h1 : P₁.1 ≤ L₁.1) (h2 : P₂.1 ≤ L₁.1)
    (h3 : P₁.1 ≤ L₂.1) (h4 : P₃.1 ≤ L₂.1)
    (h5 : P₂.1 ≤ L₃.1) (h6 : P₃.1 ≤ L₃.1) : False := by
  let W := P₁.1 ⊔ P₂.1 ⊔ P₃.1
  have h12 : P₁.1 ≤ sympOrth P₂.1 := fun u hu v hv => L₁.2.2 v (h2 hv) u (h1 hu)
  have h13 : P₁.1 ≤ sympOrth P₃.1 := fun u hu v hv => L₂.2.2 v (h4 hv) u (h3 hu)
  have h23 : P₂.1 ≤ sympOrth P₃.1 := fun u hu v hv => L₃.2.2 v (h6 hv) u (h5 hu)
  have h11 : P₁.1 ≤ sympOrth P₁.1 := fun u hu v hv => L₁.2.2 v (h1 hv) u (h1 hu)
  have h22 : P₂.1 ≤ sympOrth P₂.1 := fun u hu v hv => L₁.2.2 v (h2 hv) u (h2 hu)
  have h33 : P₃.1 ≤ sympOrth P₃.1 := fun u hu v hv => L₂.2.2 v (h4 hv) u (h4 hu)
  have hW_iso : W ≤ sympOrth W := by
    simp only [W, sup_le_sympOrth]
    refine le_inf (le_inf ?_ ?_) ?_
    · exact sup_le (sup_le h11 (sympOrth_symm h12)) (sympOrth_symm h13)
    · exact sup_le (sup_le h12 h22) (sympOrth_symm h23)
    · exact sup_le (sup_le h13 h23) h33
  have hW_fr : Module.finrank E W ≤ 2 :=
    finrank_le_two_of_isotropic W (fun u hu v hv => hW_iso hv u hu)
  have hL1_le : L₁.1 ≤ W := by
    rw [← pt_sup_eq_line hP12 h1 h2]; exact le_sup_left
  have hL2_le : L₂.1 ≤ W := by
    rw [← pt_sup_eq_line hP13 h3 h4]
    exact sup_le (le_sup_of_le_left le_sup_left) le_sup_right
  have hW_eq1 := Submodule.eq_of_le_of_finrank_eq hL1_le
    (by have := Submodule.finrank_mono hL1_le; have := L₁.2.1; omega)
  have hW_eq2 := Submodule.eq_of_le_of_finrank_eq hL2_le
    (by have := Submodule.finrank_mono hL2_le; have := L₂.2.1; omega)
  exact hL12 (Subtype.ext (hW_eq1.trans hW_eq2.symm))

private lemma span_pair_finrank_two {E : Type*} [Field E] {u v : V4 E}
    (hu : u ≠ 0) (hv : v ≠ 0) (hne : ∀ c : E, c • u ≠ v) :
    Module.finrank E (Submodule.span E ({u, v} : Set (V4 E))) = 2 := by
  rw [span_pair_eq_sup]
  let Pu : SympPt E := ⟨Submodule.span E {u}, finrank_span_singleton hu⟩
  let Pv : SympPt E := ⟨Submodule.span E {v}, finrank_span_singleton hv⟩
  refine finrank_sup_eq_two_of_ne (P₁ := Pu) (P₂ := Pv) ?_
  intro heq
  have hv_mem : v ∈ Submodule.span E ({u} : Set (V4 E)) := by
    have : Pu.1 = Pv.1 := congrArg Subtype.val heq
    dsimp only [Pu, Pv] at this
    rw [this]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  exact hne c hc

private lemma line_eq_span_pair {E : Type*} [Field E] {L : Submodule E (V4 E)}
    (hL : Module.finrank E L = 2) {u v : V4 E}
    (hu : u ∈ L) (hv : v ∈ L) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hne : ∀ c : E, c • u ≠ v) :
    L = Submodule.span E ({u, v} : Set (V4 E)) := by
  have hle : Submodule.span E ({u, v} : Set (V4 E)) ≤ L := by
    rw [Submodule.span_le]
    rintro w (rfl | rfl) <;> assumption
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (by rw [span_pair_finrank_two hu0 hv0 hne, hL])).symm

/-- Two distinct lines joined by a third distinct line at two distinct points
are disjoint subspaces. -/
theorem sympLine_disjoint_of_transversal {E : Type*} [Field E]
    {y z u : SympLine E} {pUY pUZ : SympPt E}
    (hyz : y ≠ z) (huy : u ≠ y) (huz : u ≠ z)
    (hpUY_u : pUY.1 ≤ u.1) (hpUY_y : pUY.1 ≤ y.1)
    (hpUZ_u : pUZ.1 ≤ u.1) (hpUZ_z : pUZ.1 ≤ z.1)
    (hpne : pUY ≠ pUZ) : y.1 ⊓ z.1 = ⊥ := by
  by_contra hbot
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let p0 : SympPt E := ⟨Submodule.span E {w}, finrank_span_singleton hw0⟩
  have hp0_y : p0.1 ≤ y.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw.1)
  have hp0_z : p0.1 ≤ z.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw.2)
  by_cases h1 : p0 = pUY
  · rw [h1] at hp0_z
    exact huz (line_eq_of_two_pts hpne hpUY_u hpUZ_u hp0_z hpUZ_z)
  by_cases h2 : p0 = pUZ
  · rw [h2] at hp0_y
    exact huy (line_eq_of_two_pts hpne hpUY_u hpUZ_u hpUY_y hp0_y)
  exact no_line_triangle h1 h2 hyz hp0_y hpUY_y hp0_z hpUZ_z hpUY_u hpUZ_u

/-! ### Counting points, lines, degrees, and edges of `W(E)` -/

private lemma card_submodule_eq_pow {E : Type*} [Field E] [Fintype E]
    (W : Submodule E (V4 E)) [Fintype W] :
    Fintype.card W = Fintype.card E ^ Module.finrank E W := by
  let b := Module.finBasis E W
  simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr b.equivFun.toEquiv

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    [Fintype { x : α // x ≠ a }] :
    Fintype.card { x : α // x ≠ a } = Fintype.card α - 1 := by
  have h := Fintype.card_subtype_compl (fun x : α => x = a)
  have h1 : Fintype.card { x : α // x = a } = 1 := Fintype.card_unique
  rw [h1] at h
  exact (Fintype.card_congr (Equiv.refl _)).trans h

private lemma card_pts_le_mul {E : Type*} [Field E] [Fintype E]
    (W : Submodule E (V4 E)) [Fintype { P : SympPt E // P.1 ≤ W }] :
    Fintype.card { P : SympPt E // P.1 ≤ W } * (Fintype.card E - 1) =
      Fintype.card E ^ Module.finrank E W - 1 := by
  let : DecidableEq E := Classical.decEq E
  let : Fintype { v : V4 E // v ∈ W ∧ v ≠ 0 } := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  let : DecidableEq W := Classical.decEq _
  let rep : SympPt E → V4 E := fun P => (exists_ne_zero_of_finrank_one P.2).choose
  have hrep : ∀ P : SympPt E, rep P ∈ P.1 ∧ rep P ≠ 0 :=
    fun P => (exists_ne_zero_of_finrank_one P.2).choose_spec
  let f : (Σ _P : { P : SympPt E // P.1 ≤ W }, Eˣ) → { v : V4 E // v ∈ W ∧ v ≠ 0 } :=
    fun ⟨P, c⟩ => ⟨c.1 • rep P.1, W.smul_mem c.1 (P.2 (hrep P.1).1), smul_ne_zero c.ne_zero (hrep P.1).2⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨P₁, c₁⟩ ⟨P₂, c₂⟩ heq
      have hvec : c₁.1 • rep P₁.1 = c₂.1 • rep P₂.1 := congrArg Subtype.val heq
      have hsp1 := eq_span_singleton_of_mem P₁.1.2 (hrep P₁.1).1 (hrep P₁.1).2
      have hsp2 := eq_span_singleton_of_mem P₂.1.2 (hrep P₂.1).1 (hrep P₂.1).2
      have hP_eq : P₁ = P₂ := by
        apply Subtype.ext; apply Subtype.ext
        rw [hsp1, hsp2, ← Submodule.span_singleton_smul_eq c₁.isUnit (rep P₁.1),
          ← Submodule.span_singleton_smul_eq c₂.isUnit (rep P₂.1), hvec]
      subst hP_eq
      have hc : c₁.1 = c₂.1 := smul_left_injective E (hrep P₁.1).2 hvec
      exact Sigma.ext rfl (heq_of_eq (Units.ext hc))
    · rintro ⟨v, hvW, hv0⟩
      let P : SympPt E := ⟨Submodule.span E {v}, finrank_span_singleton hv0⟩
      have hPW : P.1 ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)
      have hv_mem : v ∈ P.1 := Submodule.subset_span rfl
      rw [eq_span_singleton_of_mem P.2 (hrep P).1 (hrep P).2] at hv_mem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hc; exact hv0 hc.symm
      exact ⟨⟨⟨P, hPW⟩, Units.mk0 c hc0⟩, Subtype.ext hc⟩
  have hcard1 := Fintype.card_congr (Equiv.ofBijective f hbij)
  rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_units] at hcard1
  let : DecidablePred (fun w : W => w ≠ 0) := Classical.decPred _
  let eW : { v : V4 E // v ∈ W ∧ v ≠ 0 } ≃ { w : W // w ≠ 0 } :=
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
      invFun := fun w => ⟨w.1.1, w.1.2, fun h => w.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard2 := Fintype.card_congr eW
  rw [card_subtype_ne (0 : W), card_submodule_eq_pow W] at hcard2
  exact hcard1.trans hcard2

/-- Number of projective points in `W(E)`: `(Q + 1)(Q^2 + 1)`. -/
theorem sympPt_card (E : Type*) [Field E] [Fintype E] :
    Fintype.card (SympPt E) = (Fintype.card E + 1) * (Fintype.card E ^ 2 + 1) := by
  let : Fintype { P : SympPt E // P.1 ≤ (⊤ : Submodule E (V4 E)) } := Fintype.ofFinite _
  have h := card_pts_le_mul (⊤ : Submodule E (V4 E))
  rw [finrank_top, finrank_V4] at h
  let e : SympPt E ≃ { P : SympPt E // P.1 ≤ (⊤ : Submodule E (V4 E)) } :=
    { toFun := fun P => ⟨P, le_top⟩
      invFun := fun P => P.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr e] at h
  set Q := Fintype.card E
  have hQ : 1 < Q := Fintype.one_lt_card
  have hQ4 : 1 ≤ Q ^ 4 := Nat.one_le_pow 4 Q (by omega)
  have hident : (Q + 1) * (Q ^ 2 + 1) * (Q - 1) = Q ^ 4 - 1 := by
    zify [show 1 ≤ Q by omega, hQ4]; ring
  exact Nat.eq_of_mul_eq_mul_right (by omega) (h.trans hident.symm)

/-- Every totally isotropic line contains `Q + 1` projective points. -/
theorem sympLine_pt_card {E : Type*} [Field E] [Fintype E] (L : SympLine E)
    [Fintype { P : SympPt E // P.1 ≤ L.1 }] :
    Fintype.card { P : SympPt E // P.1 ≤ L.1 } = Fintype.card E + 1 := by
  have h := card_pts_le_mul L.1
  rw [L.2.1] at h
  set Q := Fintype.card E
  have hQ : 1 < Q := Fintype.one_lt_card
  have hQ2 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q (by omega)
  have hident : (Q + 1) * (Q - 1) = Q ^ 2 - 1 := by
    zify [show 1 ≤ Q by omega, hQ2]; ring
  exact Nat.eq_of_mul_eq_mul_right (by omega) (h.trans hident.symm)

/-- Every projective point lies on `Q + 1` totally isotropic lines. -/
theorem sympPt_line_card {E : Type*} [Field E] [Fintype E] (P : SympPt E)
    [Fintype { L : SympLine E // P.1 ≤ L.1 }] :
    Fintype.card { L : SympLine E // P.1 ≤ L.1 } = Fintype.card E + 1 := by
  set Q := Fintype.card E
  have hQ : 1 < Q := Fintype.one_lt_card
  let : Fintype { P' : SympPt E // P'.1 ≤ sympOrth P.1 } := Fintype.ofFinite _
  let : Fintype { P' : SympPt E // P'.1 ≤ sympOrth P.1 ∧ P' ≠ P } := Fintype.ofFinite _
  have horth_fr : Module.finrank E (sympOrth P.1) = 3 := by
    have := finrank_sympOrth_add P.1; have := P.2; omega
  have horth_mul := card_pts_le_mul (sympOrth P.1)
  rw [horth_fr] at horth_mul
  have horth_card : Fintype.card { P' : SympPt E // P'.1 ≤ sympOrth P.1 } = Q ^ 2 + Q + 1 := by
    have hQ3 : 1 ≤ Q ^ 3 := Nat.one_le_pow 3 Q (by omega)
    have hident : (Q ^ 2 + Q + 1) * (Q - 1) = Q ^ 3 - 1 := by
      zify [show 1 ≤ Q by omega, hQ3]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) (horth_mul.trans hident.symm)
  have hP_orth : P.1 ≤ sympOrth P.1 := by
    obtain ⟨v, hv, hv0⟩ := exists_ne_zero_of_finrank_one P.2
    rw [eq_span_singleton_of_mem P.2 hv hv0]
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [sympForm_smul_left, sympForm_smul_right, sympForm_self, mul_zero, mul_zero]
  let : DecidableEq { P' : SympPt E // P'.1 ≤ sympOrth P.1 } := Classical.decEq _
  let eSub : { P' : SympPt E // P'.1 ≤ sympOrth P.1 ∧ P' ≠ P } ≃
      { x : { P' : SympPt E // P'.1 ≤ sympOrth P.1 } // x ≠ ⟨P, hP_orth⟩ } :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hne_card : Fintype.card { P' : SympPt E // P'.1 ≤ sympOrth P.1 ∧ P' ≠ P } =
      (Q + 1) * Q := by
    rw [Fintype.card_congr eSub, card_subtype_ne, horth_card]
    zify [show 1 ≤ Q ^ 2 + Q + 1 by omega]; ring
  let : ∀ L : { L : SympLine E // P.1 ≤ L.1 },
      Fintype { P' : SympPt E // P'.1 ≤ L.1.1 ∧ P' ≠ P } := fun _ => Fintype.ofFinite _
  let eFib : (Σ L : { L : SympLine E // P.1 ≤ L.1 },
      { P' : SympPt E // P'.1 ≤ L.1.1 ∧ P' ≠ P }) ≃
      { P' : SympPt E // P'.1 ≤ sympOrth P.1 ∧ P' ≠ P } :=
    { toFun := fun ⟨L, P'⟩ =>
        ⟨P'.1, fun v hv u hu => L.1.2.2 u (L.2 hu) v (P'.2.1 hv), P'.2.2⟩
      invFun := fun P' =>
        have hfr : Module.finrank E (↥(P.1 ⊔ P'.1.1)) = 2 :=
          finrank_sup_eq_two_of_ne P'.2.2.symm
        have hP'_self : P'.1.1 ≤ sympOrth P'.1.1 := by
          obtain ⟨v, hv, hv0⟩ := exists_ne_zero_of_finrank_one P'.1.2
          rw [eq_span_singleton_of_mem P'.1.2 hv hv0]
          intro x hx y hy
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [sympForm_smul_left, sympForm_smul_right, sympForm_self, mul_zero, mul_zero]
        have hiso : ∀ u ∈ P.1 ⊔ P'.1.1, ∀ v ∈ P.1 ⊔ P'.1.1, sympForm u v = 0 := by
          have hle : P.1 ⊔ P'.1.1 ≤ sympOrth (P.1 ⊔ P'.1.1) := by
            rw [sup_le_sympOrth]
            exact le_inf (sup_le hP_orth P'.2.1) (sup_le (sympOrth_symm P'.2.1) hP'_self)
          exact fun u hu v hv => hle hv u hu
        ⟨⟨⟨P.1 ⊔ P'.1.1, hfr, hiso⟩, le_sup_left⟩, ⟨P'.1, le_sup_right, P'.2.2⟩⟩
      left_inv := fun ⟨⟨⟨L₀, hL₀⟩, hPL⟩, ⟨p', hp'⟩⟩ => by
        have hL_eq : P.1 ⊔ p'.1 = L₀ := pt_sup_eq_line hp'.2.symm hPL hp'.1
        dsimp only at hL_eq ⊢
        subst hL_eq
        rfl
      right_inv := fun _ => rfl }
  have hfib_eq := Fintype.card_congr eFib
  rw [Fintype.card_sigma, hne_card] at hfib_eq
  have hsum_eq : ∀ L : { L : SympLine E // P.1 ≤ L.1 },
      Fintype.card { P' : SympPt E // P'.1 ≤ L.1.1 ∧ P' ≠ P } = Q := by
    intro L
    let : Fintype { P' : SympPt E // P'.1 ≤ L.1.1 } := Fintype.ofFinite _
    let : DecidableEq { P' : SympPt E // P'.1 ≤ L.1.1 } := Classical.decEq _
    let eL : { P' : SympPt E // P'.1 ≤ L.1.1 ∧ P' ≠ P } ≃
        { x : { P' : SympPt E // P'.1 ≤ L.1.1 } // x ≠ ⟨P, L.2⟩ } :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eL, card_subtype_ne, sympLine_pt_card L.1]
    omega
  simp_rw [hsum_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hfib_eq
  exact Nat.eq_of_mul_eq_mul_right (by omega) hfib_eq

private lemma card_incidences (E : Type*) [Field E] [Fintype E]
    [Fintype { p : SympPt E × SympLine E // p.1.1 ≤ p.2.1 }] :
    Fintype.card { p : SympPt E × SympLine E // p.1.1 ≤ p.2.1 } =
      (Fintype.card E + 1) ^ 2 * (Fintype.card E ^ 2 + 1) := by
  let : ∀ P : SympPt E, Fintype { L : SympLine E // P.1 ≤ L.1 } := fun _ => Fintype.ofFinite _
  let e : { p : SympPt E × SympLine E // p.1.1 ≤ p.2.1 } ≃
      Σ P : SympPt E, { L : SympLine E // P.1 ≤ L.1 } :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [sympPt_line_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, sympPt_card]
  ring

/-- Number of totally isotropic lines in `W(E)`: `(Q + 1)(Q^2 + 1)`. -/
theorem sympLine_card (E : Type*) [Field E] [Fintype E] :
    Fintype.card (SympLine E) = (Fintype.card E + 1) * (Fintype.card E ^ 2 + 1) := by
  let : Fintype { p : SympPt E × SympLine E // p.1.1 ≤ p.2.1 } := Fintype.ofFinite _
  let : ∀ L : SympLine E, Fintype { P : SympPt E // P.1 ≤ L.1 } := fun _ => Fintype.ofFinite _
  let e : { p : SympPt E × SympLine E // p.1.1 ≤ p.2.1 } ≃
      Σ L : SympLine E, { P : SympPt E // P.1 ≤ L.1 } :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun x => ⟨(x.2.1, x.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [card_incidences, Fintype.card_sigma] at h
  simp_rw [sympLine_pt_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card E + 1) (by rw [← h]; ring)

/-- Number of edges in `W(E)`: `(Q + 1)^2 (Q^2 + 1)`. -/
theorem sympGraph_edgeCount (E : Type*) [Field E] [Fintype E] :
    (sympGraph E).edgeSet.ncard = (Fintype.card E + 1) ^ 2 * (Fintype.card E ^ 2 + 1) := by
  let : Fintype { p : SympPt E × SympLine E // p.1.1 ≤ p.2.1 } := Fintype.ofFinite _
  let f : { p : SympPt E × SympLine E // p.1.1 ≤ p.2.1 } → (sympGraph E).edgeSet :=
    fun p => ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), p.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨P₁, L₁⟩, _⟩ ⟨⟨P₂, L₂⟩, _⟩ heq
      have hs : s(Sum.inl P₁, Sum.inr L₁) = s(Sum.inl P₂, Sum.inr L₂) :=
        congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · cases h1
    · rintro ⟨e, he⟩
      refine Sym2.ind (fun u v huv => ?_) e he
      rcases u with P | L <;> rcases v with P' | L'
      · cases huv
      · exact ⟨⟨(P, L'), huv⟩, rfl⟩
      · exact ⟨⟨(P', L), huv⟩, Subtype.ext (Sym2.eq_swap)⟩
      · cases huv
  have hcard : Nat.card { p : SympPt E × SympLine E // p.1.1 ≤ p.2.1 } =
      Nat.card (sympGraph E).edgeSet := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [← Nat.card_coe_set_eq, ← hcard, Nat.card_eq_fintype_card, card_incidences]

/-! ### Girth at least 8 and `C_6`-freeness -/

private lemma adj_symp_inl_iff {E : Type*} [Field E] {P : SympPt E} {w : SympPt E ⊕ SympLine E} :
    (sympGraph E).Adj (Sum.inl P) w ↔ ∃ L : SympLine E, w = Sum.inr L ∧ P.1 ≤ L.1 := by
  rcases w with P' | L
  · simp [sympGraph, BipGraph.toSimpleGraph]
  · simp [sympGraph, BipGraph.toSimpleGraph, sympBip]

private lemma adj_symp_inr_iff {E : Type*} [Field E] {L : SympLine E} {w : SympPt E ⊕ SympLine E} :
    (sympGraph E).Adj (Sum.inr L) w ↔ ∃ P : SympPt E, w = Sum.inl P ∧ P.1 ≤ L.1 := by
  rcases w with P | L'
  · simp [sympGraph, BipGraph.toSimpleGraph, sympBip]
  · simp [sympGraph, BipGraph.toSimpleGraph]

private lemma bip_walk_even_of_closed {V₁ V₂ : Type*} {G : BipGraph V₁ V₂} :
    ∀ {u v : V₁ ⊕ V₂} (p : G.toSimpleGraph.Walk u v),
      (u.isLeft = v.isLeft ↔ Even p.length)
  | _, _, .nil => by simp
  | .inl _, _, .cons (v := .inl _) h _ => by simp [BipGraph.toSimpleGraph] at h
  | .inr _, _, .cons (v := .inr _) h _ => by simp [BipGraph.toSimpleGraph] at h
  | .inl _, w, .cons (v := .inr _) _ p => by
    have ih := bip_walk_even_of_closed p
    cases w <;> simp_all [Nat.even_add_one]
  | .inr _, w, .cons (v := .inl _) _ p => by
    have ih := bip_walk_even_of_closed p
    cases w <;> simp_all [Nat.even_add_one]

/-- `W(E)` has girth at least 8. -/
theorem sympGraph_girth_ge_8 (E : Type*) [Field E] : GirthAtLeast (sympGraph E) 8 := by
  intro v p hp
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hev : Even p.length := (bip_walk_even_of_closed (G := sympBip E) p).mp rfl
  rcases hev with ⟨k, hk⟩
  by_contra hlt
  have hlen : p.length = 4 ∨ p.length = 6 := by omega
  have hnd := hp.support_nodup
  rcases hlen with h4 | h6
  · cases p with
    | nil => simp at h4
    | cons h01 p1 =>
      cases p1 with
      | nil => simp at h4
      | cons h12 p2 =>
        cases p2 with
        | nil => simp at h4
        | cons h23 p3 =>
          cases p3 with
          | nil => simp at h4
          | cons h30 p4 =>
            cases p4 with
            | cons _ _ => simp at h4
            | nil =>
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or] at hnd
              rcases v with P0 | L0
              · rename_i v1 v2 v3
                rcases v1 with _ | L1; · cases h01
                rcases v2 with P2 | _; swap; · cases h12
                rcases v3 with _ | L3; · cases h23
                have hP : P0 ≠ P2 := fun h => hnd.2.1.2 (by simp [h])
                have hL : L1 ≠ L3 := fun h => hnd.1.2.1 (by simp [h])
                exact hL (line_eq_of_two_pts hP h01 h12 h30 h23)
              · rename_i v1 v2 v3
                rcases v1 with P1 | _; swap; · cases h01
                rcases v2 with _ | L2; · cases h12
                rcases v3 with P3 | _; swap; · cases h23
                have hP : P1 ≠ P3 := fun h => hnd.1.2.1 (by simp [h])
                have hL : L0 ≠ L2 := fun h => hnd.2.1.2 (by simp [h])
                exact hL (line_eq_of_two_pts hP h01 h30 h12 h23)
  · cases p with
    | nil => simp at h6
    | cons h01 p1 =>
      cases p1 with
      | nil => simp at h6
      | cons h12 p2 =>
        cases p2 with
        | nil => simp at h6
        | cons h23 p3 =>
          cases p3 with
          | nil => simp at h6
          | cons h34 p4 =>
            cases p4 with
            | nil => simp at h6
            | cons h45 p5 =>
              cases p5 with
              | nil => simp at h6
              | cons h50 p6 =>
                cases p6 with
                | cons _ _ => simp at h6
                | nil =>
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_or] at hnd
                  rename_i v1 v2 v3 v4 v5
                  rcases v with P0 | L0
                  · rcases v1 with _ | L1; · cases h01
                    rcases v2 with P2 | _; swap; · cases h12
                    rcases v3 with _ | L3; · cases h23
                    rcases v4 with P4 | _; swap; · cases h34
                    rcases v5 with _ | L5; · cases h45
                    exact no_line_triangle
                      (P₁ := P0) (P₂ := P2) (P₃ := P4) (L₁ := L1) (L₂ := L5) (L₃ := L3)
                      (fun h => hnd.2.1.2.2.2 (by simp [h]))
                      (fun h => hnd.2.2.2.1.2 (by simp [h]))
                      (fun h => hnd.1.2.2.2.1 (by simp [h]))
                      h01 h12 h50 h45 h23 h34
                  · rcases v1 with P1 | _; swap; · cases h01
                    rcases v2 with _ | L2; · cases h12
                    rcases v3 with P3 | _; swap; · cases h23
                    rcases v4 with _ | L4; · cases h34
                    rcases v5 with P5 | _; swap; · cases h45
                    exact no_line_triangle
                      (P₁ := P1) (P₂ := P3) (P₃ := P5) (L₁ := L2) (L₂ := L0) (L₃ := L4)
                      (fun h => hnd.1.2.1 (by simp [h]))
                      (fun h => hnd.1.2.2.2.1 (by simp [h]))
                      (fun h => hnd.2.1.2.2.2 (by simp [h]))
                      h12 h23 h01 h50 h34 h45

/-- `W(E)` is `C_6`-free. -/
theorem sympGraph_C6_free (E : Type*) [Field E] : IsHFree cycle6 (sympGraph E) := by
  refine ⟨fun φ => ?_⟩
  have h01 : (sympGraph E).Adj (φ 0) (φ 1) := φ.toHom.map_rel (Or.inl (by decide))
  have h12 : (sympGraph E).Adj (φ 1) (φ 2) := φ.toHom.map_rel (Or.inl (by decide))
  have h23 : (sympGraph E).Adj (φ 2) (φ 3) := φ.toHom.map_rel (Or.inl (by decide))
  have h34 : (sympGraph E).Adj (φ 3) (φ 4) := φ.toHom.map_rel (Or.inl (by decide))
  have h45 : (sympGraph E).Adj (φ 4) (φ 5) := φ.toHom.map_rel (Or.inl (by decide))
  have h50 : (sympGraph E).Adj (φ 5) (φ 0) := φ.toHom.map_rel (Or.inl (by decide))
  have hne : ∀ a b : Fin 6, a ≠ b → φ a ≠ φ b := fun _ _ h heq => h (φ.injective heq)
  rcases hφ0 : φ 0 with P0 | L0
  · obtain ⟨L1, hφ1, e01⟩ := adj_symp_inl_iff.mp (hφ0 ▸ h01)
    obtain ⟨P2, hφ2, e12⟩ := adj_symp_inr_iff.mp (hφ1 ▸ h12)
    obtain ⟨L3, hφ3, e23⟩ := adj_symp_inl_iff.mp (hφ2 ▸ h23)
    obtain ⟨P4, hφ4, e34⟩ := adj_symp_inr_iff.mp (hφ3 ▸ h34)
    obtain ⟨L5, hφ5, e45⟩ := adj_symp_inl_iff.mp (hφ4 ▸ h45)
    obtain ⟨L5', hφ5', e50⟩ := adj_symp_inl_iff.mp (hφ0 ▸ h50.symm)
    have hL5_eq : L5 = L5' := Sum.inr.inj (hφ5.symm.trans hφ5'); subst L5'
    exact no_line_triangle
      (P₁ := P0) (P₂ := P2) (P₃ := P4) (L₁ := L1) (L₂ := L5) (L₃ := L3)
      (fun h => hne 0 2 (by decide) (by simp [hφ0, hφ2, h]))
      (fun h => hne 0 4 (by decide) (by simp [hφ0, hφ4, h]))
      (fun h => hne 1 5 (by decide) (by simp [hφ1, hφ5, h]))
      e01 e12 e50 e45 e23 e34
  · obtain ⟨P1, hφ1, e01⟩ := adj_symp_inr_iff.mp (hφ0 ▸ h01)
    obtain ⟨L2, hφ2, e12⟩ := adj_symp_inl_iff.mp (hφ1 ▸ h12)
    obtain ⟨P3, hφ3, e23⟩ := adj_symp_inr_iff.mp (hφ2 ▸ h23)
    obtain ⟨L4, hφ4, e34⟩ := adj_symp_inl_iff.mp (hφ3 ▸ h34)
    obtain ⟨P5, hφ5, e45⟩ := adj_symp_inr_iff.mp (hφ4 ▸ h45)
    obtain ⟨P5', hφ5', e50⟩ := adj_symp_inr_iff.mp (hφ0 ▸ h50.symm)
    have hP5_eq : P5 = P5' := Sum.inl.inj (hφ5.symm.trans hφ5'); subst P5'
    exact no_line_triangle
      (P₁ := P1) (P₂ := P3) (P₃ := P5) (L₁ := L2) (L₂ := L0) (L₃ := L4)
      (fun h => hne 1 3 (by decide) (by simp [hφ1, hφ3, h]))
      (fun h => hne 1 5 (by decide) (by simp [hφ1, hφ5, h]))
      (fun h => hne 2 0 (by decide) (by simp [hφ2, hφ0, h]))
      e12 e23 e01 e50 e34 e45

/-! ### Point-oriented `S_2` constraint and exclusion of point-oriented `H_m` -/

private lemma pt_noniso_of_common_nbr_distinct_lines {E : Type*} [Field E]
    {u y z : SympPt E} {mY mZ : SympLine E}
    (hyz : y ≠ z) (huy : u ≠ y) (huz : u ≠ z) (hm : mY ≠ mZ)
    (huY : u.1 ≤ mY.1) (hyY : y.1 ≤ mY.1)
    (huZ : u.1 ≤ mZ.1) (hzZ : z.1 ≤ mZ.1) :
    ¬ (∀ a ∈ y.1 ⊔ z.1, ∀ b ∈ y.1 ⊔ z.1, sympForm a b = 0) := by
  intro hiso
  let L : SympLine E := ⟨y.1 ⊔ z.1, finrank_sup_eq_two_of_ne hyz, hiso⟩
  exact no_line_triangle (P₁ := u) (P₂ := y) (P₃ := z) (L₁ := mY) (L₂ := mZ) (L₃ := L)
    huy huz hm huY hyY huZ hzZ le_sup_left le_sup_right

private lemma pt_le_span_of_two_centres {E : Type*} [Field E]
    {x y z u v : SympPt E}
    {lux luy luz lvx lvy lvz : SympLine E}
    (hyz : y ≠ z) (huv : u ≠ v)
    (h1 : u.1 ≤ lux.1) (h2 : x.1 ≤ lux.1)
    (h3 : u.1 ≤ luy.1) (h4 : y.1 ≤ luy.1)
    (h5 : u.1 ≤ luz.1) (h6 : z.1 ≤ luz.1)
    (h7 : v.1 ≤ lvx.1) (h8 : x.1 ≤ lvx.1)
    (h9 : v.1 ≤ lvy.1) (h10 : y.1 ≤ lvy.1)
    (h11 : v.1 ≤ lvz.1) (h12 : z.1 ≤ lvz.1) :
    x.1 ≤ y.1 ⊔ z.1 := by
  have horth : ∀ {p : SympPt E} {lu lv : SympLine E},
      u.1 ≤ lu.1 → p.1 ≤ lu.1 → v.1 ≤ lv.1 → p.1 ≤ lv.1 → p.1 ≤ sympOrth (u.1 ⊔ v.1) := by
    intro p lu lv a b c d
    rw [sup_le_sympOrth]
    exact le_inf (fun w hw t ht => lu.2.2 t (a ht) w (b hw))
      (fun w hw t ht => lv.2.2 t (c ht) w (d hw))
  have hx : x.1 ≤ sympOrth (u.1 ⊔ v.1) := horth h1 h2 h7 h8
  have hy : y.1 ≤ sympOrth (u.1 ⊔ v.1) := horth h3 h4 h9 h10
  have hz : z.1 ≤ sympOrth (u.1 ⊔ v.1) := horth h5 h6 h11 h12
  have hfr_uv : Module.finrank E (↥(u.1 ⊔ v.1)) = 2 := finrank_sup_eq_two_of_ne huv
  have hfr_o : Module.finrank E (sympOrth (u.1 ⊔ v.1)) = 2 := by
    have := finrank_sympOrth_add (u.1 ⊔ v.1); omega
  have heq : y.1 ⊔ z.1 = sympOrth (u.1 ⊔ v.1) :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hy hz) (by rw [finrank_sup_eq_two_of_ne hyz, hfr_o])
  exact heq ▸ hx

private lemma two_pts_not_in_noniso_and_line {E : Type*} [Field E]
    {x₀ x₁ y z : SympPt E} {lam : SympLine E}
    (hxne : x₀ ≠ x₁) (hyz : y ≠ z)
    (hnoniso : ¬ (∀ a ∈ y.1 ⊔ z.1, ∀ b ∈ y.1 ⊔ z.1, sympForm a b = 0))
    (hx0_yz : x₀.1 ≤ y.1 ⊔ z.1) (hx1_yz : x₁.1 ≤ y.1 ⊔ z.1)
    (hx0_l : x₀.1 ≤ lam.1) (hx1_l : x₁.1 ≤ lam.1) : False := by
  have heq : x₀.1 ⊔ x₁.1 = y.1 ⊔ z.1 :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hx0_yz hx1_yz)
      (by rw [finrank_sup_eq_two_of_ne hxne, finrank_sup_eq_two_of_ne hyz])
  have hle : y.1 ⊔ z.1 ≤ lam.1 := heq ▸ sup_le hx0_l hx1_l
  exact hnoniso (fun a ha b hb => lam.2.2 a (hle ha) b (hle hb))

/-- In any characteristic and for any `m ≥ 2`, `W(E)` contains no copy of `H_m`
sending `coreY` (and hence the core bases, centres, and third bases) to points. -/
theorem sympGraph_no_Hm_point_bases {E : Type*} [Field E] {m : ℕ} (hm : 2 ≤ m)
    (φ : (graphH m).Copy (sympGraph E)) {y : SympPt E}
    (hy : φ HVert.coreY = Sum.inl y) : False := by
  have hadj : ∀ a b : HVert m, hDir a b → (sympGraph E).Adj (φ a) (φ b) :=
    fun _ _ h => φ.toHom.map_rel (Or.inl h)
  have hne : ∀ a b : HVert m, a ≠ b → φ a ≠ φ b := fun _ _ h heq => h (φ.injective heq)
  obtain ⟨mY, hmY, hy_mY⟩ := adj_symp_inl_iff.mp (by
    rw [← hy]; exact SimpleGraph.Adj.symm (hadj .coreMidY .coreY trivial))
  obtain ⟨u, hu, hu_mY⟩ := adj_symp_inr_iff.mp (by
    rw [← hmY]; exact SimpleGraph.Adj.symm (hadj .coreU .coreMidY trivial))
  obtain ⟨mZ, hmZ, hu_mZ⟩ := adj_symp_inl_iff.mp (by
    rw [← hu]; exact hadj .coreU .coreMidZ trivial)
  obtain ⟨z, hz, hz_mZ⟩ := adj_symp_inr_iff.mp (by
    rw [← hmZ]; exact hadj .coreMidZ .coreZ trivial)
  obtain ⟨lam, hlam, hu_lam⟩ := adj_symp_inl_iff.mp (by
    rw [← hu]; exact hadj .coreU .coreLam trivial)
  have hyz : y ≠ z := fun h => hne .coreY .coreZ (by simp) (by simp [hy, hz, h])
  have huy : u ≠ y := fun h => hne .coreU .coreY (by simp) (by simp [hu, hy, h])
  have huz : u ≠ z := fun h => hne .coreU .coreZ (by simp) (by simp [hu, hz, h])
  have hmne : mY ≠ mZ := fun h => hne .coreMidY .coreMidZ (by simp) (by simp [hmY, hmZ, h])
  have hnoniso := pt_noniso_of_common_nbr_distinct_lines hyz huy huz hmne hu_mY hy_mY hu_mZ hz_mZ
  have hpetal : ∀ i : Fin m, ∃ x : SympPt E,
      φ (HVert.petalX i) = Sum.inl x ∧ x.1 ≤ y.1 ⊔ z.1 ∧ x.1 ≤ lam.1 := by
    intro i
    obtain ⟨pY, hpY, hy_pY⟩ := adj_symp_inl_iff.mp (by
      rw [← hy]; exact SimpleGraph.Adj.symm (hadj (.petalMidY i) .coreY trivial))
    obtain ⟨v, hv, hv_pY⟩ := adj_symp_inr_iff.mp (by
      rw [← hpY]; exact SimpleGraph.Adj.symm (hadj (.petalV i) (.petalMidY i) rfl))
    obtain ⟨pZ, hpZ, hv_pZ⟩ := adj_symp_inl_iff.mp (by
      rw [← hv]; exact hadj (.petalV i) (.petalMidZ i) rfl)
    obtain ⟨z', hz', hz'_pZ⟩ := adj_symp_inr_iff.mp (by
      rw [← hpZ]; exact hadj (.petalMidZ i) .coreZ trivial)
    have hz_eq : z' = z := Sum.inl.inj (hz'.symm.trans hz)
    subst hz_eq
    obtain ⟨pC, hpC, hv_pC⟩ := adj_symp_inl_iff.mp (by
      rw [← hv]; exact hadj (.petalV i) (.petalC i) rfl)
    obtain ⟨x, hx, hx_pC⟩ := adj_symp_inr_iff.mp (by
      rw [← hpC]; exact hadj (.petalC i) (.petalX i) rfl)
    obtain ⟨lam', hlam', hx_lam'⟩ := adj_symp_inl_iff.mp (by
      rw [← hx]; exact hadj (.petalX i) .coreLam trivial)
    have hlam_eq : lam' = lam := Sum.inr.inj (hlam'.symm.trans hlam)
    subst hlam_eq
    have huv : u ≠ v := fun h => hne .coreU (.petalV i) (by simp) (by simp [hu, hv, h])
    exact ⟨x, hx, pt_le_span_of_two_centres hyz huv hu_lam hx_lam' hu_mY hy_mY hu_mZ hz_mZ
      hv_pC hx_pC hv_pY hy_pY hv_pZ hz'_pZ, hx_lam'⟩
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  obtain ⟨x0, hx0, hx0_yz, hx0_l⟩ := hpetal i0
  obtain ⟨x1, hx1, hx1_yz, hx1_l⟩ := hpetal i1
  have hxne : x0 ≠ x1 := fun h =>
    hne (.petalX i0) (.petalX i1) (by simp [i0, i1]) (by simp [hx0, hx1, h])
  exact two_pts_not_in_noniso_and_line hxne hyz hnoniso hx0_yz hx1_yz hx0_l hx1_l

/-! ### Dual symplectic bases and explicit petal parametrization -/

/-- A symplectic (Darboux) basis `(e1, e2, f1, f2)` of `V4 E` with
`⟨e_i, f_j⟩ = δ_{ij}` and `⟨e_i, e_j⟩ = ⟨f_i, f_j⟩ = 0`. -/
structure SympBasis (E : Type*) [Field E] where
  e1 : V4 E
  e2 : V4 E
  f1 : V4 E
  f2 : V4 E
  e1_f1 : sympForm e1 f1 = 1
  e2_f2 : sympForm e2 f2 = 1
  e1_e2 : sympForm e1 e2 = 0
  e1_f2 : sympForm e1 f2 = 0
  e2_f1 : sympForm e2 f1 = 0
  f1_f2 : sympForm f1 f2 = 0

/-- Linear combination `a1 • e1 + a2 • e2 + b1 • f1 + b2 • f2` in a symplectic basis. -/
def SympBasis.combo {E : Type*} [Field E] (B : SympBasis E) (a1 a2 b1 b2 : E) : V4 E :=
  a1 • B.e1 + a2 • B.e2 + b1 • B.f1 + b2 • B.f2

/-- The alternating form in symplectic-basis coordinates. -/
theorem SympBasis.sympForm_combo {E : Type*} [Field E] (B : SympBasis E)
    (a1 a2 b1 b2 a1' a2' b1' b2' : E) :
    sympForm (B.combo a1 a2 b1 b2) (B.combo a1' a2' b1' b2') =
      a1 * b1' + a2 * b2' - b1 * a1' - b2 * a2' := by
  simp only [SympBasis.combo, sympForm_add_left, sympForm_add_right,
    sympForm_smul_left, sympForm_smul_right, sympForm_self,
    B.e1_f1, B.e2_f2, B.e1_e2, B.e1_f2, B.e2_f1, B.f1_f2,
    sympForm_skew B.e1 B.e2, sympForm_skew B.e1 B.f1, sympForm_skew B.e1 B.f2,
    sympForm_skew B.e2 B.f1, sympForm_skew B.e2 B.f2, sympForm_skew B.f1 B.f2]
  ring

/-- A linear combination in a symplectic basis vanishes iff all four coordinates vanish. -/
theorem SympBasis.combo_eq_zero_iff {E : Type*} [Field E] (B : SympBasis E)
    {a1 a2 b1 b2 : E} :
    B.combo a1 a2 b1 b2 = 0 ↔ a1 = 0 ∧ a2 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
  constructor
  · intro h
    have hpair : ∀ x1 x2 y1 y2 : E, a1 * y1 + a2 * y2 - b1 * x1 - b2 * x2 = 0 := by
      intro x1 x2 y1 y2
      rw [← B.sympForm_combo, h, sympForm_zero_left]
    have h1 := hpair 0 0 1 0
    have h2 := hpair 0 0 0 1
    have h3 := hpair 1 0 0 0
    have h4 := hpair 0 1 0 0
    refine ⟨by linear_combination h1, by linear_combination h2,
      by linear_combination -h3, by linear_combination -h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [SympBasis.combo]

/-- Coordinate uniqueness in a symplectic basis. -/
theorem SympBasis.combo_inj {E : Type*} [Field E] (B : SympBasis E)
    {a1 a2 b1 b2 a1' a2' b1' b2' : E} :
    B.combo a1 a2 b1 b2 = B.combo a1' a2' b1' b2' ↔
      a1 = a1' ∧ a2 = a2' ∧ b1 = b1' ∧ b2 = b2' := by
  constructor
  · intro h
    have hsub : B.combo (a1 - a1') (a2 - a2') (b1 - b1') (b2 - b2') = 0 := by
      have : B.combo (a1 - a1') (a2 - a2') (b1 - b1') (b2 - b2') =
          B.combo a1 a2 b1 b2 - B.combo a1' a2' b1' b2' := by
        simp only [SympBasis.combo]; module
      rw [this, h, sub_self]
    rcases B.combo_eq_zero_iff.mp hsub with ⟨h1, h2, h3, h4⟩
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, sub_eq_zero.mp h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Change-of-basis linear equivalence from standard coordinates to `B`. -/
noncomputable def SympBasis.toLinEquiv {E : Type*} [Field E] (B : SympBasis E) :
    V4 E ≃ₗ[E] V4 E :=
  LinearEquiv.ofInjectiveEndo
    { toFun := fun v => B.combo (v 0) (v 1) (v 2) (v 3)
      map_add' := fun u v => by simp only [SympBasis.combo, Pi.add_apply]; module
      map_smul' := fun c v => by simp only [SympBasis.combo, Pi.smul_apply, RingHom.id_apply]; module }
    (fun u v huv => by
      rcases B.combo_inj.mp huv with ⟨h0, h1, h2, h3⟩
      ext i; fin_cases i <;> assumption)

private lemma exists_dual_in_comp {E : Type*} [Field E] {y z : SympLine E}
    (hyz : y.1 ⊓ z.1 = ⊥) {v : V4 E} (hv : v ∈ y.1) (hv0 : v ≠ 0) :
    ∃ w ∈ z.1, sympForm v w = 1 := by
  have htop : y.1 ⊔ z.1 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq y.1 z.1
    rw [hyz, finrank_bot, y.2.1, z.2.1] at h
    rw [finrank_V4]; omega
  have hex : ∃ w ∈ z.1, sympForm v w ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    apply eq_zero_of_sympForm_eq_zero
    intro x
    have hx : x ∈ y.1 ⊔ z.1 := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [sympForm_add_right, y.2.2 v hv a ha, hall b hb, add_zero]
  obtain ⟨w, hw, hvw⟩ := hex
  refine ⟨(sympForm v w)⁻¹ • w, z.1.smul_mem _ hw, ?_⟩
  rw [sympForm_smul_right, inv_mul_cancel₀ hvw]

/-- Existence of a dual symplectic basis adapted to a line-oriented core
`(y, z, u, lam, pUY, pUZ)` with `y ⊓ z = ⊥`. -/
theorem exists_core_symp_basis {E : Type*} [Field E]
    {y z u : SympLine E} {lam pUY pUZ : SympPt E}
    (hyz : y.1 ⊓ z.1 = ⊥)
    (hpUY_u : pUY.1 ≤ u.1) (hpUY_y : pUY.1 ≤ y.1)
    (hpUZ_u : pUZ.1 ≤ u.1) (hpUZ_z : pUZ.1 ≤ z.1)
    (hlam_u : lam.1 ≤ u.1) (hlam_Y : lam ≠ pUY) (hlam_Z : lam ≠ pUZ) :
    ∃ (B : SympBasis E) (κ : E), κ ≠ 0 ∧
      y.1 = Submodule.span E ({B.e1, B.e2} : Set (V4 E)) ∧
      z.1 = Submodule.span E ({B.f1, B.f2} : Set (V4 E)) ∧
      u.1 = Submodule.span E ({B.e2, B.f1} : Set (V4 E)) ∧
      lam.1 = Submodule.span E ({B.e2 + κ • B.f1} : Set (V4 E)) ∧
      pUY.1 = Submodule.span E ({B.e2} : Set (V4 E)) ∧
      pUZ.1 = Submodule.span E ({B.f1} : Set (V4 E)) := by
  obtain ⟨e2, he2_p, he2_0⟩ := exists_ne_zero_of_finrank_one pUY.2
  obtain ⟨f1, hf1_p, hf1_0⟩ := exists_ne_zero_of_finrank_one pUZ.2
  have he2_y : e2 ∈ y.1 := hpUY_y he2_p
  have hf1_z : f1 ∈ z.1 := hpUZ_z hf1_p
  have he2_f1 : sympForm e2 f1 = 0 := u.2.2 e2 (hpUY_u he2_p) f1 (hpUZ_u hf1_p)
  obtain ⟨f2, hf2_z, he2_f2⟩ := exists_dual_in_comp hyz he2_y he2_0
  have hzy : z.1 ⊓ y.1 = ⊥ := by rw [inf_comm]; exact hyz
  obtain ⟨e1', he1'_y, hf1_e1'⟩ := exists_dual_in_comp hzy hf1_z hf1_0
  let e10 : V4 E := -e1'
  have he10_y : e10 ∈ y.1 := y.1.neg_mem he1'_y
  have he10_f1 : sympForm e10 f1 = 1 := by
    rw [sympForm_skew, sympForm_neg_right, hf1_e1', neg_neg]
  let e1 : V4 E := e10 - sympForm e10 f2 • e2
  have he1_y : e1 ∈ y.1 := y.1.sub_mem he10_y (y.1.smul_mem _ he2_y)
  have he1_f1 : sympForm e1 f1 = 1 := by
    rw [sympForm_sub_left, sympForm_smul_left, he10_f1, he2_f1, mul_zero, sub_zero]
  have he1_f2 : sympForm e1 f2 = 0 := by
    rw [sympForm_sub_left, sympForm_smul_left, he2_f2, mul_one, sub_self]
  let B : SympBasis E :=
    { e1 := e1, e2 := e2, f1 := f1, f2 := f2
      e1_f1 := he1_f1, e2_f2 := he2_f2
      e1_e2 := y.2.2 e1 he1_y e2 he2_y
      e1_f2 := he1_f2, e2_f1 := he2_f1
      f1_f2 := z.2.2 f1 hf1_z f2 hf2_z }
  have hpUY_eq : pUY.1 = Submodule.span E ({e2} : Set (V4 E)) :=
    eq_span_singleton_of_mem pUY.2 he2_p he2_0
  have hpUZ_eq : pUZ.1 = Submodule.span E ({f1} : Set (V4 E)) :=
    eq_span_singleton_of_mem pUZ.2 hf1_p hf1_0
  have hpne : pUY ≠ pUZ := by
    intro h
    have : e2 ∈ y.1 ⊓ z.1 := ⟨he2_y, hpUZ_z (h ▸ he2_p)⟩
    rw [hyz, Submodule.mem_bot] at this
    exact he2_0 this
  have hu_eq : u.1 = Submodule.span E ({e2, f1} : Set (V4 E)) := by
    rw [← pt_sup_eq_line hpne hpUY_u hpUZ_u, hpUY_eq, hpUZ_eq, span_pair_eq_sup]
  have he1_0 : e1 ≠ 0 := fun h => by
    have := B.combo_eq_zero_iff (a1 := 1) (a2 := 0) (b1 := 0) (b2 := 0)
    simp [SympBasis.combo, B, h] at this
  have hf2_0 : f2 ≠ 0 := fun h => by
    have := B.combo_eq_zero_iff (a1 := 0) (a2 := 0) (b1 := 0) (b2 := 1)
    simp [SympBasis.combo, B, h] at this
  have hy_eq : y.1 = Submodule.span E ({e1, e2} : Set (V4 E)) :=
    line_eq_span_pair y.2.1 he1_y he2_y he1_0 he2_0 (fun c hc => by
      have : B.combo c (-1) 0 0 = 0 := by simp only [SympBasis.combo, B]; rw [← hc]; module
      have := (B.combo_eq_zero_iff.mp this).2.1
      norm_num at this)
  have hz_eq : z.1 = Submodule.span E ({f1, f2} : Set (V4 E)) :=
    line_eq_span_pair z.2.1 hf1_z hf2_z hf1_0 hf2_0 (fun c hc => by
      have : B.combo 0 0 c (-1) = 0 := by simp only [SympBasis.combo, B]; rw [← hc]; module
      have := (B.combo_eq_zero_iff.mp this).2.2.2
      norm_num at this)
  obtain ⟨w, hw_lam, hw0⟩ := exists_ne_zero_of_finrank_one lam.2
  have hw_u : w ∈ Submodule.span E ({e2, f1} : Set (V4 E)) := hu_eq ▸ hlam_u hw_lam
  obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp hw_u
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hab
    have hβ : β ≠ 0 := fun hb => hw0 (by rw [← hab, hb, zero_smul])
    have hf1_lam : f1 ∈ lam.1 := by
      have := lam.1.smul_mem β⁻¹ hw_lam
      rwa [← hab, smul_smul, inv_mul_cancel₀ hβ, one_smul] at this
    exact hlam_Z (Subtype.ext ((eq_span_singleton_of_mem lam.2 hf1_lam hf1_0).trans hpUZ_eq.symm))
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hab
    have he2_lam : e2 ∈ lam.1 := by
      have := lam.1.smul_mem α⁻¹ hw_lam
      rwa [← hab, smul_smul, inv_mul_cancel₀ hα, one_smul] at this
    exact hlam_Y (Subtype.ext ((eq_span_singleton_of_mem lam.2 he2_lam he2_0).trans hpUY_eq.symm))
  let κ : E := α⁻¹ * β
  have hκ : κ ≠ 0 := mul_ne_zero (inv_ne_zero hα) hβ
  have hl_lam : e2 + κ • f1 ∈ lam.1 := by
    have : α⁻¹ • w = e2 + κ • f1 := by
      rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
    exact this ▸ lam.1.smul_mem α⁻¹ hw_lam
  have hl_0 : e2 + κ • f1 ≠ 0 := fun h => by
    have : B.combo 0 1 κ 0 = 0 := by simp only [SympBasis.combo, B]; rw [← h]; module
    exact one_ne_zero (B.combo_eq_zero_iff.mp this).2.1
  exact ⟨B, κ, hκ, hy_eq, hz_eq, hu_eq,
    eq_span_singleton_of_mem lam.2 hl_lam hl_0, hpUY_eq, hpUZ_eq⟩

private lemma petal_coords_of_basis {E : Type*} [Field E]
    (B : SympBasis E) {κ : E}
    {y z v x : SympLine E} {lam aPt bPt cPt : SympPt E}
    (hy : y.1 = Submodule.span E ({B.e1, B.e2} : Set (V4 E)))
    (hz : z.1 = Submodule.span E ({B.f1, B.f2} : Set (V4 E)))
    (hlam : lam.1 = Submodule.span E ({B.e2 + κ • B.f1} : Set (V4 E)))
    (ha_y : aPt.1 ≤ y.1) (ha_v : aPt.1 ≤ v.1)
    (ha_ne : aPt.1 ≠ Submodule.span E ({B.e2} : Set (V4 E)))
    (hb_z : bPt.1 ≤ z.1) (hb_v : bPt.1 ≤ v.1)
    (hb_ne : bPt.1 ≠ Submodule.span E ({B.f1} : Set (V4 E)))
    (hc_v : cPt.1 ≤ v.1) (hc_x : cPt.1 ≤ x.1)
    (hlam_x : lam.1 ≤ x.1) (hc_ne : cPt ≠ lam) :
    ∃! t : E,
      let a := B.e1 + t • B.e2
      let b := B.f2 - t • B.f1
      let l := B.e2 + κ • B.f1
      aPt.1 = Submodule.span E ({a} : Set (V4 E)) ∧
      bPt.1 = Submodule.span E ({b} : Set (V4 E)) ∧
      v.1 = Submodule.span E ({a, b} : Set (V4 E)) ∧
      cPt.1 = Submodule.span E ({a + κ • b} : Set (V4 E)) ∧
      x.1 = Submodule.span E ({l, a + κ • b} : Set (V4 E)) := by
  have he2_0 : B.e2 ≠ 0 := fun h => by
    have : B.combo 0 1 0 0 = 0 := by simp [SympBasis.combo, h]
    exact one_ne_zero (B.combo_eq_zero_iff.mp this).2.1
  have hf1_0 : B.f1 ≠ 0 := fun h => by
    have : B.combo 0 0 1 0 = 0 := by simp [SympBasis.combo, h]
    exact one_ne_zero (B.combo_eq_zero_iff.mp this).2.2.1
  obtain ⟨wa, hwa, hwa0⟩ := exists_ne_zero_of_finrank_one aPt.2
  obtain ⟨α1, α2, hwa_eq⟩ := Submodule.mem_span_pair.mp (hy ▸ ha_y hwa)
  have hα1 : α1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hwa_eq
    have hα2 : α2 ≠ 0 := fun h => hwa0 (by rw [← hwa_eq, h, zero_smul])
    have he2_in : B.e2 ∈ aPt.1 := by
      have := aPt.1.smul_mem α2⁻¹ hwa
      rwa [← hwa_eq, smul_smul, inv_mul_cancel₀ hα2, one_smul] at this
    exact ha_ne (eq_span_singleton_of_mem aPt.2 he2_in he2_0)
  let t : E := α1⁻¹ * α2
  let a : V4 E := B.e1 + t • B.e2
  have ha_in : a ∈ aPt.1 := by
    have : α1⁻¹ • wa = a := by
      rw [← hwa_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα1, one_smul]
    exact this ▸ aPt.1.smul_mem α1⁻¹ hwa
  have ha_0 : a ≠ 0 := fun h => by
    have : B.combo 1 t 0 0 = 0 := by simp only [SympBasis.combo]; rw [← h]; module
    exact one_ne_zero (B.combo_eq_zero_iff.mp this).1
  have haPt_eq : aPt.1 = Submodule.span E ({a} : Set (V4 E)) :=
    eq_span_singleton_of_mem aPt.2 ha_in ha_0
  obtain ⟨wb, hwb, hwb0⟩ := exists_ne_zero_of_finrank_one bPt.2
  obtain ⟨β1, β2, hwb_eq⟩ := Submodule.mem_span_pair.mp (hz ▸ hb_z hwb)
  have hβ2 : β2 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hwb_eq
    have hβ1 : β1 ≠ 0 := fun h => hwb0 (by rw [← hwb_eq, h, zero_smul])
    have hf1_in : B.f1 ∈ bPt.1 := by
      have := bPt.1.smul_mem β1⁻¹ hwb
      rwa [← hwb_eq, smul_smul, inv_mul_cancel₀ hβ1, one_smul] at this
    exact hb_ne (eq_span_singleton_of_mem bPt.2 hf1_in hf1_0)
  let s : E := β2⁻¹ * β1
  let b' : V4 E := B.f2 + s • B.f1
  have hb'_in : b' ∈ bPt.1 := by
    have : β2⁻¹ • wb = b' := by
      rw [← hwb_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ2, one_smul, add_comm]
    exact this ▸ bPt.1.smul_mem β2⁻¹ hwb
  have hiso_ab : sympForm a b' = 0 := v.2.2 a (ha_v ha_in) b' (hb_v hb'_in)
  have hs : s = -t := by
    have hc_a : a = B.combo 1 t 0 0 := by simp only [SympBasis.combo, a]; module
    have hc_b : b' = B.combo 0 0 s 1 := by simp only [SympBasis.combo, b']; module
    rw [hc_a, hc_b, B.sympForm_combo] at hiso_ab
    linear_combination hiso_ab
  let b : V4 E := B.f2 - t • B.f1
  have hb'_eq_b : b' = b := by simp only [b', b, hs, neg_smul, sub_eq_add_neg]
  have hb_in : b ∈ bPt.1 := hb'_eq_b ▸ hb'_in
  have hb_0 : b ≠ 0 := fun h => by
    have : B.combo 0 0 (-t) 1 = 0 := by simp only [SympBasis.combo]; rw [← h]; module
    exact one_ne_zero (B.combo_eq_zero_iff.mp this).2.2.2
  have hbPt_eq : bPt.1 = Submodule.span E ({b} : Set (V4 E)) :=
    eq_span_singleton_of_mem bPt.2 hb_in hb_0
  have hab_ne : aPt ≠ bPt := by
    intro h
    have : a ∈ Submodule.span E ({b} : Set (V4 E)) := by
      rw [← hbPt_eq, ← h, haPt_eq]; exact Submodule.subset_span rfl
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
    have h1 : r • b = B.combo 0 0 (-(r * t)) r := by simp only [SympBasis.combo, b]; module
    have h2 : a = B.combo 1 t 0 0 := by simp only [SympBasis.combo, a]; module
    rw [h1, h2, B.combo_inj] at hr
    exact zero_ne_one hr.1
  have hv_eq : v.1 = Submodule.span E ({a, b} : Set (V4 E)) := by
    rw [← pt_sup_eq_line hab_ne ha_v hb_v, haPt_eq, hbPt_eq, span_pair_eq_sup]
  let l : V4 E := B.e2 + κ • B.f1
  have hl_x : l ∈ x.1 := hlam_x (hlam ▸ Submodule.subset_span rfl)
  obtain ⟨wc, hwc, hwc0⟩ := exists_ne_zero_of_finrank_one cPt.2
  obtain ⟨γ1, γ2, hwc_eq⟩ := Submodule.mem_span_pair.mp (hv_eq ▸ hc_v hwc)
  have hiso_lc : sympForm l wc = 0 := x.2.2 l hl_x wc (hc_x hwc)
  have hγ2 : γ2 = γ1 * κ := by
    have hc_l : l = B.combo 0 1 κ 0 := by simp only [SympBasis.combo, l]; module
    have hc_wc : wc = B.combo γ1 (γ1 * t) (-(γ2 * t)) γ2 := by
      rw [← hwc_eq]; simp only [SympBasis.combo, a, b]; module
    rw [hc_l, hc_wc, B.sympForm_combo] at hiso_lc
    linear_combination hiso_lc
  have hγ1 : γ1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hγ2
    rw [h0, hγ2, zero_smul, zero_smul, add_zero] at hwc_eq
    exact hwc0 hwc_eq.symm
  have hc_in : a + κ • b ∈ cPt.1 := by
    have : γ1⁻¹ • wc = a + κ • b := by
      rw [← hwc_eq, hγ2, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hγ1, one_smul,
        ← mul_assoc, inv_mul_cancel₀ hγ1, one_mul]
    exact this ▸ cPt.1.smul_mem γ1⁻¹ hwc
  have hc_0 : a + κ • b ≠ 0 := fun h => by
    have : B.combo 1 t (-(κ * t)) κ = 0 := by
      simp only [SympBasis.combo]; rw [← h]; simp only [a, b]; module
    exact one_ne_zero (B.combo_eq_zero_iff.mp this).1
  have hcPt_eq : cPt.1 = Submodule.span E ({a + κ • b} : Set (V4 E)) :=
    eq_span_singleton_of_mem cPt.2 hc_in hc_0
  have hx_eq : x.1 = Submodule.span E ({l, a + κ • b} : Set (V4 E)) := by
    rw [← pt_sup_eq_line hc_ne.symm hlam_x hc_x, hlam, hcPt_eq, span_pair_eq_sup]
  refine ⟨t, ⟨haPt_eq, hbPt_eq, hv_eq, hcPt_eq, hx_eq⟩, ?_⟩
  rintro t' ⟨haPt', _, _, _, _⟩
  have hmem : B.e1 + t' • B.e2 ∈ Submodule.span E ({B.e1 + t • B.e2} : Set (V4 E)) := by
    rw [← haPt_eq, haPt']; exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : B.combo (r - 1) (r * t - t') 0 0 = 0 := by
    simp only [SympBasis.combo]
    have : r • B.e1 - B.e1 + (r * t) • B.e2 - t' • B.e2 =
        r • (B.e1 + t • B.e2) - (B.e1 + t' • B.e2) := by module
    calc (r - 1) • B.e1 + (r * t - t') • B.e2 + (0 : E) • B.f1 + (0 : E) • B.f2
        = r • B.e1 - B.e1 + (r * t) • B.e2 - t' • B.e2 := by module
      _ = r • (B.e1 + t • B.e2) - (B.e1 + t' • B.e2) := this
      _ = 0 := by rw [hr, sub_self]
  rcases B.combo_eq_zero_iff.mp h0 with ⟨h1, h2, _, _⟩
  have hr1 : r = 1 := sub_eq_zero.mp h1
  rw [hr1, one_mul] at h2
  exact (sub_eq_zero.mp h2).symm

private def embedPetalFn {m : ℕ} (i : Fin m) : HVert 1 → HVert m
  | .coreU => .coreU
  | .coreY => .coreY
  | .coreZ => .coreZ
  | .coreLam => .coreLam
  | .coreMidY => .coreMidY
  | .coreMidZ => .coreMidZ
  | .petalV _ => .petalV i
  | .petalMidY _ => .petalMidY i
  | .petalMidZ _ => .petalMidZ i
  | .petalC _ => .petalC i
  | .petalX _ => .petalX i

private lemma embedPetalFn_dir {m : ℕ} (i : Fin m) {u v : HVert 1} (h : hDir u v) :
    hDir (embedPetalFn i u) (embedPetalFn i v) := by
  cases u <;> cases v <;> first | exact trivial | exact rfl | exact False.elim h

/-- Restrict a copy of `H_m` to its `i`-th petal, obtaining a copy of `H_1`. -/
def restrictPetal {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (φ : (graphH m).Copy G) (i : Fin m) : (graphH 1).Copy G :=
  φ.comp
    { toHom :=
        { toFun := embedPetalFn i
          map_rel' := fun h => h.elim (fun h => Or.inl (embedPetalFn_dir i h))
            (fun h => Or.inr (embedPetalFn_dir i h)) }
      injective' := fun u v h => by
        change embedPetalFn i u = embedPetalFn i v at h
        cases u <;> cases v <;> simp only [embedPetalFn, reduceCtorEq] at h
        all_goals first | rfl | exact congrArg _ (Subsingleton.elim _ _) }

/-- Unique dual-basis parametrization of a line-oriented petal extending a
fixed core in `W(E)` (holds in every characteristic). -/
theorem petal_param_of_basis {E : Type*} [Field E]
    (B : SympBasis E) {κ : E}
    {y z u : SympLine E} {lam pUY pUZ : SympPt E}
    (hy : y.1 = Submodule.span E ({B.e1, B.e2} : Set (V4 E)))
    (hz : z.1 = Submodule.span E ({B.f1, B.f2} : Set (V4 E)))
    (hu : u.1 = Submodule.span E ({B.e2, B.f1} : Set (V4 E)))
    (hlam : lam.1 = Submodule.span E ({B.e2 + κ • B.f1} : Set (V4 E)))
    (hpUY : pUY.1 = Submodule.span E ({B.e2} : Set (V4 E)))
    (hpUZ : pUZ.1 = Submodule.span E ({B.f1} : Set (V4 E)))
    (φ : (graphH 1).Copy (sympGraph E))
    (hφY : φ HVert.coreY = Sum.inr y)
    (hφZ : φ HVert.coreZ = Sum.inr z)
    (hφU : φ HVert.coreU = Sum.inr u)
    (hφL : φ HVert.coreLam = Sum.inl lam) :
    ∃! t : E,
      let a := B.e1 + t • B.e2
      let b := B.f2 - t • B.f1
      let l := B.e2 + κ • B.f1
      (∃ ha, φ (HVert.petalMidY 0) = Sum.inl ⟨Submodule.span E {a}, ha⟩) ∧
      (∃ hb, φ (HVert.petalMidZ 0) = Sum.inl ⟨Submodule.span E {b}, hb⟩) ∧
      (∃ hv, φ (HVert.petalV 0) = Sum.inr ⟨Submodule.span E {a, b}, hv⟩) ∧
      (∃ hc, φ (HVert.petalC 0) = Sum.inl ⟨Submodule.span E {a + κ • b}, hc⟩) ∧
      (∃ hx, φ (HVert.petalX 0) = Sum.inr ⟨Submodule.span E {l, a + κ • b}, hx⟩) := by
  have hadj : ∀ a b : HVert 1, hDir a b → (sympGraph E).Adj (φ a) (φ b) :=
    fun _ _ h => φ.toHom.map_rel (Or.inl h)
  have hne : ∀ a b : HVert 1, a ≠ b → φ a ≠ φ b := fun _ _ h heq => h (φ.injective heq)
  obtain ⟨mY, hmY, hmY_u⟩ := adj_symp_inr_iff.mp (hφU ▸ hadj .coreU .coreMidY trivial)
  obtain ⟨mY', hmY', hmY_y⟩ := adj_symp_inr_iff.mp
    (hφY ▸ SimpleGraph.Adj.symm (hadj .coreMidY .coreY trivial))
  have hmY_eq : mY = mY' := Sum.inl.inj (hmY.symm.trans hmY'); subst mY'
  obtain ⟨mZ, hmZ, hmZ_u⟩ := adj_symp_inr_iff.mp (hφU ▸ hadj .coreU .coreMidZ trivial)
  obtain ⟨mZ', hmZ', hmZ_z⟩ := adj_symp_inr_iff.mp
    (hφZ ▸ SimpleGraph.Adj.symm (hadj .coreMidZ .coreZ trivial))
  have hmZ_eq : mZ = mZ' := Sum.inl.inj (hmZ.symm.trans hmZ'); subst mZ'
  have huy : u ≠ y := fun h => hne .coreU .coreY (by decide) (by simp [hφU, hφY, h])
  have huz : u ≠ z := fun h => hne .coreU .coreZ (by decide) (by simp [hφU, hφZ, h])
  have hmY_is : mY = pUY := pt_eq_of_two_lines huy hmY_u hmY_y
    (by rw [hpUY, hu, Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span (Or.inl rfl))
    (by rw [hpUY, hy, Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span (Or.inr rfl))
  have hmZ_is : mZ = pUZ := pt_eq_of_two_lines huz hmZ_u hmZ_z
    (by rw [hpUZ, hu, Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span (Or.inr rfl))
    (by rw [hpUZ, hz, Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span (Or.inl rfl))
  obtain ⟨aPt, haPt, ha_y⟩ := adj_symp_inr_iff.mp
    (hφY ▸ SimpleGraph.Adj.symm (hadj (.petalMidY 0) .coreY trivial))
  obtain ⟨v, hv, ha_v⟩ := adj_symp_inl_iff.mp
    (haPt ▸ SimpleGraph.Adj.symm (hadj (.petalV 0) (.petalMidY 0) rfl))
  obtain ⟨bPt, hbPt, hb_v⟩ := adj_symp_inr_iff.mp (hv ▸ hadj (.petalV 0) (.petalMidZ 0) rfl)
  obtain ⟨bPt', hbPt', hb_z⟩ := adj_symp_inr_iff.mp
    (hφZ ▸ SimpleGraph.Adj.symm (hadj (.petalMidZ 0) .coreZ trivial))
  have hb_eq : bPt = bPt' := Sum.inl.inj (hbPt.symm.trans hbPt'); subst bPt'
  obtain ⟨cPt, hcPt, hc_v⟩ := adj_symp_inr_iff.mp (hv ▸ hadj (.petalV 0) (.petalC 0) rfl)
  obtain ⟨x, hx, hc_x⟩ := adj_symp_inl_iff.mp (hcPt ▸ hadj (.petalC 0) (.petalX 0) rfl)
  obtain ⟨lam', hlam', hlam_x⟩ := adj_symp_inr_iff.mp (hx ▸ hadj (.petalX 0) .coreLam trivial)
  have hlam_eq : lam = lam' := Sum.inl.inj (hφL.symm.trans hlam'); subst lam'
  have ha_ne : aPt.1 ≠ Submodule.span E ({B.e2} : Set (V4 E)) := by
    intro h
    have : aPt = pUY := Subtype.ext (h.trans hpUY.symm)
    exact hne (.petalMidY 0) .coreMidY (by decide) (by simp [haPt, hmY, hmY_is, this])
  have hb_ne : bPt.1 ≠ Submodule.span E ({B.f1} : Set (V4 E)) := by
    intro h
    have : bPt = pUZ := Subtype.ext (h.trans hpUZ.symm)
    exact hne (.petalMidZ 0) .coreMidZ (by decide) (by simp [hbPt, hmZ, hmZ_is, this])
  have hc_ne : cPt ≠ lam := fun h =>
    hne (.petalC 0) .coreLam (by decide) (by simp [hcPt, hφL, h])
  obtain ⟨t, ht, huniq⟩ := petal_coords_of_basis B hy hz hlam ha_y ha_v ha_ne
    hb_z hb_v hb_ne hc_v hc_x hlam_x hc_ne
  refine ⟨t, ?_, ?_⟩
  · rcases ht with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨h1 ▸ aPt.2, ?_⟩, ⟨h2 ▸ bPt.2, ?_⟩, ⟨h3 ▸ v.2, ?_⟩, ⟨h4 ▸ cPt.2, ?_⟩,
      ⟨h5 ▸ x.2, ?_⟩⟩
    · rw [haPt]; congr 1; exact Subtype.ext h1
    · rw [hbPt]; congr 1; exact Subtype.ext h2
    · rw [hv]; congr 1; exact Subtype.ext h3
    · rw [hcPt]; congr 1; exact Subtype.ext h4
    · rw [hx]; congr 1; exact Subtype.ext h5
  · rintro t' ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩⟩
    refine huniq t' ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg Subtype.val (Sum.inl.inj (haPt.symm.trans h1))
    · exact congrArg Subtype.val (Sum.inl.inj (hbPt.symm.trans h2))
    · exact congrArg Subtype.val (Sum.inr.inj (hv.symm.trans h3))
    · exact congrArg Subtype.val (Sum.inl.inj (hcPt.symm.trans h4))
    · exact congrArg Subtype.val (Sum.inr.inj (hx.symm.trans h5))

private lemma petal_x_eq_imp_t_eq {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    (B : SympBasis E) {κ t₁ t₂ : E} (hκ : κ ≠ 0)
    (heq : Submodule.span E
        ({B.e2 + κ • B.f1, (B.e1 + t₁ • B.e2) + κ • (B.f2 - t₁ • B.f1)} : Set (V4 E)) =
      Submodule.span E
        ({B.e2 + κ • B.f1, (B.e1 + t₂ • B.e2) + κ • (B.f2 - t₂ • B.f1)} : Set (V4 E))) :
    t₁ = t₂ := by
  have hmem : (B.e1 + t₁ • B.e2) + κ • (B.f2 - t₁ • B.f1) ∈
      Submodule.span E
        ({B.e2 + κ • B.f1, (B.e1 + t₂ • B.e2) + κ • (B.f2 - t₂ • B.f1)} : Set (V4 E)) := by
    rw [← heq]; exact Submodule.subset_span (Or.inr rfl)
  obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp hmem
  have hc1 : α • (B.e2 + κ • B.f1) + β • ((B.e1 + t₂ • B.e2) + κ • (B.f2 - t₂ • B.f1)) =
      B.combo β (α + β * t₂) (α * κ - β * κ * t₂) (β * κ) := by
    simp only [SympBasis.combo]; module
  have hc2 : (B.e1 + t₁ • B.e2) + κ • (B.f2 - t₁ • B.f1) =
      B.combo 1 t₁ (-(κ * t₁)) κ := by
    simp only [SympBasis.combo]; module
  rw [hc1, hc2, B.combo_inj] at hab
  rcases hab with ⟨rfl, h_e2, h_f1, _⟩
  have hmul : (2 * κ) * (t₁ - t₂) = 0 := by
    linear_combination h_f1 - κ * h_e2
  rcases mul_eq_zero.mp hmul with h2k | ht
  · exact absurd h2k (mul_ne_zero h2 hκ)
  · exact sub_eq_zero.mp ht

/-- In characteristic `≠ 2`, distinct parameters `t₁ ≠ t₂` produce pairwise distinct
points `[a]`, `[b]`, `[a + κ b]` and distinct lines `span {a, b}`, `span {l, a + κ b}`,
and across any two parameters `t₁, t₂` the three point families and two line families
are disjoint from one another. -/
theorem petal_param_distinct_odd {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    (B : SympBasis E) {κ : E} (hκ : κ ≠ 0) {t₁ t₂ : E} (ht : t₁ ≠ t₂) :
    let a := fun t : E => B.e1 + t • B.e2
    let b := fun t : E => B.f2 - t • B.f1
    let c := fun t : E => a t + κ • b t
    let l : V4 E := B.e2 + κ • B.f1
    Submodule.span E ({a t₁} : Set (V4 E)) ≠ Submodule.span E ({a t₂} : Set (V4 E)) ∧
    Submodule.span E ({b t₁} : Set (V4 E)) ≠ Submodule.span E ({b t₂} : Set (V4 E)) ∧
    Submodule.span E ({c t₁} : Set (V4 E)) ≠ Submodule.span E ({c t₂} : Set (V4 E)) ∧
    Submodule.span E ({a t₁, b t₁} : Set (V4 E)) ≠ Submodule.span E ({a t₂, b t₂} : Set (V4 E)) ∧
    Submodule.span E ({l, c t₁} : Set (V4 E)) ≠ Submodule.span E ({l, c t₂} : Set (V4 E)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, fun h => ht (petal_x_eq_imp_t_eq h2 B hκ h)⟩
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (by rw [h]; exact Submodule.subset_span rfl)
    have h1 : r • (B.e1 + t₁ • B.e2) = B.combo r (r * t₁) 0 0 := by
      simp only [SympBasis.combo]; module
    have h2' : B.e1 + t₂ • B.e2 = B.combo 1 t₂ 0 0 := by simp only [SympBasis.combo]; module
    rw [h1, h2', B.combo_inj] at hr
    rcases hr with ⟨rfl, ht', _, _⟩; exact ht (by simpa using ht')
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (by rw [h]; exact Submodule.subset_span rfl)
    have h1 : r • (B.f2 - t₁ • B.f1) = B.combo 0 0 (-(r * t₁)) r := by
      simp only [SympBasis.combo]; module
    have h2' : B.f2 - t₂ • B.f1 = B.combo 0 0 (-t₂) 1 := by simp only [SympBasis.combo]; module
    rw [h1, h2', B.combo_inj] at hr
    rcases hr with ⟨_, _, ht', rfl⟩; exact ht (by linear_combination -ht')
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (by rw [h]; exact Submodule.subset_span rfl)
    have h1 : r • (B.e1 + t₁ • B.e2 + κ • (B.f2 - t₁ • B.f1)) =
        B.combo r (r * t₁) (-(r * κ * t₁)) (r * κ) := by simp only [SympBasis.combo]; module
    have h2' : B.e1 + t₂ • B.e2 + κ • (B.f2 - t₂ • B.f1) =
        B.combo 1 t₂ (-(κ * t₂)) κ := by simp only [SympBasis.combo]; module
    rw [h1, h2', B.combo_inj] at hr
    rcases hr with ⟨rfl, ht', _, _⟩; exact ht (by simpa using ht')
  · intro h
    obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp
      (by rw [h]; exact Submodule.subset_span (Or.inl rfl) :
        B.e1 + t₂ • B.e2 ∈ Submodule.span E ({B.e1 + t₁ • B.e2, B.f2 - t₁ • B.f1} : Set (V4 E)))
    have h1 : α • (B.e1 + t₁ • B.e2) + β • (B.f2 - t₁ • B.f1) =
        B.combo α (α * t₁) (-(β * t₁)) β := by simp only [SympBasis.combo]; module
    have h2' : B.e1 + t₂ • B.e2 = B.combo 1 t₂ 0 0 := by simp only [SympBasis.combo]; module
    rw [h1, h2', B.combo_inj] at hab
    rcases hab with ⟨rfl, ht', _, _⟩; exact ht (by simpa using ht')

/-- Cross-family disjointness for petal coordinates (for any `t₁, t₂`, not
necessarily distinct): `span {a t₁}`, `span {b t₂}`, `span {c t₂}` lie in
disjoint families, and `span {a t₁, b t₁} ≠ span {l, c t₂}`. -/
theorem petal_cross_distinct {E : Type*} [Field E]
    (B : SympBasis E) {κ : E} (hκ : κ ≠ 0) (t₁ t₂ : E) :
    let a := fun t : E => B.e1 + t • B.e2
    let b := fun t : E => B.f2 - t • B.f1
    let c := fun t : E => a t + κ • b t
    let l : V4 E := B.e2 + κ • B.f1
    Submodule.span E ({a t₁} : Set (V4 E)) ≠ Submodule.span E ({b t₂} : Set (V4 E)) ∧
    Submodule.span E ({a t₁} : Set (V4 E)) ≠ Submodule.span E ({c t₂} : Set (V4 E)) ∧
    Submodule.span E ({b t₁} : Set (V4 E)) ≠ Submodule.span E ({c t₂} : Set (V4 E)) ∧
    Submodule.span E ({a t₁, b t₁} : Set (V4 E)) ≠ Submodule.span E ({l, c t₂} : Set (V4 E)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (by rw [h]; exact Submodule.subset_span rfl)
    have h1 : r • (B.e1 + t₁ • B.e2) = B.combo r (r * t₁) 0 0 := by
      simp only [SympBasis.combo]; module
    have h2 : B.f2 - t₂ • B.f1 = B.combo 0 0 (-t₂) 1 := by simp only [SympBasis.combo]; module
    rw [h1, h2, B.combo_inj] at hr; exact zero_ne_one hr.2.2.2
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (by rw [h]; exact Submodule.subset_span rfl)
    have h1 : r • (B.e1 + t₁ • B.e2) = B.combo r (r * t₁) 0 0 := by
      simp only [SympBasis.combo]; module
    have h2 : B.e1 + t₂ • B.e2 + κ • (B.f2 - t₂ • B.f1) = B.combo 1 t₂ (-(κ * t₂)) κ := by
      simp only [SympBasis.combo]; module
    rw [h1, h2, B.combo_inj] at hr; exact hκ hr.2.2.2.symm
  · intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (by rw [h]; exact Submodule.subset_span rfl)
    have h1 : r • (B.f2 - t₁ • B.f1) = B.combo 0 0 (-(r * t₁)) r := by
      simp only [SympBasis.combo]; module
    have h2 : B.e1 + t₂ • B.e2 + κ • (B.f2 - t₂ • B.f1) = B.combo 1 t₂ (-(κ * t₂)) κ := by
      simp only [SympBasis.combo]; module
    rw [h1, h2, B.combo_inj] at hr; exact zero_ne_one hr.1
  · intro h
    obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp
      (by rw [h]; exact Submodule.subset_span (Or.inl rfl) :
        B.e2 + κ • B.f1 ∈ Submodule.span E ({B.e1 + t₁ • B.e2, B.f2 - t₁ • B.f1} : Set (V4 E)))
    have h1 : α • (B.e1 + t₁ • B.e2) + β • (B.f2 - t₁ • B.f1) =
        B.combo α (α * t₁) (-(β * t₁)) β := by simp only [SympBasis.combo]; module
    have h2 : B.e2 + κ • B.f1 = B.combo 0 1 κ 0 := by simp only [SympBasis.combo]; module
    rw [h1, h2, B.combo_inj] at hab
    rcases hab with ⟨rfl, h01, _, _⟩
    simp at h01

/-! ### Exclusion of `H_m` (char 2), `K` (char ≠ 2), and `J` (char 2) -/

private lemma add_self_char2 {E : Type*} [Field E] [CharP E 2] (x : E) : x + x = 0 := by
  have h2 : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  rw [← two_mul, h2, zero_mul]

private lemma neg_eq_self_char2 {E : Type*} [Field E] [CharP E 2] (x : E) : -x = x := by
  have := add_self_char2 x; linear_combination -this

/-- In characteristic 2, `W(E)` is `H_m`-free for every `m ≥ 2`. -/
theorem sympGraph_no_Hm_char2 {E : Type*} [Field E] [CharP E 2] {m : ℕ} (hm : 2 ≤ m) :
    IsHFree (graphH m) (sympGraph E) := by
  refine ⟨fun φ => ?_⟩
  rcases hy : φ HVert.coreY with y | y
  · exact sympGraph_no_Hm_point_bases hm φ hy
  have hadj : ∀ a b : HVert m, hDir a b → (sympGraph E).Adj (φ a) (φ b) :=
    fun _ _ h => φ.toHom.map_rel (Or.inl h)
  have hne : ∀ a b : HVert m, a ≠ b → φ a ≠ φ b := fun _ _ h heq => h (φ.injective heq)
  obtain ⟨pUY, hpUY, hpUY_y⟩ := adj_symp_inr_iff.mp
    (hy ▸ SimpleGraph.Adj.symm (hadj .coreMidY .coreY trivial))
  obtain ⟨u, hu, hpUY_u⟩ := adj_symp_inl_iff.mp
    (hpUY ▸ SimpleGraph.Adj.symm (hadj .coreU .coreMidY trivial))
  obtain ⟨pUZ, hpUZ, hpUZ_u⟩ := adj_symp_inr_iff.mp (hu ▸ hadj .coreU .coreMidZ trivial)
  obtain ⟨z, hz, hpUZ_z⟩ := adj_symp_inl_iff.mp (hpUZ ▸ hadj .coreMidZ .coreZ trivial)
  obtain ⟨lam, hlam, hlam_u⟩ := adj_symp_inr_iff.mp (hu ▸ hadj .coreU .coreLam trivial)
  have hyz_ne : y ≠ z := fun h => hne .coreY .coreZ (by simp) (by simp [hy, hz, h])
  have huy_ne : u ≠ y := fun h => hne .coreU .coreY (by simp) (by simp [hu, hy, h])
  have huz_ne : u ≠ z := fun h => hne .coreU .coreZ (by simp) (by simp [hu, hz, h])
  have hp_ne : pUY ≠ pUZ := fun h => hne .coreMidY .coreMidZ (by simp) (by simp [hpUY, hpUZ, h])
  have hlam_Y : lam ≠ pUY := fun h => hne .coreLam .coreMidY (by simp) (by simp [hlam, hpUY, h])
  have hlam_Z : lam ≠ pUZ := fun h => hne .coreLam .coreMidZ (by simp) (by simp [hlam, hpUZ, h])
  have hdisj := sympLine_disjoint_of_transversal hyz_ne huy_ne huz_ne
    hpUY_u hpUY_y hpUZ_u hpUZ_z hp_ne
  obtain ⟨B, κ, _, hy_sp, hz_sp, hu_sp, hlam_sp, hpUY_sp, hpUZ_sp⟩ :=
    exists_core_symp_basis hdisj hpUY_u hpUY_y hpUZ_u hpUZ_z hlam_u hlam_Y hlam_Z
  have hx_fixed : ∀ t : E,
      Submodule.span E
        ({B.e2 + κ • B.f1, (B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1)} : Set (V4 E)) =
      Submodule.span E ({B.e2 + κ • B.f1, B.e1 + κ • B.f2} : Set (V4 E)) := by
    intro t
    have hneg : -(κ * t) = κ * t := neg_eq_self_char2 (κ * t)
    have hrel : (B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1) =
        t • (B.e2 + κ • B.f1) + (B.e1 + κ • B.f2) := by
      have h1 : (B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1) = B.combo 1 t (-(κ * t)) κ := by
        simp only [SympBasis.combo]; module
      have h2 : t • (B.e2 + κ • B.f1) + (B.e1 + κ • B.f2) = B.combo 1 t (κ * t) κ := by
        simp only [SympBasis.combo]; module
      rw [h1, h2, hneg]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ (rfl | rfl)
      · exact Submodule.subset_span (Or.inl rfl)
      · rw [hrel]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ t (Submodule.subset_span (Or.inl rfl)))
          (Submodule.subset_span (Or.inr rfl))
    · rintro _ (rfl | rfl)
      · exact Submodule.subset_span (Or.inl rfl)
      · have hrev : B.e1 + κ • B.f2 =
            ((B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1)) - t • (B.e2 + κ • B.f1) := by
          rw [hrel]; module
        rw [hrev]
        exact Submodule.sub_mem _
          (Submodule.subset_span (Or.inr rfl))
          (Submodule.smul_mem _ t (Submodule.subset_span (Or.inl rfl)))
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  obtain ⟨t0, ⟨_, _, _, _, hx0_p, hx0⟩, _⟩ :=
    petal_param_of_basis B hy_sp hz_sp hu_sp hlam_sp hpUY_sp hpUZ_sp
      (restrictPetal φ i0) hy hz hu hlam
  obtain ⟨t1, ⟨_, _, _, _, hx1_p, hx1⟩, _⟩ :=
    petal_param_of_basis B hy_sp hz_sp hu_sp hlam_sp hpUY_sp hpUZ_sp
      (restrictPetal φ i1) hy hz hu hlam
  have hx_eq : φ (.petalX i0) = φ (.petalX i1) := by
    change restrictPetal φ i0 (.petalX 0) = restrictPetal φ i1 (.petalX 0)
    rw [hx0, hx1]
    congr 1
    exact Subtype.ext ((hx_fixed t0).trans (hx_fixed t1).symm)
  exact hne (.petalX i0) (.petalX i1) (by simp [i0, i1]) hx_eq

private lemma no_line_S3_odd {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    (ψ : (oneSubdivK3 3).Copy (sympGraph E)) {u : SympLine E}
    (hu : ψ (Sum.inr (Sum.inl 0)) = Sum.inr u) : False := by
  have hadj_bc : ∀ (b c : Fin 3),
      (sympGraph E).Adj (ψ (Sum.inl b)) (ψ (Sum.inr (Sum.inr (b, c)))) :=
    fun b c => ψ.toHom.map_rel (by simp [oneSubdivK3])
  have hadj_cc : ∀ (b c : Fin 3),
      (sympGraph E).Adj (ψ (Sum.inr (Sum.inl c))) (ψ (Sum.inr (Sum.inr (b, c)))) :=
    fun b c => ψ.toHom.map_rel (by simp [oneSubdivK3])
  have hne : ∀ a b : SubdivVert 3, a ≠ b → ψ a ≠ ψ b := fun _ _ h heq => h (ψ.injective heq)
  obtain ⟨lam, hlam, hlam_u⟩ := adj_symp_inr_iff.mp (hu ▸ hadj_cc 0 0)
  obtain ⟨pUY, hpUY, hpUY_u⟩ := adj_symp_inr_iff.mp (hu ▸ hadj_cc 1 0)
  obtain ⟨pUZ, hpUZ, hpUZ_u⟩ := adj_symp_inr_iff.mp (hu ▸ hadj_cc 2 0)
  obtain ⟨x, hx, hlam_x⟩ := adj_symp_inl_iff.mp (hlam ▸ SimpleGraph.Adj.symm (hadj_bc 0 0))
  obtain ⟨y, hy, hpUY_y⟩ := adj_symp_inl_iff.mp (hpUY ▸ SimpleGraph.Adj.symm (hadj_bc 1 0))
  obtain ⟨z, hz, hpUZ_z⟩ := adj_symp_inl_iff.mp (hpUZ ▸ SimpleGraph.Adj.symm (hadj_bc 2 0))
  have hyz_ne : y ≠ z := fun h => hne (Sum.inl 1) (Sum.inl 2) (by decide) (by simp [hy, hz, h])
  have huy_ne : u ≠ y := fun h =>
    hne (Sum.inr (Sum.inl 0)) (Sum.inl 1) (by decide) (by simp [hu, hy, h])
  have huz_ne : u ≠ z := fun h =>
    hne (Sum.inr (Sum.inl 0)) (Sum.inl 2) (by decide) (by simp [hu, hz, h])
  have hp_ne : pUY ≠ pUZ := fun h =>
    hne (Sum.inr (Sum.inr (1, 0))) (Sum.inr (Sum.inr (2, 0))) (by decide) (by simp [hpUY, hpUZ, h])
  have hlam_Y : lam ≠ pUY := fun h =>
    hne (Sum.inr (Sum.inr (0, 0))) (Sum.inr (Sum.inr (1, 0))) (by decide) (by simp [hlam, hpUY, h])
  have hlam_Z : lam ≠ pUZ := fun h =>
    hne (Sum.inr (Sum.inr (0, 0))) (Sum.inr (Sum.inr (2, 0))) (by decide) (by simp [hlam, hpUZ, h])
  have hdisj := sympLine_disjoint_of_transversal hyz_ne huy_ne huz_ne
    hpUY_u hpUY_y hpUZ_u hpUZ_z hp_ne
  obtain ⟨B, κ, hκ, hy_sp, hz_sp, _, hlam_sp, hpUY_sp, hpUZ_sp⟩ :=
    exists_core_symp_basis hdisj hpUY_u hpUY_y hpUZ_u hpUZ_z hlam_u hlam_Y hlam_Z
  have hparam : ∀ c : Fin 3, c ≠ 0 → ∃ t : E,
      ψ (Sum.inr (Sum.inr (1, c))) =
        ψ (Sum.inr (Sum.inr (1, c))) ∧
      (∃ aPt : SympPt E, ψ (Sum.inr (Sum.inr (1, c))) = Sum.inl aPt ∧
        aPt.1 = Submodule.span E ({B.e1 + t • B.e2} : Set (V4 E))) ∧
      x.1 = Submodule.span E
        ({B.e2 + κ • B.f1, (B.e1 + t • B.e2) + κ • (B.f2 - t • B.f1)} : Set (V4 E)) := by
    intro c hc0
    obtain ⟨cPt, hcPt, hc_x⟩ := adj_symp_inr_iff.mp (hx ▸ hadj_bc 0 c)
    obtain ⟨v, hv, hc_v⟩ := adj_symp_inl_iff.mp (hcPt ▸ SimpleGraph.Adj.symm (hadj_cc 0 c))
    obtain ⟨aPt, haPt, ha_v⟩ := adj_symp_inr_iff.mp (hv ▸ hadj_cc 1 c)
    obtain ⟨y', hy', ha_y⟩ := adj_symp_inl_iff.mp (haPt ▸ SimpleGraph.Adj.symm (hadj_bc 1 c))
    have hy_eq : y' = y := Sum.inr.inj (hy'.symm.trans hy); subst hy_eq
    obtain ⟨bPt, hbPt, hb_v⟩ := adj_symp_inr_iff.mp (hv ▸ hadj_cc 2 c)
    obtain ⟨z', hz', hb_z⟩ := adj_symp_inl_iff.mp (hbPt ▸ SimpleGraph.Adj.symm (hadj_bc 2 c))
    have hz_eq : z' = z := Sum.inr.inj (hz'.symm.trans hz); subst hz_eq
    have ha_ne : aPt.1 ≠ Submodule.span E ({B.e2} : Set (V4 E)) := fun h =>
      hne (Sum.inr (Sum.inr (1, c))) (Sum.inr (Sum.inr (1, 0))) (by simp [hc0])
        (by rw [haPt, hpUY]; congr 1; exact Subtype.ext (h.trans hpUY_sp.symm))
    have hb_ne : bPt.1 ≠ Submodule.span E ({B.f1} : Set (V4 E)) := fun h =>
      hne (Sum.inr (Sum.inr (2, c))) (Sum.inr (Sum.inr (2, 0))) (by simp [hc0])
        (by rw [hbPt, hpUZ]; congr 1; exact Subtype.ext (h.trans hpUZ_sp.symm))
    have hc_ne : cPt ≠ lam := fun h =>
      hne (Sum.inr (Sum.inr (0, c))) (Sum.inr (Sum.inr (0, 0))) (by simp [hc0])
        (by simp [hcPt, hlam, h])
    obtain ⟨t, ⟨ha_sp, _, _, _, hx_sp⟩, _⟩ :=
      petal_coords_of_basis B hy_sp hz_sp hlam_sp ha_y ha_v ha_ne hb_z hb_v hb_ne
        hc_v hc_x hlam_x hc_ne
    exact ⟨t, rfl, ⟨aPt, haPt, ha_sp⟩, hx_sp⟩
  obtain ⟨t1, _, ⟨a1, ha1, ha1_sp⟩, hx1⟩ := hparam 1 (by decide)
  obtain ⟨t2, _, ⟨a2, ha2, ha2_sp⟩, hx2⟩ := hparam 2 (by decide)
  have ht_eq : t1 = t2 := petal_x_eq_imp_t_eq h2 B hκ (hx1.symm.trans hx2)
  subst ht_eq
  exact hne (Sum.inr (Sum.inr (1, 1))) (Sum.inr (Sum.inr (1, 2))) (by decide)
    (by rw [ha1, ha2]; congr 1; exact Subtype.ext (ha1_sp.trans ha2_sp.symm))

private def embS3InKCopy (s : Bool) : (oneSubdivK3 3).Copy graphK where
  toHom :=
    { toFun := embS3InK s
      map_rel' := fun {u v} h => ⟨s, u, v, h, rfl, rfl⟩ }
  injective' u v h := by
    change embS3InK s u = embS3InK s v at h
    rcases u with b | ⟨ku, hku⟩ | pu <;> rcases v with b' | ⟨kv, hkv⟩ | pv <;>
      simp only [embS3InK] at h
    · cases h; rfl
    · cases kv <;> simp at h
    · split_ifs at h
    · cases ku <;> simp at h
    · rcases ku with _ | ku <;> rcases kv with _ | kv <;> simp at h
      · rfl
      · exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by simp [h])))
    · rcases ku with _ | ku <;> simp only at h <;> split_ifs at h
      cases s <;> cases h
    · split_ifs at h
    · rcases kv with _ | kv <;> simp only at h <;> split_ifs at h
      cases s <;> cases h
    · split_ifs at h with h1 h2
      · simp [h1, h2]
      · cases h; rfl

/-- When `(2 : E) ≠ 0`, `W(E)` is `K`-free. -/
theorem sympGraph_no_K_odd {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) :
    IsHFree graphK (sympGraph E) := by
  refine ⟨fun φ => ?_⟩
  have hseam_adj : graphK.Adj (KVert.seam false) (KVert.seam true) :=
    ⟨false, Sum.inr (Sum.inl 0), Sum.inr (Sum.inr (0, 0)), by simp [oneSubdivK3], rfl, rfl⟩
  rcases hf : φ (KVert.seam false) with pf | lf
  · obtain ⟨lt, hlt, _⟩ := adj_symp_inl_iff.mp (hf ▸ φ.toHom.map_rel hseam_adj)
    exact no_line_S3_odd h2 (φ.comp (embS3InKCopy true)) hlt
  · exact no_line_S3_odd h2 (φ.comp (embS3InKCopy false)) hf

private lemma line_S2_third_base_char2 {E : Type*} [Field E] [CharP E 2]
    (B : SympBasis E) {y z x u v : SympLine E}
    {pxu pyu pzu pxv pyv pzv : SympPt E}
    (hy : y.1 = Submodule.span E ({B.e1, B.e2} : Set (V4 E)))
    (hz : z.1 = Submodule.span E ({B.f1, B.f2} : Set (V4 E)))
    (hpxu_x : pxu.1 ≤ x.1) (hpxu_u : pxu.1 ≤ u.1)
    (hpyu_y : pyu.1 ≤ y.1) (hpyu_u : pyu.1 ≤ u.1)
    (hpzu_z : pzu.1 ≤ z.1) (hpzu_u : pzu.1 ≤ u.1)
    (hpxv_x : pxv.1 ≤ x.1) (hpxv_v : pxv.1 ≤ v.1)
    (hpyv_y : pyv.1 ≤ y.1) (hpyv_v : pyv.1 ≤ v.1)
    (hpzv_z : pzv.1 ≤ z.1) (hpzv_v : pzv.1 ≤ v.1)
    (hpxu_y : pxu ≠ pyu) (hpxu_z : pxu ≠ pzu)
    (hpxv_y : pxv ≠ pyv) (hpxv_z : pxv ≠ pzv)
    (hpy_ne : pyu ≠ pyv) (hpx_ne : pxu ≠ pxv) :
    ∃ μ : E, x.1 = Submodule.span E ({B.e1 + μ • B.f2, B.e2 + μ • B.f1} : Set (V4 E)) := by
  have htrans : ∀ (w : SympLine E) (px py pz : SympPt E),
      px.1 ≤ x.1 → px.1 ≤ w.1 → py.1 ≤ y.1 → py.1 ≤ w.1 → pz.1 ≤ z.1 → pz.1 ≤ w.1 →
      px ≠ py → px ≠ pz →
      ∃ α β μ : E, (α ≠ 0 ∨ β ≠ 0) ∧
        py.1 = Submodule.span E ({α • B.e1 + β • B.e2} : Set (V4 E)) ∧
        B.combo α β (μ * β) (μ * α) ∈ px.1 ∧
        B.combo α β (μ * β) (μ * α) ≠ 0 := by
    intro w px py pz _ hpx_w hpy_y hpy_w hpz_z hpz_w hxy hxz
    obtain ⟨vy, hvy, hvy0⟩ := exists_ne_zero_of_finrank_one py.2
    obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp (hy ▸ hpy_y hvy)
    have hab_ne : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2, zero_smul, zero_smul, add_zero] at hab
      exact hvy0 hab.symm
    obtain ⟨vz, hvz, hvz0⟩ := exists_ne_zero_of_finrank_one pz.2
    obtain ⟨γ, δ, hgd⟩ := Submodule.mem_span_pair.mp (hz ▸ hpz_z hvz)
    have hiso : sympForm vy vz = 0 := w.2.2 vy (hpy_w hvy) vz (hpz_w hvz)
    have hcy : vy = B.combo α β 0 0 := by rw [← hab]; simp only [SympBasis.combo]; module
    have hcz : vz = B.combo 0 0 γ δ := by rw [← hgd]; simp only [SympBasis.combo]; module
    rw [hcy, hcz, B.sympForm_combo] at hiso
    have hrel : α * γ + β * δ = 0 := by linear_combination hiso
    let dz : V4 E := β • B.f1 + α • B.f2
    have hdz_0 : dz ≠ 0 := by
      intro h0
      have : B.combo 0 0 β α = 0 := by simp only [SympBasis.combo]; rw [← h0]; module
      rcases B.combo_eq_zero_iff.mp this with ⟨_, _, hβ, hα⟩
      rcases hab_ne with h | h <;> contradiction
    have hdz_in : dz ∈ pz.1 := by
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := hab_ne.resolve_left (not_not.mpr hα)
        rw [hα, zero_mul, zero_add] at hrel
        have hδ : δ = 0 := (mul_eq_zero.mp hrel).resolve_left hβ
        have hγ : γ ≠ 0 := fun h => hvz0 (by rw [← hgd, h, hδ, zero_smul, zero_smul, add_zero])
        have : (γ⁻¹ * β) • vz = dz := by
          rw [← hgd, hδ, zero_smul, add_zero, smul_smul]
          simp only [dz, hα, zero_smul, add_zero]
          congr 1; field_simp
        exact this ▸ pz.1.smul_mem _ hvz
      · have hδ : δ ≠ 0 := by
          intro h0
          rw [h0, mul_zero, add_zero] at hrel
          have hγ := (mul_eq_zero.mp hrel).resolve_left hα
          exact hvz0 (by rw [← hgd, hγ, h0, zero_smul, zero_smul, add_zero])
        have : (δ⁻¹ * α) • vz = dz := by
          have h1 : (δ⁻¹ * α) • vz = B.combo 0 0 (δ⁻¹ * (α * γ)) α := by
            rw [← hgd]; simp only [SympBasis.combo, smul_add, smul_smul]
            have : δ⁻¹ * α * δ = α := by field_simp
            have : δ⁻¹ * α * γ = δ⁻¹ * (α * γ) := by ring
            rw [‹δ⁻¹ * α * δ = α›, ‹δ⁻¹ * α * γ = δ⁻¹ * (α * γ)›]; module
          have h2 : dz = B.combo 0 0 β α := by simp only [SympBasis.combo, dz]; module
          rw [h1, h2, B.combo_inj]
          refine ⟨rfl, rfl, ?_, rfl⟩
          have hag : α * γ = β * δ := by
            have := add_self_char2 (β * δ)
            linear_combination hrel - this
          rw [hag]; field_simp
        exact this ▸ pz.1.smul_mem _ hvz
    have hpy_sp : py.1 = Submodule.span E ({vy} : Set (V4 E)) :=
      eq_span_singleton_of_mem py.2 hvy hvy0
    have hpz_sp : pz.1 = Submodule.span E ({dz} : Set (V4 E)) :=
      eq_span_singleton_of_mem pz.2 hdz_in hdz_0
    have hpyz_ne : py ≠ pz := fun h => by
      have : vy ∈ Submodule.span E ({dz} : Set (V4 E)) := by
        rw [← hpz_sp, ← h, hpy_sp]; exact Submodule.subset_span rfl
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
      have : B.combo 0 0 (r * β) (r * α) = B.combo α β 0 0 := by
        rw [← hcy, ← hr]; simp only [SympBasis.combo, dz]; module
      rcases B.combo_inj.mp this with ⟨hα0, hβ0, _, _⟩
      rcases hab_ne with h | h
      · exact h hα0.symm
      · exact h hβ0.symm
    have hw_sp : w.1 = Submodule.span E ({vy, dz} : Set (V4 E)) := by
      rw [← pt_sup_eq_line hpyz_ne hpy_w hpz_w, hpy_sp, hpz_sp, span_pair_eq_sup]
    obtain ⟨vx, hvx, hvx0⟩ := exists_ne_zero_of_finrank_one px.2
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp (hw_sp ▸ hpx_w hvx)
    have hr : r ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hrs
      have hs : s ≠ 0 := fun h => hvx0 (by rw [← hrs, h, zero_smul])
      have : dz ∈ px.1 := by
        have := px.1.smul_mem s⁻¹ hvx
        rwa [← hrs, smul_smul, inv_mul_cancel₀ hs, one_smul] at this
      exact hxz (Subtype.ext ((eq_span_singleton_of_mem px.2 this hdz_0).trans hpz_sp.symm))
    let μ : E := r⁻¹ * s
    have hcomb_in : B.combo α β (μ * β) (μ * α) ∈ px.1 := by
      have : r⁻¹ • vx = B.combo α β (μ * β) (μ * α) := by
        rw [← hrs, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
        simp only [SympBasis.combo, ← hab, dz]; module
      exact this ▸ px.1.smul_mem r⁻¹ hvx
    have hcomb_0 : B.combo α β (μ * β) (μ * α) ≠ 0 := by
      intro h0
      rcases B.combo_eq_zero_iff.mp h0 with ⟨hα0, hβ0, _, _⟩
      rcases hab_ne with h | h <;> contradiction
    exact ⟨α, β, μ, hab_ne, hab ▸ hpy_sp, hcomb_in, hcomb_0⟩
  obtain ⟨α1, β1, μ1, hab1, hpyu_sp, h1_in, h1_0⟩ :=
    htrans u pxu pyu pzu hpxu_x hpxu_u hpyu_y hpyu_u hpzu_z hpzu_u hpxu_y hpxu_z
  obtain ⟨α2, β2, μ2, hab2, hpyv_sp, h2_in, h2_0⟩ :=
    htrans v pxv pyv pzv hpxv_x hpxv_v hpyv_y hpyv_v hpzv_z hpzv_v hpxv_y hpxv_z
  have hdet_ne : α1 * β2 + β1 * α2 ≠ 0 := by
    intro hdet
    have hdet' : α1 * β2 = β1 * α2 := by
      have := add_self_char2 (β1 * α2)
      linear_combination hdet - this
    have hvy1_0 : α1 • B.e1 + β1 • B.e2 ≠ 0 := by
      intro h0
      have : B.combo α1 β1 0 0 = 0 := by simp only [SympBasis.combo]; rw [← h0]; module
      rcases B.combo_eq_zero_iff.mp this with ⟨hα, hβ, _, _⟩
      rcases hab1 with h | h <;> contradiction
    have hvy2_0 : α2 • B.e1 + β2 • B.e2 ≠ 0 := by
      intro h0
      have : B.combo α2 β2 0 0 = 0 := by simp only [SympBasis.combo]; rw [← h0]; module
      rcases B.combo_eq_zero_iff.mp this with ⟨hα, hβ, _, _⟩
      rcases hab2 with h | h <;> contradiction
    have hsmul : ∃ r : E, r • (α1 • B.e1 + β1 • B.e2) = α2 • B.e1 + β2 • B.e2 := by
      by_cases hα1 : α1 = 0
      · have hβ1 : β1 ≠ 0 := hab1.resolve_left (not_not.mpr hα1)
        rw [hα1, zero_mul] at hdet'
        have hα2 : α2 = 0 := (mul_eq_zero.mp hdet'.symm).resolve_left hβ1
        refine ⟨β1⁻¹ * β2, ?_⟩
        rw [hα1, hα2]
        simp only [zero_smul, zero_add, smul_smul]
        congr 1; field_simp
      · refine ⟨α1⁻¹ * α2, ?_⟩
        have h1 : (α1⁻¹ * α2) • (α1 • B.e1 + β1 • B.e2) = B.combo α2 (α1⁻¹ * (β1 * α2)) 0 0 := by
          simp only [SympBasis.combo, smul_add, smul_smul]
          have : α1⁻¹ * α2 * α1 = α2 := by field_simp
          have : α1⁻¹ * α2 * β1 = α1⁻¹ * (β1 * α2) := by ring
          rw [‹α1⁻¹ * α2 * α1 = α2›, ‹α1⁻¹ * α2 * β1 = α1⁻¹ * (β1 * α2)›]; module
        have h2 : α2 • B.e1 + β2 • B.e2 = B.combo α2 β2 0 0 := by
          simp only [SympBasis.combo]; module
        rw [h1, h2, ← hdet']; congr 1; field_simp
    obtain ⟨r, hr⟩ := hsmul
    have hmem : α2 • B.e1 + β2 • B.e2 ∈ pyu.1 := by
      rw [hpyu_sp, ← hr]; exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
    exact hpy_ne (Subtype.ext ((eq_span_singleton_of_mem pyu.2 hmem hvy2_0).trans hpyv_sp.symm))
  have hiso_x : sympForm (B.combo α1 β1 (μ1 * β1) (μ1 * α1))
      (B.combo α2 β2 (μ2 * β2) (μ2 * α2)) = 0 :=
    x.2.2 _ (hpxu_x h1_in) _ (hpxv_x h2_in)
  rw [B.sympForm_combo] at hiso_x
  have hfac : (μ2 - μ1) * (α1 * β2 + β1 * α2) = 0 := by linear_combination hiso_x
  have hμ : μ1 = μ2 := (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hdet_ne)).symm
  subst hμ
  refine ⟨μ1, ?_⟩
  let S := Submodule.span E ({B.e1 + μ1 • B.f2, B.e2 + μ1 • B.f1} : Set (V4 E))
  have hmemS : ∀ α β : E, B.combo α β (μ1 * β) (μ1 * α) ∈ S := by
    intro α β
    have : B.combo α β (μ1 * β) (μ1 * α) =
        α • (B.e1 + μ1 • B.f2) + β • (B.e2 + μ1 • B.f1) := by
      simp only [SympBasis.combo]; module
    rw [this]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ α (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ β (Submodule.subset_span (Or.inr rfl)))
  have hpxu_S : pxu.1 ≤ S := by
    rw [eq_span_singleton_of_mem pxu.2 h1_in h1_0, Submodule.span_le]
    rintro _ rfl; exact hmemS α1 β1
  have hpxv_S : pxv.1 ≤ S := by
    rw [eq_span_singleton_of_mem pxv.2 h2_in h2_0, Submodule.span_le]
    rintro _ rfl; exact hmemS α2 β2
  have hx_le : x.1 ≤ S := by
    rw [← pt_sup_eq_line hpx_ne hpxu_x hpxv_x]; exact sup_le hpxu_S hpxv_S
  have hS_fr : Module.finrank E S = 2 := by
    refine span_pair_finrank_two (fun h0 => ?_) (fun h0 => ?_) (fun c hc => ?_)
    · have : B.combo 1 0 0 μ1 = 0 := by simp only [SympBasis.combo]; rw [← h0]; module
      exact one_ne_zero (B.combo_eq_zero_iff.mp this).1
    · have : B.combo 0 1 μ1 0 = 0 := by simp only [SympBasis.combo]; rw [← h0]; module
      exact one_ne_zero (B.combo_eq_zero_iff.mp this).2.1
    · have h1 : c • (B.e1 + μ1 • B.f2) = B.combo c 0 0 (c * μ1) := by
        simp only [SympBasis.combo]; module
      have h2 : B.e2 + μ1 • B.f1 = B.combo 0 1 μ1 0 := by simp only [SympBasis.combo]; module
      rw [h1, h2, B.combo_inj] at hc; exact zero_ne_one hc.2.1
  exact Submodule.eq_of_le_of_finrank_eq hx_le (by rw [x.2.1, hS_fr])

/-- In characteristic 2, `W(E)` is `J`-free. -/
theorem sympGraph_no_J_char2 {E : Type*} [Field E] [CharP E 2] :
    IsHFree graphJ (sympGraph E) := by
  refine ⟨fun φ => ?_⟩
  have hadj_bc : ∀ (s : Bool) (b : Fin 3) (c : Fin 2),
      (sympGraph E).Adj (φ (JVert.base s b)) (φ (JVert.sub s b c)) := fun s b c =>
    φ.toHom.map_rel (Or.inr (Or.inr
      ⟨s, Sum.inl b, Sum.inr (Sum.inr (b, c)), by simp [oneSubdivK3], rfl, rfl⟩))
  have hadj_cc : ∀ (s : Bool) (b : Fin 3) (c : Fin 2),
      (sympGraph E).Adj (φ (JVert.centre s c)) (φ (JVert.sub s b c)) := fun s b c =>
    φ.toHom.map_rel (Or.inr (Or.inr
      ⟨s, Sum.inr (Sum.inl c), Sum.inr (Sum.inr (b, c)), by simp [oneSubdivK3], rfl, rfl⟩))
  have hadj_join : ∀ s : Bool, (sympGraph E).Adj (φ JVert.joinV) (φ (JVert.baseX s)) := by
    intro s; cases s
    · exact φ.toHom.map_rel (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact φ.toHom.map_rel (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hne : ∀ a b : JVert, a ≠ b → φ a ≠ φ b := fun _ _ h heq => h (φ.injective heq)
  rcases hy : φ JVert.baseY with y | y
  · obtain ⟨l10, hl10, hy_l10⟩ := adj_symp_inl_iff.mp (hy ▸ hadj_bc false 1 0)
    obtain ⟨u0, hu0, hu0_l10⟩ := adj_symp_inr_iff.mp
      (hl10 ▸ SimpleGraph.Adj.symm (hadj_cc false 1 0))
    obtain ⟨l20, hl20, hu0_l20⟩ := adj_symp_inl_iff.mp (hu0 ▸ hadj_cc false 2 0)
    obtain ⟨z, hz, hz_l20⟩ := adj_symp_inr_iff.mp
      (hl20 ▸ SimpleGraph.Adj.symm (hadj_bc false 2 0))
    have hyz : y ≠ z := fun h => hne .baseY .baseZ (by simp) (by simpa [JVert.base, hy, h] using hz.symm)
    have huy : u0 ≠ y := fun h => hne (.centre false 0) .baseY (by simp) (by simp [hu0, hy, h])
    have huz : u0 ≠ z := fun h => hne (.centre false 0) .baseZ (by simp) (by simpa [JVert.base, hu0, h] using hz.symm)
    have hlne : l10 ≠ l20 := fun h =>
      hne (.sub false 1 0) (.sub false 2 0) (by simp) (by simp [hl10, hl20, h])
    have hnoniso := pt_noniso_of_common_nbr_distinct_lines hyz huy huz hlne hu0_l10 hy_l10 hu0_l20 hz_l20
    have hside : ∀ s : Bool, ∃ x : SympPt E, φ (.baseX s) = Sum.inl x ∧ x.1 ≤ y.1 ⊔ z.1 := by
      intro s
      obtain ⟨sy0, hsy0, hy_sy0⟩ := adj_symp_inl_iff.mp (hy ▸ hadj_bc s 1 0)
      obtain ⟨u, hu, hu_sy0⟩ := adj_symp_inr_iff.mp (hsy0 ▸ SimpleGraph.Adj.symm (hadj_cc s 1 0))
      obtain ⟨sz0, hsz0, hu_sz0⟩ := adj_symp_inl_iff.mp (hu ▸ hadj_cc s 2 0)
      obtain ⟨z', hz', hz_sz0⟩ := adj_symp_inr_iff.mp (hsz0 ▸ SimpleGraph.Adj.symm (hadj_bc s 2 0))
      have hz_eq : z = z' := Sum.inl.inj (hz.symm.trans hz'); subst z'
      obtain ⟨sx0, hsx0, hu_sx0⟩ := adj_symp_inl_iff.mp (hu ▸ hadj_cc s 0 0)
      obtain ⟨x, hx, hx_sx0⟩ := adj_symp_inr_iff.mp (hsx0 ▸ SimpleGraph.Adj.symm (hadj_bc s 0 0))
      obtain ⟨sy1, hsy1, hy_sy1⟩ := adj_symp_inl_iff.mp (hy ▸ hadj_bc s 1 1)
      obtain ⟨v, hv, hv_sy1⟩ := adj_symp_inr_iff.mp (hsy1 ▸ SimpleGraph.Adj.symm (hadj_cc s 1 1))
      obtain ⟨sz1, hsz1, hv_sz1⟩ := adj_symp_inl_iff.mp (hv ▸ hadj_cc s 2 1)
      obtain ⟨z'', hz'', hz_sz1⟩ := adj_symp_inr_iff.mp (hsz1 ▸ SimpleGraph.Adj.symm (hadj_bc s 2 1))
      have hz_eq2 : z = z'' := Sum.inl.inj (hz.symm.trans hz''); subst z''
      obtain ⟨sx1, hsx1, hv_sx1⟩ := adj_symp_inl_iff.mp (hv ▸ hadj_cc s 0 1)
      obtain ⟨x', hx', hx_sx1⟩ := adj_symp_inr_iff.mp (hsx1 ▸ SimpleGraph.Adj.symm (hadj_bc s 0 1))
      have hx_eq : x = x' := Sum.inl.inj (hx.symm.trans hx'); subst x'
      have huv : u ≠ v := fun h => hne (.centre s 0) (.centre s 1) (by simp) (by simp [hu, hv, h])
      exact ⟨x, hx, pt_le_span_of_two_centres hyz huv hu_sx0 hx_sx0 hu_sy0 hy_sy0 hu_sz0 hz_sz0
        hv_sx1 hx_sx1 hv_sy1 hy_sy1 hv_sz1 hz_sz1⟩
    obtain ⟨x0, hx0, hx0_yz⟩ := hside false
    obtain ⟨x1, hx1, hx1_yz⟩ := hside true
    obtain ⟨lam, hlam, hx0_l⟩ := adj_symp_inl_iff.mp (hx0 ▸ SimpleGraph.Adj.symm (hadj_join false))
    obtain ⟨lam', hlam', hx1_l⟩ := adj_symp_inl_iff.mp (hx1 ▸ SimpleGraph.Adj.symm (hadj_join true))
    have hlam_eq : lam = lam' := Sum.inr.inj (hlam.symm.trans hlam'); subst lam'
    have hxne : x0 ≠ x1 := fun h => hne (.baseX false) (.baseX true) (by decide) (by simp [hx0, hx1, h])
    exact two_pts_not_in_noniso_and_line hxne hyz hnoniso hx0_yz hx1_yz hx0_l hx1_l
  · obtain ⟨p10, hp10, hp10_y⟩ := adj_symp_inr_iff.mp (hy ▸ hadj_bc false 1 0)
    obtain ⟨u0, hu0, hp10_u0⟩ := adj_symp_inl_iff.mp
      (hp10 ▸ SimpleGraph.Adj.symm (hadj_cc false 1 0))
    obtain ⟨p20, hp20, hp20_u0⟩ := adj_symp_inr_iff.mp (hu0 ▸ hadj_cc false 2 0)
    obtain ⟨z, hz, hp20_z⟩ := adj_symp_inl_iff.mp (hp20 ▸ SimpleGraph.Adj.symm (hadj_bc false 2 0))
    obtain ⟨p00, hp00, hp00_u0⟩ := adj_symp_inr_iff.mp (hu0 ▸ hadj_cc false 0 0)
    have hyz_ne : y ≠ z := fun h => hne .baseY .baseZ (by decide) (by simpa [JVert.base, hy, h] using hz.symm)
    have huy_ne : u0 ≠ y := fun h => hne (.centre false 0) .baseY (by decide) (by simp [hu0, hy, h])
    have huz_ne : u0 ≠ z := fun h => hne (.centre false 0) .baseZ (by decide) (by simpa [JVert.base, hu0, h] using hz.symm)
    have hp_ne : p10 ≠ p20 := fun h =>
      hne (.sub false 1 0) (.sub false 2 0) (by decide) (by simp [hp10, hp20, h])
    have hp01 : p00 ≠ p10 := fun h =>
      hne (.sub false 0 0) (.sub false 1 0) (by decide) (by simp [hp00, hp10, h])
    have hp02 : p00 ≠ p20 := fun h =>
      hne (.sub false 0 0) (.sub false 2 0) (by decide) (by simp [hp00, hp20, h])
    have hdisj := sympLine_disjoint_of_transversal hyz_ne huy_ne huz_ne
      hp10_u0 hp10_y hp20_u0 hp20_z hp_ne
    obtain ⟨B, _, _, hy_sp, hz_sp, _, _, _, _⟩ :=
      exists_core_symp_basis hdisj hp10_u0 hp10_y hp20_u0 hp20_z hp00_u0 hp01 hp02
    have hside : ∀ s : Bool, ∃ (x : SympLine E) (μ : E), φ (.baseX s) = Sum.inr x ∧
        x.1 = Submodule.span E ({B.e1 + μ • B.f2, B.e2 + μ • B.f1} : Set (V4 E)) := by
      intro s
      obtain ⟨pyu, hpyu, hpyu_y⟩ := adj_symp_inr_iff.mp (hy ▸ hadj_bc s 1 0)
      obtain ⟨u, hu, hpyu_u⟩ := adj_symp_inl_iff.mp (hpyu ▸ SimpleGraph.Adj.symm (hadj_cc s 1 0))
      obtain ⟨pzu, hpzu, hpzu_u⟩ := adj_symp_inr_iff.mp (hu ▸ hadj_cc s 2 0)
      obtain ⟨z', hz', hpzu_z⟩ := adj_symp_inl_iff.mp (hpzu ▸ SimpleGraph.Adj.symm (hadj_bc s 2 0))
      have hz_eq : z = z' := Sum.inr.inj (hz.symm.trans hz'); subst z'
      obtain ⟨pxu, hpxu, hpxu_u⟩ := adj_symp_inr_iff.mp (hu ▸ hadj_cc s 0 0)
      obtain ⟨x, hx, hpxu_x⟩ := adj_symp_inl_iff.mp (hpxu ▸ SimpleGraph.Adj.symm (hadj_bc s 0 0))
      obtain ⟨pyv, hpyv, hpyv_y⟩ := adj_symp_inr_iff.mp (hy ▸ hadj_bc s 1 1)
      obtain ⟨v, hv, hpyv_v⟩ := adj_symp_inl_iff.mp (hpyv ▸ SimpleGraph.Adj.symm (hadj_cc s 1 1))
      obtain ⟨pzv, hpzv, hpzv_v⟩ := adj_symp_inr_iff.mp (hv ▸ hadj_cc s 2 1)
      obtain ⟨z'', hz'', hpzv_z⟩ := adj_symp_inl_iff.mp (hpzv ▸ SimpleGraph.Adj.symm (hadj_bc s 2 1))
      have hz_eq2 : z = z'' := Sum.inr.inj (hz.symm.trans hz''); subst z''
      obtain ⟨pxv, hpxv, hpxv_v⟩ := adj_symp_inr_iff.mp (hv ▸ hadj_cc s 0 1)
      obtain ⟨x', hx', hpxv_x⟩ := adj_symp_inl_iff.mp (hpxv ▸ SimpleGraph.Adj.symm (hadj_bc s 0 1))
      have hx_eq : x = x' := Sum.inr.inj (hx.symm.trans hx'); subst x'
      obtain ⟨μ, hμ⟩ := line_S2_third_base_char2 B hy_sp hz_sp
        hpxu_x hpxu_u hpyu_y hpyu_u hpzu_z hpzu_u
        hpxv_x hpxv_v hpyv_y hpyv_v hpzv_z hpzv_v
        (fun h => hne (.sub s 0 0) (.sub s 1 0) (by simp) (by simp [hpxu, hpyu, h]))
        (fun h => hne (.sub s 0 0) (.sub s 2 0) (by simp) (by simp [hpxu, hpzu, h]))
        (fun h => hne (.sub s 0 1) (.sub s 1 1) (by simp) (by simp [hpxv, hpyv, h]))
        (fun h => hne (.sub s 0 1) (.sub s 2 1) (by simp) (by simp [hpxv, hpzv, h]))
        (fun h => hne (.sub s 1 0) (.sub s 1 1) (by simp) (by simp [hpyu, hpyv, h]))
        (fun h => hne (.sub s 0 0) (.sub s 0 1) (by simp) (by simp [hpxu, hpxv, h]))
      exact ⟨x, μ, hx, hμ⟩
    obtain ⟨x0, μ0, hx0, hx0_sp⟩ := hside false
    obtain ⟨x1, μ1, hx1, hx1_sp⟩ := hside true
    have hμ_ne : μ0 ≠ μ1 := fun h =>
      hne (.baseX false) (.baseX true) (by decide)
        (by rw [hx0, hx1]; congr 1; exact Subtype.ext (by rw [hx0_sp, hx1_sp, h]))
    obtain ⟨q, hq, hq_x0⟩ := adj_symp_inr_iff.mp (hx0 ▸ SimpleGraph.Adj.symm (hadj_join false))
    obtain ⟨q', hq', hq_x1⟩ := adj_symp_inr_iff.mp (hx1 ▸ SimpleGraph.Adj.symm (hadj_join true))
    have hq_eq : q = q' := Sum.inl.inj (hq.symm.trans hq'); subst q'
    obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_finrank_one q.2
    obtain ⟨c1, c2, hc⟩ := Submodule.mem_span_pair.mp (hx0_sp ▸ hq_x0 hw)
    obtain ⟨d1, d2, hd⟩ := Submodule.mem_span_pair.mp (hx1_sp ▸ hq_x1 hw)
    have heq : B.combo c1 c2 (c2 * μ0) (c1 * μ0) = B.combo d1 d2 (d2 * μ1) (d1 * μ1) := by
      have h1 : B.combo c1 c2 (c2 * μ0) (c1 * μ0) =
          c1 • (B.e1 + μ0 • B.f2) + c2 • (B.e2 + μ0 • B.f1) := by
        simp only [SympBasis.combo]; module
      have h2 : B.combo d1 d2 (d2 * μ1) (d1 * μ1) =
          d1 • (B.e1 + μ1 • B.f2) + d2 • (B.e2 + μ1 • B.f1) := by
        simp only [SympBasis.combo]; module
      rw [h1, h2, hc, hd]
    rcases B.combo_inj.mp heq with ⟨rfl, rfl, hf1, hf2⟩
    have hc1 : c1 = 0 := (mul_eq_zero.mp (by linear_combination hf2)).resolve_right (sub_ne_zero.mpr hμ_ne)
    have hc2 : c2 = 0 := (mul_eq_zero.mp (by linear_combination hf1)).resolve_right (sub_ne_zero.mpr hμ_ne)
    rw [hc1, hc2, zero_smul, zero_smul, add_zero] at hc
    exact hw0 hc.symm

/-! ### Individual and pair asymptotic lower bounds -/

private lemma bddAbove_extremalNumber {W : Type*} (n : ℕ) (H : SimpleGraph W) :
    BddAbove { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree H G ∧ G.edgeSet.ncard = m } := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro _ ⟨G, _, rfl⟩
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard (Set.subset_univ G.edgeSet) (Set.toFinite _)

private lemma bddAbove_extremalPair {W₁ W₂ : Type*} (n : ℕ)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    BddAbove { m : ℕ | ∃ G : SimpleGraph (Fin n),
      IsHFree H₁ G ∧ IsHFree H₂ G ∧ G.edgeSet.ncard = m } := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro _ ⟨G, _, _, rfl⟩
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard (Set.subset_univ G.edgeSet) (Set.toFinite _)

private lemma nonempty_extremalPair_of_edges {W₁ W₂ : Type*} (n : ℕ)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (he1 : ∃ u v, H₁.Adj u v) (he2 : ∃ u v, H₂.Adj u v) :
    { m : ℕ | ∃ G : SimpleGraph (Fin n),
      IsHFree H₁ G ∧ IsHFree H₂ G ∧ G.edgeSet.ncard = m }.Nonempty := by
  refine ⟨0, ⊥, ⟨fun φ => ?_⟩, ⟨fun φ => ?_⟩, by simp⟩
  · rcases he1 with ⟨u, v, h⟩; exact φ.toHom.map_rel h
  · rcases he2 with ⟨u, v, h⟩; exact φ.toHom.map_rel h

private lemma extremalPair_le_left {W₁ W₂ : Type*} (n : ℕ)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (he1 : ∃ u v, H₁.Adj u v) (he2 : ∃ u v, H₂.Adj u v) :
    extremalPair n H₁ H₂ ≤ extremalNumber n H₁ := by
  refine csSup_le_csSup (bddAbove_extremalNumber n H₁) (nonempty_extremalPair_of_edges n he1 he2) ?_
  rintro _ ⟨G, h1, _, rfl⟩; exact ⟨G, h1, rfl⟩

private lemma extremalPair_le_right {W₁ W₂ : Type*} (n : ℕ)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (he1 : ∃ u v, H₁.Adj u v) (he2 : ∃ u v, H₂.Adj u v) :
    extremalPair n H₁ H₂ ≤ extremalNumber n H₂ := by
  refine csSup_le_csSup (bddAbove_extremalNumber n H₂) (nonempty_extremalPair_of_edges n he1 he2) ?_
  rintro _ ⟨G, _, h2, rfl⟩; exact ⟨G, h2, rfl⟩

private lemma isHFree_of_pushforward {V U W : Type*} {G : SimpleGraph V}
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
            have h1 := e.injective ((hmem w₁).choose_spec.trans hu.symm)
            have h2 := e.injective ((hmem w₂).choose_spec.trans hv.symm)
            rwa [h1, h2] }
      injective' := fun w₁ w₂ h => by
        apply φ.injective
        change φ w₁ = φ w₂
        rw [← (hmem w₁).choose_spec, ← (hmem w₂).choose_spec]
        exact congrArg e h }

private lemma extremalPair_ge_of_embed {V W₁ W₂ : Type*} [Fintype V]
    {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {n : ℕ}
    (hcard : Fintype.card V ≤ n)
    (hno1 : ∀ w : W₁, ∃ w', H₁.Adj w w')
    (hno2 : ∀ w : W₂, ∃ w', H₂.Adj w w')
    (hf1 : IsHFree H₁ G) (hf2 : IsHFree H₂ G) :
    G.edgeSet.ncard ≤ extremalPair n H₁ H₂ := by
  let e : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcard)
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun a b => ∃ u v : V, e u = a ∧ e v = b ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨u, v, hu, hv, h⟩ => ⟨v, u, hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨u, v, hu, hv, h⟩ => by
        have := e.injective (hu.trans hv.symm); subst this; exact G.loopless.irrefl u h⟩ }
  let embCopy : G.Copy G' :=
    { toHom :=
        { toFun := e
          map_rel' := fun {u v} h => ⟨u, v, rfl, rfl, h⟩ }
      injective' := e.injective }
  have hedge : G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective embCopy.mapEdgeSet embCopy.mapEdgeSet.injective
  exact hedge.trans (le_csSup (bddAbove_extremalPair n H₁ H₂)
    ⟨G', isHFree_of_pushforward (fun _ _ h => h) hno1 hf1,
      isHFree_of_pushforward (fun _ _ h => h) hno2 hf2, rfl⟩)

private lemma cycle6_no_isolated : ∀ i : Fin 6, ∃ j, cycle6.Adj i j := fun i =>
  ⟨⟨(i.val + 1) % 6, by omega⟩, Or.inl rfl⟩

private lemma graphJ_no_isolated : ∀ v : JVert, ∃ w, graphJ.Adj v w := by
  intro v
  cases v with
  | baseX s =>
    cases s
    · exact ⟨.joinV, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨.joinV, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
  | baseY =>
    exact ⟨.sub false 1 0, Or.inr (Or.inr
      ⟨false, Sum.inl 1, Sum.inr (Sum.inr (1, 0)), by simp [oneSubdivK3], rfl, rfl⟩)⟩
  | baseZ =>
    exact ⟨.sub false 2 0, Or.inr (Or.inr
      ⟨false, Sum.inl 2, Sum.inr (Sum.inr (2, 0)), by simp [oneSubdivK3], rfl, rfl⟩)⟩
  | joinV => exact ⟨.baseX false, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  | centre s c =>
    exact ⟨.sub s 0 c, Or.inr (Or.inr
      ⟨s, Sum.inr (Sum.inl c), Sum.inr (Sum.inr (0, c)), by simp [oneSubdivK3], rfl, rfl⟩)⟩
  | sub s b c =>
    exact ⟨.centre s c, Or.inr (Or.inr
      ⟨s, Sum.inr (Sum.inr (b, c)), Sum.inr (Sum.inl c), by simp [oneSubdivK3], rfl, rfl⟩)⟩

private lemma graphK_no_isolated : ∀ v : KVert, ∃ w, graphK.Adj v w := by
  intro v
  cases v with
  | seam s => exact ⟨.seam (!s), embS3InKCopy s |>.toHom.map_rel
      (a := Sum.inr (Sum.inl 0)) (b := Sum.inr (Sum.inr (0, 0))) (by simp [oneSubdivK3])⟩
  | base s b =>
    refine ⟨embS3InK s (Sum.inr (Sum.inr (b, 1))),
      ⟨s, Sum.inl b, Sum.inr (Sum.inr (b, 1)), by simp [oneSubdivK3], rfl, rfl⟩⟩
  | centre s c =>
    refine ⟨embS3InK s (Sum.inr (Sum.inr (0, c.succ))),
      ⟨s, Sum.inr (Sum.inl c.succ), Sum.inr (Sum.inr (0, c.succ)),
        by simp [oneSubdivK3], rfl, rfl⟩⟩
  | sub s p =>
    refine ⟨.base s p.1.1,
      ⟨s, Sum.inr (Sum.inr p.1), Sum.inl p.1.1, by simp [oneSubdivK3],
        by simp [embS3InK, p.2], rfl⟩⟩

private lemma graphH_no_isolated (m : ℕ) : ∀ v : HVert m, ∃ w, (graphH m).Adj v w := by
  intro v
  cases v with
  | coreU => exact ⟨.coreLam, Or.inl trivial⟩
  | coreY => exact ⟨.coreMidY, Or.inr trivial⟩
  | coreZ => exact ⟨.coreMidZ, Or.inr trivial⟩
  | coreLam => exact ⟨.coreU, Or.inr trivial⟩
  | coreMidY => exact ⟨.coreY, Or.inl trivial⟩
  | coreMidZ => exact ⟨.coreZ, Or.inl trivial⟩
  | petalV i => exact ⟨.petalC i, Or.inl rfl⟩
  | petalMidY i => exact ⟨.coreY, Or.inl trivial⟩
  | petalMidZ i => exact ⟨.coreZ, Or.inl trivial⟩
  | petalC i => exact ⟨.petalX i, Or.inl rfl⟩
  | petalX i => exact ⟨.coreLam, Or.inl trivial⟩

private lemma ex_pair_lower_of_prime_family {W : Type*} {H : SimpleGraph W}
    (hno : ∀ w : W, ∃ w', H.Adj w w')
    (p : ℕ) [hp : Fact p.Prime]
    (hfree : ∀ (k : ℕ), k ≠ 0 → IsHFree H (sympGraph (GaloisField p k))) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalPair n cycle6 H : ℝ) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : (0 : ℝ) < (2 * p : ℝ) ^ 4 := by positivity
  refine ⟨((2 * p : ℝ) ^ 4)⁻¹, inv_pos.mpr hp_pos, 8 * p ^ 3, fun n hn => ?_⟩
  have hex : ∃ k : ℕ, n < 8 * (p ^ (k + 1)) ^ 3 := by
    refine ⟨n, ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ p ^ (n + 1) :=
      (Nat.pow_le_pow_left hp2 n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
    have h3 : p ^ (n + 1) ≤ (p ^ (n + 1)) ^ 3 :=
      Nat.le_self_pow (by decide) _
    omega
  let : DecidablePred (fun k : ℕ => n < 8 * (p ^ (k + 1)) ^ 3) := inferInstance
  let k := Nat.find hex
  have hk_lt : n < 8 * (p ^ (k + 1)) ^ 3 := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, zero_add, pow_one] at hk_lt
    omega
  have hk_le : 8 * (p ^ k) ^ 3 ≤ n := by
    have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)] at hprev
    omega
  let E := GaloisField p k
  let : Fintype E := Fintype.ofFinite E
  have hQ : Fintype.card E = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk0
  set Q := p ^ k
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow k p (by omega)
  have hcardV : Fintype.card (SympPt E ⊕ SympLine E) ≤ n := by
    rw [Fintype.card_sum, sympPt_card, sympLine_card, hQ]
    have h1 : Q + 1 ≤ 2 * Q := by omega
    have h2 : Q ^ 2 + 1 ≤ 2 * Q ^ 2 := by
      have : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q (by omega); omega
    have h3 : (Q + 1) * (Q ^ 2 + 1) ≤ 4 * Q ^ 3 := by
      calc (Q + 1) * (Q ^ 2 + 1) ≤ (2 * Q) * (2 * Q ^ 2) := Nat.mul_le_mul h1 h2
        _ = 4 * Q ^ 3 := by ring
    omega
  have hedge : Q ^ 4 ≤ (sympGraph E).edgeSet.ncard := by
    rw [sympGraph_edgeCount, hQ]
    have h1 : Q ^ 2 ≤ (Q + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ Q) 2
    have h2 : Q ^ 2 ≤ Q ^ 2 + 1 := Nat.le_succ _
    calc Q ^ 4 = Q ^ 2 * Q ^ 2 := by ring
      _ ≤ (Q + 1) ^ 2 * (Q ^ 2 + 1) := Nat.mul_le_mul h1 h2
  have hex_ge : Q ^ 4 ≤ extremalPair n cycle6 H :=
    hedge.trans (extremalPair_ge_of_embed hcardV cycle6_no_isolated hno
      (sympGraph_C6_free E) (hfree k hk0))
  have hn_le_nat : n ≤ (2 * p * Q) ^ 3 := by
    have : 8 * (p ^ (k + 1)) ^ 3 = (2 * p * Q) ^ 3 := by
      simp only [Q, pow_succ]; ring
    omega
  have hn_le_real : (n : ℝ) ≤ (2 * (p : ℝ) * (Q : ℝ)) ^ (3 : ℕ) := by exact_mod_cast hn_le_nat
  have hrpow : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 * (p : ℝ) * (Q : ℝ)) ^ (4 : ℕ) := by
    have hnn : 0 ≤ 2 * (p : ℝ) * (Q : ℝ) := by positivity
    calc (n : ℝ) ^ ((4 : ℝ) / 3)
        ≤ ((2 * (p : ℝ) * (Q : ℝ)) ^ (3 : ℕ)) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_real (by norm_num)
      _ = ((2 * (p : ℝ) * (Q : ℝ)) ^ ((3 : ℕ) : ℝ)) ^ ((4 : ℝ) / 3) := by
          rw [Real.rpow_natCast]
      _ = (2 * (p : ℝ) * (Q : ℝ)) ^ (((3 : ℕ) : ℝ) * ((4 : ℝ) / 3)) :=
          (Real.rpow_mul hnn _ _).symm
      _ = (2 * (p : ℝ) * (Q : ℝ)) ^ ((4 : ℕ) : ℝ) := by norm_num
      _ = (2 * (p : ℝ) * (Q : ℝ)) ^ (4 : ℕ) := Real.rpow_natCast _ 4
  have hQ4_le : ((Q : ℝ) ^ (4 : ℕ)) ≤ (extremalPair n cycle6 H : ℝ) := by exact_mod_cast hex_ge
  rw [inv_mul_le_iff₀ hp_pos]
  calc (n : ℝ) ^ ((4 : ℝ) / 3)
      ≤ (2 * (p : ℝ) * (Q : ℝ)) ^ (4 : ℕ) := hrpow
    _ = (2 * (p : ℝ)) ^ 4 * (Q : ℝ) ^ 4 := by ring
    _ ≤ (2 * (p : ℝ)) ^ 4 * (extremalPair n cycle6 H : ℝ) :=
        mul_le_mul_of_nonneg_left hQ4_le hp_pos.le

/-- `ex(n, {C_6, J}) = Ω(n^{4/3})`. -/
theorem ex_pair_C6_J_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalPair n cycle6 graphJ : ℝ) :=
  ex_pair_lower_of_prime_family graphJ_no_isolated 2 (fun k _ =>
    let hc : CharP (GaloisField 2 k) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 k)).injective 2
    @sympGraph_no_J_char2 (GaloisField 2 k) _ hc)

/-- `ex(n, {C_6, K}) = Ω(n^{4/3})`. -/
theorem ex_pair_C6_K_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalPair n cycle6 graphK : ℝ) :=
  ex_pair_lower_of_prime_family graphK_no_isolated 3 (fun k _ => by
    have hc : CharP (GaloisField 3 k) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (GaloisField 3 k)).injective 3
    refine sympGraph_no_K_odd fun h2 => ?_
    have hd : 3 ∣ 2 := (hc.cast_eq_zero_iff 2).mp (by simpa using h2)
    omega)

/-- `ex(n, {C_6, H_m}) = Ω(n^{4/3})` for all `m ≥ 2`. -/
theorem ex_pair_C6_Hm_lower (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalPair n cycle6 (graphH m) : ℝ) :=
  ex_pair_lower_of_prime_family (graphH_no_isolated m) 2 (fun k _ =>
    let hc : CharP (GaloisField 2 k) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 k)).injective 2
    @sympGraph_no_Hm_char2 (GaloisField 2 k) _ hc m hm)

/-- `ex(n, C_6) = Ω(n^{4/3})`. -/
theorem ex_C6_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalNumber n cycle6 : ℝ) := by
  obtain ⟨c, hc, N₀, hN⟩ := ex_pair_C6_J_lower
  exact ⟨c, hc, N₀, fun n hn => (hN n hn).trans (Nat.cast_le.mpr
    (extremalPair_le_left n ⟨0, 1, Or.inl rfl⟩ ⟨.joinV, .baseX false, Or.inl ⟨rfl, Or.inl rfl⟩⟩))⟩

/-- `ex(n, J) = Ω(n^{4/3})`. -/
theorem ex_J_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalNumber n graphJ : ℝ) := by
  obtain ⟨c, hc, N₀, hN⟩ := ex_pair_C6_J_lower
  exact ⟨c, hc, N₀, fun n hn => (hN n hn).trans (Nat.cast_le.mpr
    (extremalPair_le_right n ⟨0, 1, Or.inl rfl⟩ ⟨.joinV, .baseX false, Or.inl ⟨rfl, Or.inl rfl⟩⟩))⟩

/-- `ex(n, K) = Ω(n^{4/3})`. -/
theorem ex_K_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalNumber n graphK : ℝ) := by
  obtain ⟨c, hc, N₀, hN⟩ := ex_pair_C6_K_lower
  exact ⟨c, hc, N₀, fun n hn => (hN n hn).trans (Nat.cast_le.mpr
    (extremalPair_le_right n ⟨0, 1, Or.inl rfl⟩
      ⟨.seam false, .seam true, (embS3InKCopy false).toHom.map_rel
        (a := Sum.inr (Sum.inl 0)) (b := Sum.inr (Sum.inr (0, 0))) (by simp [oneSubdivK3])⟩))⟩

/-- `ex(n, H_m) = Ω(n^{4/3})` for all `m ≥ 2`. -/
theorem ex_Hm_lower (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalNumber n (graphH m) : ℝ) := by
  obtain ⟨c, hc, N₀, hN⟩ := ex_pair_C6_Hm_lower m hm
  exact ⟨c, hc, N₀, fun n hn => (hN n hn).trans (Nat.cast_le.mpr
    (extremalPair_le_right n ⟨0, 1, Or.inl rfl⟩ ⟨.coreU, .coreLam, Or.inl trivial⟩))⟩

end Compactness
