import Compactness

/-!
# Definitional, signature, and axiom verification for `Compactness`

Included in `defaultTargets` so every build checks:
1. Definitional unfolding identities (`rfl`) for the core extremal-number,
   graph-property, threshold, and Jacobian definitions (with full `J`, `K`, `H_m`,
   `S_j`, and `C_6` definitions directly in `Compactness/Defs.lean`).
2. Exact top-level statement signatures of all four paper claims (Theorems 1–2
   and Lemmas 3–4) plus key supporting results.
3. Standard-only axioms `[propext, Classical.choice, Quot.sound]` across all 16
   exported theorems (zero external theorems, zero custom axioms).
-/

open Compactness

-- 1. Definitional unfolding checks (`rfl`):

example {V W : Type} (H : SimpleGraph W) (G : SimpleGraph V) :
    IsHFree H G = IsEmpty (H.Copy G) := rfl

example {W : Type} (n : ℕ) (H : SimpleGraph W) :
    extremalNumber n H =
      sSup { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree H G ∧ G.edgeSet.ncard = m } := rfl

example {W₁ W₂ : Type} (n : ℕ) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    extremalPair n H₁ H₂ =
      sSup { m : ℕ | ∃ G : SimpleGraph (Fin n),
        IsHFree H₁ G ∧ IsHFree H₂ G ∧ G.edgeSet.ncard = m } := rfl

example {W₁ W₂ W₃ : Type} (n : ℕ)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃) :
    extremalTriple n H₁ H₂ H₃ =
      sSup { m : ℕ | ∃ G : SimpleGraph (Fin n),
        IsHFree H₁ G ∧ IsHFree H₂ G ∧ IsHFree H₃ G ∧ G.edgeSet.ncard = m } := rfl

example (i j : Fin 6) :
    cycle6.Adj i j = ((i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val) := rfl

example : m0Threshold = 7540 ^ 7 + 25 := rfl

example {V : Type} (G : SimpleGraph V) :
    IsBipartite G = ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v := rfl

example {V : Type} [Fintype V] (G : SimpleGraph V) :
    IsTwoConnected G = (3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce { u : V | u ≠ v }).Connected) := rfl

example {V : Type} (G : SimpleGraph V) (g : ℕ) :
    GirthEq G g =
      ((∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → g ≤ p.length) ∧
        ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = g) := rfl

example {V : Type} (G : SimpleGraph V) (Δ : ℕ) :
    MaxDegEq G Δ =
      ((∀ v : V, (G.neighborSet v).ncard ≤ Δ) ∧ ∃ v : V, (G.neighborSet v).ncard = Δ) := rfl

example {k : Type} [CommRing k] {r : ℕ}
    (f : Fin r → MvPolynomial (Fin r) k) (x : Fin r → k) (i j : Fin r) :
    jacobianAt f x i j = MvPolynomial.eval x (MvPolynomial.pderiv j (f i)) := rfl

-- 2. Exact top-level statement signatures:

-- Claim 1: two_graphs (Theorem 1, `\label{pair}`)
example :
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalNumber n graphJ : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n graphJ : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (extremalNumber n graphK : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n graphK : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalPair n graphJ graphK : ℝ) ≤ C * (n : ℝ) ^ ((94 : ℝ) / 71)) ∧
    (Fintype.card JVert = 21 ∧ graphJ.edgeSet.ncard = 26 ∧
      IsBipartite graphJ ∧ IsTwoConnected graphJ ∧ GirthEq graphJ 8 ∧ MaxDegEq graphJ 4) ∧
    (Fintype.card KVert = 28 ∧ graphK.edgeSet.ncard = 35 ∧
      IsBipartite graphK ∧ IsTwoConnected graphK ∧ GirthEq graphK 8 ∧ MaxDegEq graphK 4) :=
  Compactness.theorem_pair

-- Claim 2: jet_interpolation (Lemma 3, `\label{interpolation}`)
example :
    ∀ {k : Type} [Field k] (r s : ℕ)
      (pts : Fin s → (Fin r → k)), Function.Injective pts →
      ∀ (vals : Fin s → k) (grads : Fin s → (Fin r → k)),
        ∃ F : MvPolynomial (Fin r) k,
          F.totalDegree ≤ 2 * s - 1 ∧
          (∀ i : Fin s, MvPolynomial.eval (pts i) F = vals i) ∧
          (∀ i : Fin s, ∀ j : Fin r,
            MvPolynomial.eval (pts i) (MvPolynomial.pderiv j F) = grads i j) :=
  @Compactness.lemma_interpolation

-- Claim 3: nonsingular_zeros (Lemma 4, `\label{nonsingular}`)
example :
    ∀ {k : Type} [Field k] (r D : ℕ)
      (f : Fin r → MvPolynomial (Fin r) k), (∀ i : Fin r, (f i).totalDegree ≤ D) →
      let Z : Set (Fin r → k) :=
        { x | (∀ i, MvPolynomial.eval x (f i) = 0) ∧ IsUnit (jacobianAt f x).det }
      Z.Finite ∧ Z.ncard ≤ (D + 1) ^ r :=
  @Compactness.lemma_nonsingular

-- Claim 4: three_graphs (Theorem 2, `\label{triple}`)
example :
    (∀ m : ℕ, 2 ≤ m →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (extremalTriple n cycle6 graphK (graphH m) : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 7)) ∧
    (∀ m : ℕ, 7540 ^ 7 + 25 ≤ m →
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) ^ ((9 : ℝ) / 7) ≤ (extremalTriple n cycle6 graphK (graphH m) : ℝ)) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
          (min (extremalNumber n cycle6)
            (min (extremalNumber n graphK) (extremalNumber n (graphH m))) : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (min (extremalNumber n cycle6)
          (min (extremalNumber n graphK) (extremalNumber n (graphH m))) : ℝ) ≤
            C * (n : ℝ) ^ ((4 : ℝ) / 3))) :=
  Compactness.theorem_triple

-- Supporting results: H_m structure, girth-8 extraction, and pairwise lower bounds
example :
    ∀ (m : ℕ), 2 ≤ m →
      Fintype.card (HVert m) = 6 + 5 * m ∧ (graphH m).edgeSet.ncard = 5 + 7 * m ∧
      IsBipartite (graphH m) ∧ IsTwoConnected (graphH m) ∧ GirthEq (graphH m) 8 :=
  @Compactness.graphH_props

example :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), IsHFree cycle6 G →
      ∃ H ≤ G, IsBipartite H ∧ GirthAtLeast H 8 ∧ G.edgeSet.ncard ≤ 4 * H.edgeSet.ncard :=
  @Compactness.girth8_of_C6_free

-- 3. Standard-axiom audit:

/-- info: 'Compactness.theorem_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.theorem_pair

/-- info: 'Compactness.theorem_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.theorem_triple

/-- info: 'Compactness.lemma_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.lemma_interpolation

/-- info: 'Compactness.lemma_nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.lemma_nonsingular

/-- info: 'Compactness.graphJ_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.graphJ_props

/-- info: 'Compactness.graphK_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.graphK_props

/-- info: 'Compactness.graphH_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.graphH_props

/-- info: 'Compactness.girth8_of_C6_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.girth8_of_C6_free

/-- info: 'Compactness.ex_C6_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.ex_C6_upper

/-- info: 'Compactness.ex_J_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.ex_J_upper

/-- info: 'Compactness.ex_K_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.ex_K_upper

/-- info: 'Compactness.ex_pair_JK_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.ex_pair_JK_upper

/-- info: 'Compactness.ex_triple_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.ex_triple_upper

/-- info: 'Compactness.ex_pair_C6_J_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.ex_pair_C6_J_lower

/-- info: 'Compactness.ex_pair_C6_K_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.ex_pair_C6_K_lower

/-- info: 'Compactness.ex_triple_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compactness.ex_triple_lower
