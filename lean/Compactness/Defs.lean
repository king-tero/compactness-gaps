import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core definitions for compactness gaps of two and three forbidden graphs

Faithful definitions of `S_j`, `J`, `K`, `H_m`, `C_6`, Turán extremal numbers
for one, two, and three forbidden graphs (non-induced subgraphs), bipartiteness,
2-connectivity, exact girth, and exact maximum degree matching `compactness.tex`.
-/

namespace Compactness

/-- Non-induced subgraph freeness: no injective graph homomorphism `H → G`. -/
def IsHFree {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  IsEmpty (H.Copy G)

/-- Turán number `ex(n, H)`: maximum edge count of an `H`-free graph on `Fin n`. -/
noncomputable def extremalNumber {W : Type*} (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree H G ∧ G.edgeSet.ncard = m }

/-- Joint Turán number `ex(n, {H₁, H₂})`. -/
noncomputable def extremalPair {W₁ W₂ : Type*} (n : ℕ)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : ℕ :=
  sSup { m : ℕ | ∃ G : SimpleGraph (Fin n),
    IsHFree H₁ G ∧ IsHFree H₂ G ∧ G.edgeSet.ncard = m }

/-- Joint Turán number `ex(n, {H₁, H₂, H₃})`. -/
noncomputable def extremalTriple {W₁ W₂ W₃ : Type*} (n : ℕ)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (H₃ : SimpleGraph W₃) : ℕ :=
  sSup { m : ℕ | ∃ G : SimpleGraph (Fin n),
    IsHFree H₁ G ∧ IsHFree H₂ G ∧ IsHFree H₃ G ∧ G.edgeSet.ncard = m }

/-- Explicit two-part bipartite graph on `V₁` and `V₂`. -/
structure BipGraph (V₁ V₂ : Type*) where
  adj : V₁ → V₂ → Prop

/-- Underlying simple graph on `V₁ ⊕ V₂`. -/
def BipGraph.toSimpleGraph {V₁ V₂ : Type*} (G : BipGraph V₁ V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | Sum.inl u, Sum.inr v => G.adj u v
    | Sum.inr v, Sum.inl u => G.adj u v
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Proper 2-colourability. -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Standard vertex 2-connectivity: at least 3 vertices and deleting any vertex leaves
    a connected graph. -/
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce { u : V | u ≠ v }).Connected

/-- Girth is at least `g`. -/
def GirthAtLeast {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → g ≤ p.length

/-- Exact girth equal to `g`. -/
def GirthEq {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  GirthAtLeast G g ∧ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = g

/-- Exact maximum degree equal to `Δ`. -/
def MaxDegEq {V : Type*} (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  (∀ v : V, (G.neighborSet v).ncard ≤ Δ) ∧ ∃ v : V, (G.neighborSet v).ncard = Δ

/-- The 6-cycle `C_6`. -/
def cycle6 : SimpleGraph (Fin 6) where
  Adj i j := (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i h; omega⟩

/-- One-subdivision `S_j` of `K_{3, j}`: bases `Fin 3`, centres `Fin j`, and
    subdivision vertices `Fin 3 × Fin j`. -/
abbrev SubdivVert (j : ℕ) := Fin 3 ⊕ Fin j ⊕ (Fin 3 × Fin j)

/-- Simple graph `S_j`. -/
def oneSubdivK3 (j : ℕ) : SimpleGraph (SubdivVert j) where
  Adj u v :=
    match u, v with
    | Sum.inl b, Sum.inr (Sum.inr (b', _)) => b = b'
    | Sum.inr (Sum.inr (b', _)), Sum.inl b => b = b'
    | Sum.inr (Sum.inl c), Sum.inr (Sum.inr (_, c')) => c = c'
    | Sum.inr (Sum.inr (_, c')), Sum.inr (Sum.inl c) => c = c'
    | _, _ => False
  symm := ⟨by
    rintro (b | c | ⟨b, c⟩) (b' | c' | ⟨b', c'⟩) h <;> exact h⟩
  loopless := ⟨by
    rintro (b | c | ⟨b, c⟩) h <;> exact h⟩

/-- Vertex type of `J` (21 vertices): two copies of `S_2` sharing bases `y, z`,
    with a fresh vertex joining `x` and `x'`. -/
inductive JVert where
  | baseX (side : Bool)
  | baseY
  | baseZ
  | joinV
  | centre (side : Bool) (c : Fin 2)
  | sub (side : Bool) (b : Fin 3) (c : Fin 2)
  deriving DecidableEq

/-- Base vertex of side `s` and index `b : Fin 3` in `J`. -/
def JVert.base (s : Bool) : Fin 3 → JVert
  | ⟨0, _⟩ => JVert.baseX s
  | ⟨1, _⟩ => JVert.baseY
  | ⟨2, _⟩ => JVert.baseZ

/-- Embedding of copy `s` of `S_2` into `J`. -/
def embS2InJ (s : Bool) : SubdivVert 2 → JVert
  | Sum.inl b => JVert.base s b
  | Sum.inr (Sum.inl c) => JVert.centre s c
  | Sum.inr (Sum.inr (b, c)) => JVert.sub s b c

/-- The 21-vertex graph `J`. -/
def graphJ : SimpleGraph JVert where
  Adj u v :=
    (u = JVert.joinV ∧ (v = JVert.baseX false ∨ v = JVert.baseX true)) ∨
    (v = JVert.joinV ∧ (u = JVert.baseX false ∨ u = JVert.baseX true)) ∨
    ∃ (s : Bool) (x y : SubdivVert 2),
      (oneSubdivK3 2).Adj x y ∧ embS2InJ s x = u ∧ embS2InJ s y = v
  symm := ⟨by
    rintro u v (h | h | ⟨s, x, y, hadj, rfl, rfl⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨s, y, x, (oneSubdivK3 2).symm.symm _ _ hadj, rfl, rfl⟩)⟩
  loopless := ⟨by
    rintro u (⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨s, x, y, hadj, rfl, hy⟩)
    · cases h
    · cases h
    · cases h
    · cases h
    · rcases x with b | c | ⟨b, c⟩ <;> rcases y with b' | c' | ⟨b', c'⟩ <;>
        simp only [oneSubdivK3, embS2InJ] at hadj hy
      · fin_cases b <;> simp [JVert.base] at hy
      · cases hy
      · fin_cases b' <;> simp [JVert.base] at hy
      · cases hy⟩

/-- Vertex type of `K` (28 vertices): two copies of `S_3` glued along one
    centre–subdivision edge with reversed roles. -/
inductive KVert where
  | seam (which : Bool)
  | base (side : Bool) (b : Fin 3)
  | centre (side : Bool) (c : Fin 2)
  | sub (side : Bool) (p : { p : Fin 3 × Fin 3 // p ≠ (0, 0) })
  deriving DecidableEq

/-- Embedding of copy `s` of `S_3` into `K`: `centre 0` maps to `seam s` and
    `sub (0, 0)` maps to `seam (!s)`, reversing roles across the shared edge. -/
def embS3InK (s : Bool) : SubdivVert 3 → KVert
  | Sum.inl b => KVert.base s b
  | Sum.inr (Sum.inl c) =>
      match c with
      | ⟨0, _⟩ => KVert.seam s
      | ⟨k + 1, hk⟩ => KVert.centre s ⟨k, by omega⟩
  | Sum.inr (Sum.inr p) =>
      if hp : p = (0, 0) then KVert.seam (!s) else KVert.sub s ⟨p, hp⟩

/-- The 28-vertex graph `K`. -/
def graphK : SimpleGraph KVert where
  Adj u v :=
    ∃ (s : Bool) (x y : SubdivVert 3),
      (oneSubdivK3 3).Adj x y ∧ embS3InK s x = u ∧ embS3InK s y = v
  symm := ⟨by
    rintro u v ⟨s, x, y, hadj, rfl, rfl⟩
    exact ⟨s, y, x, (oneSubdivK3 3).symm.symm _ _ hadj, rfl, rfl⟩⟩
  loopless := ⟨by
    rintro u ⟨s, x, y, hadj, rfl, hy⟩
    rcases x with b | c | ⟨b, c⟩ <;> rcases y with b' | c' | ⟨b', c'⟩ <;>
      simp only [oneSubdivK3, embS3InK] at hadj hy
    · split_ifs at hy
    · rcases c with ⟨_ | k, hk⟩ <;> dsimp only at hy <;> split_ifs at hy
      cases s <;> cases hy
    · split_ifs at hy
    · rcases c' with ⟨_ | k, hk⟩ <;> dsimp only at hy <;> split_ifs at hy
      cases s <;> cases hy⟩

/-- Vertex type of `H_m` (`6 + 5m` vertices): the 5-edge core plus `m` 7-edge petals. -/
inductive HVert (m : ℕ) where
  | coreU
  | coreY
  | coreZ
  | coreLam
  | coreMidY
  | coreMidZ
  | petalV (i : Fin m)
  | petalMidY (i : Fin m)
  | petalMidZ (i : Fin m)
  | petalC (i : Fin m)
  | petalX (i : Fin m)
  deriving DecidableEq

/-- Directed adjacency generator for `H_m`. -/
def hDir {m : ℕ} : HVert m → HVert m → Prop
  | .coreU, .coreMidY => True
  | .coreMidY, .coreY => True
  | .coreU, .coreMidZ => True
  | .coreMidZ, .coreZ => True
  | .coreU, .coreLam => True
  | .petalV i, .petalMidY j => i = j
  | .petalMidY _, .coreY => True
  | .petalV i, .petalMidZ j => i = j
  | .petalMidZ _, .coreZ => True
  | .petalV i, .petalC j => i = j
  | .petalC i, .petalX j => i = j
  | .petalX _, .coreLam => True
  | _, _ => False

/-- The graph `H_m` (`m ≥ 2`). -/
def graphH (m : ℕ) : SimpleGraph (HVert m) where
  Adj u v := hDir u v ∨ hDir v u
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by intro u h; rcases h with h | h <;> cases u <;> cases h⟩

/-- The threshold `m_0 = 7540^7 + 25` from Theorem 2. -/
def m0Threshold : ℕ := 7540 ^ 7 + 25

instance instFintypeJVert : Fintype JVert :=
  Fintype.ofEquiv
    (Bool ⊕ Unit ⊕ Unit ⊕ Unit ⊕ (Bool × Fin 2) ⊕ (Bool × Fin 3 × Fin 2))
    { toFun
        | .inl s => .baseX s
        | .inr (.inl ()) => .baseY
        | .inr (.inr (.inl ())) => .baseZ
        | .inr (.inr (.inr (.inl ()))) => .joinV
        | .inr (.inr (.inr (.inr (.inl (s, c))))) => .centre s c
        | .inr (.inr (.inr (.inr (.inr (s, b, c))))) => .sub s b c
      invFun
        | .baseX s => .inl s
        | .baseY => .inr (.inl ())
        | .baseZ => .inr (.inr (.inl ()))
        | .joinV => .inr (.inr (.inr (.inl ())))
        | .centre s c => .inr (.inr (.inr (.inr (.inl (s, c)))))
        | .sub s b c => .inr (.inr (.inr (.inr (.inr (s, b, c)))))
      left_inv := by
        rintro (_ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> rfl
      right_inv := by
        rintro (_ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> rfl }

instance instFintypeKVert : Fintype KVert :=
  Fintype.ofEquiv
    (Bool ⊕ (Bool × Fin 3) ⊕ (Bool × Fin 2) ⊕
      (Bool × { p : Fin 3 × Fin 3 // p ≠ (0, 0) }))
    { toFun
        | .inl w => .seam w
        | .inr (.inl (s, b)) => .base s b
        | .inr (.inr (.inl (s, c))) => .centre s c
        | .inr (.inr (.inr (s, p))) => .sub s p
      invFun
        | .seam w => .inl w
        | .base s b => .inr (.inl (s, b))
        | .centre s c => .inr (.inr (.inl (s, c)))
        | .sub s p => .inr (.inr (.inr (s, p)))
      left_inv := by
        rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl
      right_inv := by
        rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl }

instance instFintypeHVert (m : ℕ) : Fintype (HVert m) :=
  Fintype.ofEquiv (Fin 6 ⊕ (Fin 5 × Fin m))
    { toFun
        | .inl ⟨0, _⟩ => .coreU
        | .inl ⟨1, _⟩ => .coreY
        | .inl ⟨2, _⟩ => .coreZ
        | .inl ⟨3, _⟩ => .coreLam
        | .inl ⟨4, _⟩ => .coreMidY
        | .inl ⟨5, _⟩ => .coreMidZ
        | .inr (⟨0, _⟩, i) => .petalV i
        | .inr (⟨1, _⟩, i) => .petalMidY i
        | .inr (⟨2, _⟩, i) => .petalMidZ i
        | .inr (⟨3, _⟩, i) => .petalC i
        | .inr (⟨4, _⟩, i) => .petalX i
      invFun
        | .coreU => .inl ⟨0, by omega⟩
        | .coreY => .inl ⟨1, by omega⟩
        | .coreZ => .inl ⟨2, by omega⟩
        | .coreLam => .inl ⟨3, by omega⟩
        | .coreMidY => .inl ⟨4, by omega⟩
        | .coreMidZ => .inl ⟨5, by omega⟩
        | .petalV i => .inr (⟨0, by omega⟩, i)
        | .petalMidY i => .inr (⟨1, by omega⟩, i)
        | .petalMidZ i => .inr (⟨2, by omega⟩, i)
        | .petalC i => .inr (⟨3, by omega⟩, i)
        | .petalX i => .inr (⟨4, by omega⟩, i)
      left_inv := by
        rintro (i | ⟨i, j⟩)
        · fin_cases i <;> rfl
        · fin_cases i <;> rfl
      right_inv := by
        rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl }

end Compactness
