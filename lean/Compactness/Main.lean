import Compactness.Defs
import Compactness.Graphs
import Compactness.PairUpper
import Compactness.Geom
import Compactness.Poly
import Compactness.Thinning

/-!
# Top-level theorems for `Compactness`

Combines the modular proofs into the exact statements of Theorem 1 (`theorem_pair`)
and Theorem 2 (`theorem_triple`) from `compactness.tex`. Lemmas 3 and 4 are exported
directly from `Compactness.Poly` as `lemma_interpolation` and `lemma_nonsingular`.
-/

namespace Compactness

/-- Theorem 1 (`\label{pair}`): the graphs `J` and `K` satisfy
    `ex(n, J) = Θ(n^{4/3})`, `ex(n, K) = Θ(n^{4/3})`, `ex(n, {J, K}) = O(n^{94/71})`,
    and both are bipartite, 2-connected, of girth 8 and maximum degree 4, with
    21 and 28 vertices (and 26 and 35 edges) respectively. -/
theorem theorem_pair :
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
  ⟨ex_J_lower, ex_J_upper, ex_K_lower, ex_K_upper, ex_pair_JK_upper, graphJ_props, graphK_props⟩

/-- Theorem 2 (`\label{triple}`): with `m_0 = 7540^7 + 25`, for every fixed `m ≥ m_0`,
    `ex(n, {C_6, K, H_m}) = Θ_m(n^{9/7})` and
    `min(ex(n, C_6), ex(n, K), ex(n, H_m)) = Θ(n^{4/3})`; moreover the upper bound
    `ex(n, {C_6, K, H_m}) = O_m(n^{9/7})` holds for every fixed `m ≥ 2`. -/
theorem theorem_triple :
    (∀ m : ℕ, 2 ≤ m →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (extremalTriple n cycle6 graphK (graphH m) : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 7)) ∧
    (∀ m : ℕ, m0Threshold ≤ m →
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) ^ ((9 : ℝ) / 7) ≤ (extremalTriple n cycle6 graphK (graphH m) : ℝ)) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
          (min (extremalNumber n cycle6)
            (min (extremalNumber n graphK) (extremalNumber n (graphH m))) : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (min (extremalNumber n cycle6)
          (min (extremalNumber n graphK) (extremalNumber n (graphH m))) : ℝ) ≤
            C * (n : ℝ) ^ ((4 : ℝ) / 3))) := by
  refine ⟨ex_triple_upper, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (by decide : 2 ≤ m0Threshold) hm
  refine ⟨ex_triple_lower m hm, ?_, ?_⟩
  · obtain ⟨c₁, hc₁, N₁, hN₁⟩ := ex_C6_lower
    obtain ⟨c₂, hc₂, N₂, hN₂⟩ := ex_K_lower
    obtain ⟨c₃, hc₃, N₃, hN₃⟩ := ex_Hm_lower m hm2
    refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃),
      max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hpow : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by positivity
    refine le_min ?_ (le_min ?_ ?_)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow).trans (hN₁ n hn1)
    · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hpow).trans
        (hN₂ n hn2)
    · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hpow).trans
        (hN₃ n hn3)
  · obtain ⟨C, hC, hN⟩ := ex_C6_upper
    refine ⟨C, hC, fun n => ?_⟩
    exact (min_le_left _ _).trans (hN n)

end Compactness
