import Compactness.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural graph properties, girth-8 extraction, and Turán upper bounds

Self-contained formalization of:
1. Elementary structural properties of `J`, `K`, and `H_m` (`m ≥ 2`):
   `graphJ_props`, `graphK_props`, `graphH_props`.
2. Girth-8 extraction for finite `C_6`-free graphs (`girth8_of_C6_free`) and the
   bound `ex(n, C_6) = O(n^{4/3})` (`ex_C6_upper`).
3. Section 6 triple upper bound `ex(n, {C_6, K, H_m}) = O_m(n^{9/7})` (`ex_triple_upper`),
   combining girth-8 extraction, the `K`-free orientation reduction, minimum-degree
   pruning, and petal counting from a fixed centre.
-/

namespace Compactness

/-! ## Section 1: General walk, cycle, copy, and counting helpers -/

private def copy_of_le {V W : Type*} {F : SimpleGraph W} {G H : SimpleGraph V}
    (hGH : G ≤ H) (f : F.Copy G) : F.Copy H :=
  ⟨⟨f, fun hab => hGH (f.toHom.map_rel' hab)⟩, f.injective⟩

private lemma isHFree_mono {V W : Type*} {F : SimpleGraph W} {G H : SimpleGraph V}
    (hGH : G ≤ H) (hH : IsHFree F H) : IsHFree F G :=
  ⟨fun f => hH.false (copy_of_le hGH f)⟩

private lemma girthAtLeast_mono {V : Type*} {G H : SimpleGraph V} {g : ℕ}
    (hGH : G ≤ H) (hH : GirthAtLeast H g) : GirthAtLeast G g := by
  intro v p hp
  have hp' : (p.map (SimpleGraph.Hom.ofLE hGH)).IsCycle :=
    hp.map (f := SimpleGraph.Hom.ofLE hGH) Function.injective_id
  simpa using hH (p.map (SimpleGraph.Hom.ofLE hGH)) hp'

private lemma isCycle_of_tail_nodup {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hlen : 3 ≤ p.length) (hnd : p.support.tail.Nodup) :
    p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | cons ha q =>
    rename_i w
    have hqnd : q.support.Nodup := by simpa using hnd
    have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' hqnd
    have hqlen : 2 ≤ q.length := by simp at hlen; omega
    have hnot : s(v, w) ∉ q.edges := by
      cases q with
      | nil => simp at hqlen
      | cons hb r =>
        rename_i x
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        have hrlen : 1 ≤ r.length := by simp at hqlen; omega
        have hqnd' := (List.nodup_cons.mp hqnd)
        have hwnotr : w ∉ r.support := hqnd'.1
        have hrv : v ≠ x := by
          cases r with
          | nil => simp at hrlen
          | cons hc s =>
            rename_i y
            have hxnot : x ∉ s.support := (List.nodup_cons.mp hqnd'.2).1
            intro hvx
            subst hvx
            exact hxnot (SimpleGraph.Walk.end_mem_support s)
        refine ⟨?_, fun hmem => hwnotr (SimpleGraph.Walk.snd_mem_support_of_mem_edges r hmem)⟩
        rw [Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact ha.ne h1
        · exact hrv h1
    exact (SimpleGraph.Walk.cons_isCycle_iff q ha).mpr ⟨hqpath, hnot⟩

private lemma walk_color_even {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {u v : V} (p : G.Walk u v) :
    c u = c v ↔ Even p.length := by
  induction p with
  | nil => simp
  | cons ha q ih =>
    rename_i a b d
    have hab : c a ≠ c b := hc a b ha
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    cases hca : c a <;> cases hcb : c b <;> cases hcd : c d <;> simp_all

private def copy_cycle6_of_six {V : Type*} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 : V)
    (hnd : [v0, v1, v2, v3, v4, v5].Nodup)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0) :
    cycle6.Copy G := by
  let f : Fin 6 → V
    | ⟨0, _⟩ => v0
    | ⟨1, _⟩ => v1
    | ⟨2, _⟩ => v2
    | ⟨3, _⟩ => v3
    | ⟨4, _⟩ => v4
    | ⟨5, _⟩ => v5
  have hget : ∀ i : Fin 6, f i = [v0, v1, v2, v3, v4, v5][i.val]'(by simp [i.isLt]) := by
    intro i; fin_cases i <;> rfl
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [cycle6] at hij
    all_goals first
      | exact h01 | exact h12 | exact h23 | exact h34 | exact h45 | exact h50
      | exact h01.symm | exact h12.symm | exact h23.symm
      | exact h34.symm | exact h45.symm | exact h50.symm
      | (exfalso; omega)
  · intro i j hij
    change f i = f j at hij
    rw [hget i, hget j] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

private lemma not_six_of_isHFree {V : Type*} {G : SimpleGraph V} (hfree : IsHFree cycle6 G)
    (v0 v1 v2 v3 v4 v5 : V)
    (hnd : [v0, v1, v2, v3, v4, v5].Nodup)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0) :
    False :=
  hfree.false (copy_cycle6_of_six v0 v1 v2 v3 v4 v5 hnd h01 h12 h23 h34 h45 h50)

private lemma nodup_six_of_bipartite {V : Type*} (col : V → Bool) {ca cb : Bool} (hcab : ca ≠ cb)
    {a0 a1 a2 b0 b1 b2 : V}
    (ha0 : col a0 = ca) (ha1 : col a1 = ca) (ha2 : col a2 = ca)
    (hb0 : col b0 = cb) (hb1 : col b1 = cb) (hb2 : col b2 = cb)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2) :
    [a0, b0, a1, b1, a2, b2].Nodup := by
  have hne : ∀ {x y : V}, col x = ca → col y = cb → x ≠ y := fun hx hy h => by
    subst h; exact hcab (hx.symm.trans hy)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  exact ⟨⟨hne ha0 hb0, ha01, hne ha0 hb1, ha02, hne ha0 hb2⟩,
    ⟨(hne ha1 hb0).symm, hb01, (hne ha2 hb0).symm, hb02⟩,
    ⟨hne ha1 hb1, ha12, hne ha1 hb2⟩,
    ⟨(hne ha2 hb1).symm, hb12⟩,
    hne ha2 hb2⟩

private lemma six_cycle_of_copy {V : Type*} {G : SimpleGraph V} (f : cycle6.Copy G) :
    ∃ v0 v1 v2 v3 v4 v5 : V, [v0, v1, v2, v3, v4, v5].Nodup ∧
      G.Adj v0 v1 ∧ G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧ G.Adj v4 v5 ∧ G.Adj v5 v0 := by
  refine ⟨f 0, f 1, f 2, f 3, f 4, f 5, ?_,
    f.toHom.map_rel' (show cycle6.Adj 0 1 from Or.inl rfl),
    f.toHom.map_rel' (show cycle6.Adj 1 2 from Or.inl rfl),
    f.toHom.map_rel' (show cycle6.Adj 2 3 from Or.inl rfl),
    f.toHom.map_rel' (show cycle6.Adj 3 4 from Or.inl rfl),
    f.toHom.map_rel' (show cycle6.Adj 4 5 from Or.inl rfl),
    f.toHom.map_rel' (show cycle6.Adj 5 0 from Or.inl rfl)⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    intro h <;> exact absurd (f.injective h) (by decide)

private lemma nodup_rot1 {α : Type*} {a b c d e f : α}
    (h : [a, b, c, d, e, f].Nodup) : [b, c, d, e, f, a].Nodup := by
  have hp := (List.rotate_perm [a, b, c, d, e, f] 1).nodup_iff.mpr h
  simpa [List.rotate] using hp

private lemma girthAtLeast_eight_of_bipartite {V : Type*} {G : SimpleGraph V}
    (hbip : IsBipartite G)
    (hno4 : ∀ a b c d : V, a ≠ c → b ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False)
    (hno6 : IsHFree cycle6 G) :
    GirthAtLeast G 8 := by
  rcases hbip with ⟨col, hcol⟩
  intro v p hp
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hev : Even p.length := (walk_color_even col hcol p).mp rfl
  by_contra hlt
  have hcases : p.length = 4 ∨ p.length = 6 := by
    rcases hev with ⟨k, hk⟩
    omega
  have hnd := hp.support_nodup
  rcases hcases with h4 | h6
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
                not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
              exact hno4 v _ _ _ (Ne.symm hnd.2.1.2) hnd.1.2.1 h01 h12 h23 h30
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
                    List.tail_cons] at hnd
                  exact not_six_of_isHFree hno6 _ _ _ _ _ v hnd h12 h23 h34 h45 h50 h01

private lemma not_four_of_girth8 {V : Type*} {G : SimpleGraph V} (hg : GirthAtLeast G 8)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hp : p.IsCycle := by
    refine isCycle_of_tail_nodup p (by simp [p]) ?_
    simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨hbc.ne, hbd, hab.ne.symm⟩, ⟨hcd.ne, hac.symm⟩, hda.ne⟩
  have h8 := hg p hp
  simp [p] at h8

private lemma not_six_of_girth8 {V : Type*} {G : SimpleGraph V} (hg : GirthAtLeast G 8)
    (v0 v1 v2 v3 v4 v5 : V) (hnd : [v0, v1, v2, v3, v4, v5].Nodup)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0) : False := by
  let p : G.Walk v5 v5 :=
    .cons h50 (.cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 .nil)))))
  have hp : p.IsCycle := by
    refine isCycle_of_tail_nodup p (by simp [p]) ?_
    simpa [p] using hnd
  have h8 := hg p hp
  simp [p] at h8

private lemma exists_cycle8_of_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Copy H) (h : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 8) :
    ∃ (w : W) (q : H.Walk w w), q.IsCycle ∧ q.length = 8 := by
  rcases h with ⟨v, p, hp, hlen⟩
  exact ⟨f v, p.map f.toHom, hp.map (f := f.toHom) f.injective, by simpa using hlen⟩

private lemma isTwoConnected_of_anchor {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V)
    (h : ∀ v : V, ∃ r : V, ∃ hr : r ≠ v, ∀ (u : V) (hu : u ≠ v),
      (G.induce { x : V | x ≠ v }).Reachable ⟨u, hu⟩ ⟨r, hr⟩) :
    IsTwoConnected G := by
  refine ⟨hcard, fun v => ?_⟩
  rcases h v with ⟨r, hr, hreach⟩
  exact {
    preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => (hreach a ha).trans (hreach b hb).symm
    nonempty := ⟨⟨r, hr⟩⟩
  }

private lemma reach_induce_adj {V : Type*} {G : SimpleGraph V} {v a b : V}
    (ha : a ≠ v) (hb : b ≠ v) (hab : G.Adj a b) :
    (G.induce { x : V | x ≠ v }).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  SimpleGraph.Adj.reachable hab

private lemma twoConnected_copy_reach {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Copy H) (hconn : ∀ w : V, (G.induce { x : V | x ≠ w }).Connected)
    (hcc : G.Connected) {v : W} {a b : V} (ha : f a ≠ v) (hb : f b ≠ v) :
    (H.induce { y : W | y ≠ v }).Reachable ⟨f a, ha⟩ ⟨f b, hb⟩ := by
  by_cases hex : ∃ w : V, f w = v
  · rcases hex with ⟨w, rfl⟩
    let g : (G.induce { x : V | x ≠ w }) →g (H.induce { y : W | y ≠ f w }) :=
      ⟨fun x => ⟨f x.1, fun h => x.2 (f.injective h)⟩, fun hadj => f.toHom.map_rel' hadj⟩
    rcases (hconn w).preconnected ⟨a, fun h => ha (congrArg f h)⟩
      ⟨b, fun h => hb (congrArg f h)⟩ with ⟨p⟩
    exact ⟨p.map g⟩
  · push Not at hex
    let g : G →g (H.induce { y : W | y ≠ v }) :=
      ⟨fun x => ⟨f x, hex x⟩, fun hadj => f.toHom.map_rel' hadj⟩
    rcases hcc.preconnected a b with ⟨p⟩
    exact ⟨p.map g⟩

private lemma edgeSet_ncard_eq_half_sum_deg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : V, G.degree v := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact G.sum_degrees_eq_twice_card_edges.symm

private lemma bool_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_flip_f {a b : Bool} (h : a ≠ b) (ha : a = false) : b = true := by
  cases b <;> simp_all

private lemma bool_flip_t {a b : Bool} (h : a ≠ b) (ha : a = true) : b = false := by
  cases b <;> simp_all

private lemma ord_card_eq_twice_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = 2 * G.edgeSet.ncard := by
  classical
  rw [edgeSet_ncard_eq_half_sum_deg]
  have h1 : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card =
      ∑ u : V, (Finset.univ.filter (fun v : V => G.Adj u v)).card := by
    simp_rw [Finset.card_filter]
    exact Fintype.sum_prod_type _
  rw [h1]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private lemma neighborSet_ncard_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (s : Finset V) (hs : ∀ u, G.Adj v u ↔ u ∈ s) :
    (G.neighborSet v).ncard = s.card := by
  have heq : G.neighborSet v = (s : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet, hs]
  rw [heq, Set.ncard_coe_finset]

private lemma degree_eq_card_nbrs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (s : Finset V) (hs : ∀ u, G.Adj v u ↔ u ∈ s) :
    G.degree v = s.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  rw [SimpleGraph.mem_neighborFinset, hs]

private lemma card_agree_on {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V)
    (tgt : V → Bool) :
    2 ^ U.card * (Finset.univ.filter (fun m : V → Bool => ∀ v ∈ U, m v = tgt v)).card =
      Fintype.card (V → Bool) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    have hsplit :
        2 * (Finset.univ.filter (fun m : V → Bool => ∀ v ∈ insert a s, m v = tgt v)).card =
          (Finset.univ.filter (fun m : V → Bool => ∀ v ∈ s, m v = tgt v)).card := by
      let A := Finset.univ.filter (fun m : V → Bool => m a = tgt a ∧ ∀ v ∈ s, m v = tgt v)
      let B := Finset.univ.filter (fun m : V → Bool => m a = !tgt a ∧ ∀ v ∈ s, m v = tgt v)
      have hAe : A = Finset.univ.filter (fun m : V → Bool => ∀ v ∈ insert a s, m v = tgt v) := by
        ext m; simp [A]
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        cases hta : tgt a <;> simp_all
      have hunion : A ∪ B = Finset.univ.filter (fun m : V → Bool => ∀ v ∈ s, m v = tgt v) := by
        ext m
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hma : m a <;> cases hta : tgt a <;> simp
      have hcard : A.card = B.card := by
        refine Finset.card_bij (fun m _ => Function.update m a (!m a)) ?_ ?_ ?_
        · intro m hm
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          refine ⟨by simp [hm.1], fun v hv => ?_⟩
          have hva : v ≠ a := fun h => ha (h ▸ hv)
          simp [Function.update_of_ne hva, hm.2 v hv]
        · intro m1 _ m2 _ heq
          funext v
          by_cases hva : v = a
          · subst hva
            have h1 := congrFun heq v
            simp only [Function.update_self] at h1
            cases hm1 : m1 v <;> cases hm2 : m2 v <;> simp_all
          · have h1 := congrFun heq v
            simpa [Function.update_of_ne hva] using h1
        · intro m hm
          refine ⟨Function.update m a (!m a), ?_, ?_⟩
          · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            refine ⟨by simp [hm.1], fun v hv => ?_⟩
            have hva : v ≠ a := fun h => ha (h ▸ hv)
            simp [Function.update_of_ne hva, hm.2 v hv]
          · funext v
            by_cases hva : v = a
            · subst hva; simp
            · simp [Function.update_of_ne hva]
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard, hAe, two_mul]
    rw [hsplit, ih]

private lemma card_ne_bool {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun m : V → Bool => m u ≠ m v)).card = Fintype.card (V → Bool) := by
  classical
  let A := Finset.univ.filter (fun m : V → Bool => ∀ x ∈ ({u, v} : Finset V),
    m x = (if x = u then false else true))
  let B := Finset.univ.filter (fun m : V → Bool => ∀ x ∈ ({u, v} : Finset V),
    m x = (if x = u then true else false))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    have hu1 := h1 u (Or.inl rfl)
    have hu2 := h2 u (Or.inl rfl)
    simp_all
  have hunion : A ∪ B = Finset.univ.filter (fun m : V → Bool => m u ≠ m v) := by
    ext m
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, ↓reduceIte,
      huv.symm]
    cases hmu : m u <;> cases hmv : m v <;> simp
  have hA := card_agree_on ({u, v} : Finset V) (fun x => if x = u then false else true)
  have hB := card_agree_on ({u, v} : Finset V) (fun x => if x = u then true else false)
  rw [Finset.card_pair huv] at hA hB
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change 2 * (A.card + B.card) = Fintype.card (V → Bool)
  change 2 ^ 2 * A.card = Fintype.card (V → Bool) at hA
  change 2 ^ 2 * B.card = Fintype.card (V → Bool) at hB
  omega

private lemma rpow_bound_of_pow_le {a b : ℝ} {k r : ℕ} (hb : 0 ≤ b) (hk : 0 < k)
    (h : a ^ k ≤ b ^ r) : a ≤ b ^ ((r : ℝ) / (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine le_of_pow_le_pow_left₀ hk.ne' (Real.rpow_nonneg hb _) ?_
  rw [← Real.rpow_natCast (b ^ ((r : ℝ) / (k : ℝ))), ← Real.rpow_mul hb,
    div_mul_cancel₀ _ hk0, Real.rpow_natCast]
  exact h

private lemma sum_cube_le_sq_mul_sum_cube {α : Type*} (I : Finset α) (f : α → ℕ) :
    (∑ i ∈ I, f i) ^ 3 ≤ I.card ^ 2 * ∑ i ∈ I, f i ^ 3 := by
  have ham : ∀ a b c : ℕ, 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    intro a b c
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]
  have h1 : 3 * (∑ i ∈ I, f i) ^ 3 =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, 3 * (f i * f j * f k) := by
    rw [pow_three]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, 3 * (f i * f j * f k) ≤
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (f i ^ 3 + f j ^ 3 + f k ^ 3) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => ham _ _ _
  have h3 : ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (f i ^ 3 + f j ^ 3 + f k ^ 3) =
      3 * (I.card ^ 2 * ∑ i ∈ I, f i ^ 3) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    ring
  omega

private lemma card_offTriple {α : Type*} [DecidableEq α] (A : Finset α) :
    ((A ×ˢ A ×ˢ A).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card =
      A.card * (A.card - 1) * (A.card - 2) := by
  let S := A.sigma fun y => (A.erase y).sigma fun z => (A.erase y).erase z
  have hcardS : S.card = A.card * (A.card - 1) * (A.card - 2) := by
    simp only [S, Finset.card_sigma]
    calc
      ∑ y ∈ A, ∑ z ∈ A.erase y, ((A.erase y).erase z).card
          = ∑ y ∈ A, ∑ _z ∈ A.erase y, (A.card - 2) := by
            refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => ?_
            rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy]
            omega
      _ = ∑ y ∈ A, (A.card - 1) * (A.card - 2) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy]
      _ = A.card * (A.card - 1) * (A.card - 2) := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  rw [← hcardS]
  refine Finset.card_bij (fun t _ => ⟨t.1, ⟨t.2.1, t.2.2⟩⟩) ?_ ?_ ?_
  · rintro ⟨y, z, x⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht
    simp only [S, Finset.mem_sigma, Finset.mem_erase]
    exact ⟨ht.1.1, ⟨ht.2.1.symm, ht.1.2.1⟩, ht.2.2.2.symm, ht.2.2.1.symm, ht.1.2.2⟩
  · rintro ⟨y1, z1, x1⟩ _ ⟨y2, z2, x2⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  · rintro ⟨y, ⟨z, x⟩⟩ hs
    simp only [S, Finset.mem_sigma, Finset.mem_erase] at hs
    exact ⟨(y, z, x), by
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.1, hs.2.1.2, hs.2.2.2.2⟩, hs.2.1.1.symm, hs.2.2.2.1.symm, hs.2.2.1.symm⟩, rfl⟩

/-! ## Section 2: Elementary properties of `S_j`, `J`, `K`, and `H_m` -/

private lemma s_connected {j : ℕ} (hj : 1 ≤ j) : (oneSubdivK3 j).Connected := by
  let c0 : Fin j := ⟨0, by omega⟩
  have hbase : ∀ b : Fin 3, (oneSubdivK3 j).Reachable (Sum.inl b) (Sum.inr (Sum.inl c0)) :=
    fun b => (SimpleGraph.Adj.reachable (show (oneSubdivK3 j).Adj (Sum.inl b)
      (Sum.inr (Sum.inr (b, c0))) from rfl)).trans (SimpleGraph.Adj.reachable rfl)
  refine {
    preconnected := fun u v => by
      have hr : ∀ x : SubdivVert j, (oneSubdivK3 j).Reachable x (Sum.inl 0) := by
        rintro (b | c | ⟨b, c⟩)
        · exact (hbase b).trans (hbase 0).symm
        · exact (SimpleGraph.Adj.reachable (show (oneSubdivK3 j).Adj (Sum.inr (Sum.inl c))
            (Sum.inr (Sum.inr (0, c))) from rfl)).trans (SimpleGraph.Adj.reachable rfl)
        · exact (SimpleGraph.Adj.reachable (show (oneSubdivK3 j).Adj (Sum.inr (Sum.inr (b, c)))
            (Sum.inl b) from rfl)).trans ((hbase b).trans (hbase 0).symm)
      exact (hr u).trans (hr v).symm
    nonempty := ⟨Sum.inl 0⟩
  }

private lemma s_del_connected {j : ℕ} (hj : 2 ≤ j) (v : SubdivVert j) :
    ((oneSubdivK3 j).induce { x | x ≠ v }).Connected := by
  let b0 : Fin 3 := if v = Sum.inl 0 then 1 else 0
  have hb0 : Sum.inl b0 ≠ v := by
    dsimp [b0]; split_ifs with h
    · simp [h]
    · exact Ne.symm h
  have hpickC : ∀ b1 b2 : Fin 3, ∃ c : Fin j,
      Sum.inr (Sum.inl c) ≠ v ∧ Sum.inr (Sum.inr (b1, c)) ≠ v ∧
        Sum.inr (Sum.inr (b2, c)) ≠ v := by
    intro b1 b2
    let c0 : Fin j := ⟨0, by omega⟩
    let c1 : Fin j := ⟨1, by omega⟩
    have hc01 : c1 ≠ c0 := by simp [c0, c1, Fin.ext_iff]
    rcases v with _ | c | ⟨_, c⟩
    · exact ⟨c0, by simp, by simp, by simp⟩
    · by_cases hc : c = c0
      · exact ⟨c1, by simp [hc, hc01], by simp, by simp⟩
      · exact ⟨c0, by simp [Ne.symm hc], by simp, by simp⟩
    · by_cases hc : c = c0
      · exact ⟨c1, by simp, by simp [hc, hc01], by simp [hc, hc01]⟩
      · exact ⟨c0, by simp, by simp [Ne.symm hc], by simp [Ne.symm hc]⟩
  have hpickB : ∀ c : Fin j, ∃ b : Fin 3, Sum.inl b ≠ v ∧ Sum.inr (Sum.inr (b, c)) ≠ v := by
    intro c
    rcases v with b | _ | ⟨b, _⟩
    · by_cases hb : b = 0
      · exact ⟨1, by simp [hb], by simp⟩
      · exact ⟨0, by simp [Ne.symm hb], by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · by_cases hb : b = 0
      · exact ⟨1, by simp, by simp [hb]⟩
      · exact ⟨0, by simp, by simp [Ne.symm hb]⟩
  have hbase : ∀ (b : Fin 3) (hb : Sum.inl b ≠ v),
      ((oneSubdivK3 j).induce { x | x ≠ v }).Reachable ⟨Sum.inl b, hb⟩ ⟨Sum.inl b0, hb0⟩ := by
    intro b hb
    rcases hpickC b b0 with ⟨c, hc, hbc, hb0c⟩
    exact (reach_induce_adj hb hbc rfl).trans
      ((reach_induce_adj hbc hc rfl).trans
        ((reach_induce_adj hc hb0c rfl).trans (reach_induce_adj hb0c hb0 rfl)))
  have hcentre : ∀ (c : Fin j) (hc : Sum.inr (Sum.inl c) ≠ v),
      ((oneSubdivK3 j).induce { x | x ≠ v }).Reachable
        ⟨Sum.inr (Sum.inl c), hc⟩ ⟨Sum.inl b0, hb0⟩ := by
    intro c hc
    rcases hpickB c with ⟨b, hb, hbc⟩
    exact (reach_induce_adj hc hbc rfl).trans
      ((reach_induce_adj hbc hb rfl).trans (hbase b hb))
  have hall : ∀ (u : SubdivVert j) (hu : u ≠ v),
      ((oneSubdivK3 j).induce { x | x ≠ v }).Reachable ⟨u, hu⟩ ⟨Sum.inl b0, hb0⟩ := by
    rintro (b | c | ⟨b, c⟩) hu
    · exact hbase b hu
    · exact hcentre c hu
    · by_cases hb : Sum.inl b = v
      · have hc : Sum.inr (Sum.inl c) ≠ v := by simp [← hb]
        exact (reach_induce_adj hu hc rfl).trans (hcentre c hc)
      · exact (reach_induce_adj hu hb rfl).trans (hbase b hb)
  exact {
    preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => (hall x hx).trans (hall y hy).symm
    nonempty := ⟨⟨Sum.inl b0, hb0⟩⟩
  }

private lemma s_exists_cycle8 {j : ℕ} (hj : 2 ≤ j) :
    ∃ (v : SubdivVert j) (p : (oneSubdivK3 j).Walk v v), p.IsCycle ∧ p.length = 8 := by
  let c0 : Fin j := ⟨0, by omega⟩
  let c1 : Fin j := ⟨1, by omega⟩
  let b0 : Fin 3 := 0
  let b1 : Fin 3 := 1
  let v0 : SubdivVert j := Sum.inl b0
  let v1 : SubdivVert j := Sum.inr (Sum.inr (b0, c0))
  let v2 : SubdivVert j := Sum.inr (Sum.inl c0)
  let v3 : SubdivVert j := Sum.inr (Sum.inr (b1, c0))
  let v4 : SubdivVert j := Sum.inl b1
  let v5 : SubdivVert j := Sum.inr (Sum.inr (b1, c1))
  let v6 : SubdivVert j := Sum.inr (Sum.inl c1)
  let v7 : SubdivVert j := Sum.inr (Sum.inr (b0, c1))
  have e0 : (oneSubdivK3 j).Adj v0 v1 := rfl
  have e1 : (oneSubdivK3 j).Adj v1 v2 := rfl
  have e2 : (oneSubdivK3 j).Adj v2 v3 := rfl
  have e3 : (oneSubdivK3 j).Adj v3 v4 := rfl
  have e4 : (oneSubdivK3 j).Adj v4 v5 := rfl
  have e5 : (oneSubdivK3 j).Adj v5 v6 := rfl
  have e6 : (oneSubdivK3 j).Adj v6 v7 := rfl
  have e7 : (oneSubdivK3 j).Adj v7 v0 := rfl
  let p : (oneSubdivK3 j).Walk v0 v0 :=
    .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil)))))))
  refine ⟨v0, p, isCycle_of_tail_nodup p (by simp [p]) ?_, by simp [p]⟩
  have hbc : b0 ≠ b1 := by decide
  have hcc : c0 ≠ c1 := by simp [c0, c1, Fin.ext_iff]
  simp only [p, v0, v1, v2, v3, v4, v5, v6, v7, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq, not_false_eq_true, true_and, and_self]
  tauto

private def sPart {j : ℕ} : SubdivVert j → Option Bool
  | Sum.inl _ => some false
  | Sum.inr (Sum.inl _) => some true
  | Sum.inr (Sum.inr _) => none

private lemma s_step2 {j : ℕ} {u s w : SubdivVert j} (huw : u ≠ w)
    (h1 : (oneSubdivK3 j).Adj u s) (h2 : (oneSubdivK3 j).Adj s w) {p : Bool}
    (hp : sPart u = some p) : sPart w = some (!p) := by
  rcases u with b | c | ⟨b, c⟩ <;> rcases s with bs | cs | ⟨bs, cs⟩ <;>
    rcases w with bw | cw | ⟨bw, cw⟩ <;> simp [oneSubdivK3, sPart] at h1 h2 hp ⊢
  · subst h1; subst h2; exact (huw rfl).elim
  · cases hp; rfl
  · cases hp; rfl
  · subst h1; subst h2; exact (huw rfl).elim

private lemma s_common_unique {j : ℕ} {u w s1 s2 : SubdivVert j} (huw : u ≠ w)
    (h1 : (oneSubdivK3 j).Adj u s1) (h2 : (oneSubdivK3 j).Adj s1 w)
    (h3 : (oneSubdivK3 j).Adj u s2) (h4 : (oneSubdivK3 j).Adj s2 w) : s1 = s2 := by
  rcases u with b | c | ⟨b, c⟩ <;> rcases w with bw | cw | ⟨bw, cw⟩ <;>
    rcases s1 with x1 | y1 | ⟨x1, y1⟩ <;> rcases s2 with x2 | y2 | ⟨x2, y2⟩ <;>
    simp [oneSubdivK3] at h1 h2 h3 h4 ⊢
  all_goals subst_vars; try exact (huw rfl).elim
  all_goals first | rfl | exact ⟨rfl, rfl⟩

private lemma s_no4 {j : ℕ} (a b c d : SubdivVert j) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : (oneSubdivK3 j).Adj a b) (hbc : (oneSubdivK3 j).Adj b c)
    (hcd : (oneSubdivK3 j).Adj c d) (hda : (oneSubdivK3 j).Adj d a) : False :=
  hbd (s_common_unique hac hab hbc hda.symm hcd.symm)

private lemma s_no6 {j : ℕ} (v0 v1 v2 v3 v4 v5 : SubdivVert j)
    (hnd : [v0, v1, v2, v3, v4, v5].Nodup)
    (h01 : (oneSubdivK3 j).Adj v0 v1) (h12 : (oneSubdivK3 j).Adj v1 v2)
    (h23 : (oneSubdivK3 j).Adj v2 v3) (h34 : (oneSubdivK3 j).Adj v3 v4)
    (h45 : (oneSubdivK3 j).Adj v4 v5) (h50 : (oneSubdivK3 j).Adj v5 v0) : False := by
  have aux : ∀ u0 u1 u2 u3 u4 u5 : SubdivVert j,
      [u0, u1, u2, u3, u4, u5].Nodup →
      (oneSubdivK3 j).Adj u0 u1 → (oneSubdivK3 j).Adj u1 u2 →
      (oneSubdivK3 j).Adj u2 u3 → (oneSubdivK3 j).Adj u3 u4 →
      (oneSubdivK3 j).Adj u4 u5 → (oneSubdivK3 j).Adj u5 u0 →
      (∃ p, sPart u0 = some p) → False := by
    intro u0 u1 u2 u3 u4 u5 hnd' e01 e12 e23 e34 e45 e50 ⟨p, hp⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    have hp2 := s_step2 hnd'.1.2.1 e01 e12 hp
    have hp4 := s_step2 hnd'.2.2.1.2.1 e23 e34 hp2
    have hp0 := s_step2 (Ne.symm hnd'.1.2.2.2.1) e45 e50 hp4
    cases p <;> simp_all
  rcases h0 : sPart v0 with _ | p
  · have h1 : ∃ q, sPart v1 = some q := by
      rcases v0 with b | c | ⟨b, c⟩ <;> rcases v1 with b' | c' | ⟨b', c'⟩ <;>
        simp [oneSubdivK3, sPart] at h0 h01
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    exact aux v1 v2 v3 v4 v5 v0 (nodup_rot1 hnd) h12 h23 h34 h45 h50 h01 h1
  · exact aux v0 v1 v2 v3 v4 v5 hnd h01 h12 h23 h34 h45 h50 ⟨p, h0⟩

/-! ### Graph `J` -/

private lemma embS2InJ_injective (s : Bool) : Function.Injective (embS2InJ s) := by
  rintro (b1 | c1 | ⟨b1, c1⟩) (b2 | c2 | ⟨b2, c2⟩) h <;>
    simp only [embS2InJ] at h
  · fin_cases b1 <;> fin_cases b2 <;> simp [JVert.base] at h ⊢
  · fin_cases b1 <;> cases h
  · fin_cases b1 <;> cases h
  · fin_cases b2 <;> cases h
  · cases h; rfl
  · cases h
  · fin_cases b2 <;> cases h
  · cases h
  · cases h; rfl

private def copyS2InJ (s : Bool) : (oneSubdivK3 2).Copy graphJ :=
  ⟨⟨embS2InJ s, fun h => Or.inr (Or.inr ⟨s, _, _, h, rfl, rfl⟩)⟩, embS2InJ_injective s⟩

private def jNbrs : JVert → Finset JVert
  | .baseX s => {.joinV, .sub s 0 0, .sub s 0 1}
  | .baseY => {.sub false 1 0, .sub false 1 1, .sub true 1 0, .sub true 1 1}
  | .baseZ => {.sub false 2 0, .sub false 2 1, .sub true 2 0, .sub true 2 1}
  | .joinV => {.baseX false, .baseX true}
  | .centre s c => {.sub s 0 c, .sub s 1 c, .sub s 2 c}
  | .sub s b c => {JVert.base s b, .centre s c}

private lemma graphJ_adj_iff (u v : JVert) : graphJ.Adj u v ↔ v ∈ jNbrs u := by
  constructor
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨s, x, y, hadj, rfl, rfl⟩)
    · simp [jNbrs]
    · simp [jNbrs]
    · simp [jNbrs]
    · simp [jNbrs]
    · rcases x with b | c | ⟨b, c⟩ <;> rcases y with b' | c' | ⟨b', c'⟩ <;>
        simp only [oneSubdivK3, embS2InJ] at hadj ⊢
      · subst hadj; fin_cases b <;> fin_cases c' <;> simp [JVert.base, jNbrs]
      · subst hadj; fin_cases b' <;> simp [jNbrs]
      · subst hadj; simp [jNbrs]
      · subst hadj; simp [jNbrs]
  · intro hv
    cases u with
    | baseX s =>
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · cases s <;> exact Or.inr (Or.inl (by simp))
      · exact (copyS2InJ s).toHom.map_rel' (a := Sum.inl 0) (b := Sum.inr (Sum.inr (0, 0))) rfl
      · exact (copyS2InJ s).toHom.map_rel' (a := Sum.inl 0) (b := Sum.inr (Sum.inr (0, 1))) rfl
    | baseY =>
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (copyS2InJ false).toHom.map_rel' (a := Sum.inl 1) (b := Sum.inr (Sum.inr (1, 0))) rfl
      · exact (copyS2InJ false).toHom.map_rel' (a := Sum.inl 1) (b := Sum.inr (Sum.inr (1, 1))) rfl
      · exact (copyS2InJ true).toHom.map_rel' (a := Sum.inl 1) (b := Sum.inr (Sum.inr (1, 0))) rfl
      · exact (copyS2InJ true).toHom.map_rel' (a := Sum.inl 1) (b := Sum.inr (Sum.inr (1, 1))) rfl
    | baseZ =>
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (copyS2InJ false).toHom.map_rel' (a := Sum.inl 2) (b := Sum.inr (Sum.inr (2, 0))) rfl
      · exact (copyS2InJ false).toHom.map_rel' (a := Sum.inl 2) (b := Sum.inr (Sum.inr (2, 1))) rfl
      · exact (copyS2InJ true).toHom.map_rel' (a := Sum.inl 2) (b := Sum.inr (Sum.inr (2, 0))) rfl
      · exact (copyS2InJ true).toHom.map_rel' (a := Sum.inl 2) (b := Sum.inr (Sum.inr (2, 1))) rfl
    | joinV =>
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
      exact Or.inl ⟨rfl, hv⟩
    | centre s c =>
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (copyS2InJ s).toHom.map_rel' (a := Sum.inr (Sum.inl c)) (b := Sum.inr (Sum.inr (0, c))) rfl
      · exact (copyS2InJ s).toHom.map_rel' (a := Sum.inr (Sum.inl c)) (b := Sum.inr (Sum.inr (1, c))) rfl
      · exact (copyS2InJ s).toHom.map_rel' (a := Sum.inr (Sum.inl c)) (b := Sum.inr (Sum.inr (2, c))) rfl
    | sub s b c =>
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (copyS2InJ s).toHom.map_rel' (a := Sum.inr (Sum.inr (b, c))) (b := Sum.inl b) rfl
      · exact (copyS2InJ s).toHom.map_rel' (a := Sum.inr (Sum.inr (b, c))) (b := Sum.inr (Sum.inl c)) rfl

private def jDeg : JVert → ℕ
  | .baseX _ => 3
  | .baseY => 4
  | .baseZ => 4
  | .joinV => 2
  | .centre _ _ => 3
  | .sub _ _ _ => 2

private lemma jNbrs_card (v : JVert) : (jNbrs v).card = jDeg v := by
  cases v with
  | baseX s => simp [jNbrs, jDeg]
  | baseY => simp [jNbrs, jDeg]
  | baseZ => simp [jNbrs, jDeg]
  | joinV => simp [jNbrs, jDeg]
  | centre s c => simp [jNbrs, jDeg]
  | sub s b c =>
    rw [jNbrs, jDeg, Finset.card_pair]
    fin_cases b <;> simp [JVert.base]

private def jColor : JVert → Bool
  | .baseX _ | .baseY | .baseZ | .centre _ _ => false
  | .joinV | .sub _ _ _ => true

private lemma jColor_adj {u v : JVert} (h : graphJ.Adj u v) : jColor u ≠ jColor v := by
  rw [graphJ_adj_iff] at h
  cases u with
  | baseX s =>
    simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [jColor]
  | baseY | baseZ =>
    simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [jColor]
  | joinV =>
    simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [jColor]
  | centre s c =>
    simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [jColor]
  | sub s b c =>
    simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · fin_cases b <;> simp [JVert.base, jColor]
    · simp [jColor]

private lemma j_common_unique {u w m1 m2 : JVert} (hu : jColor u = false) (huw : u ≠ w)
    (h1 : graphJ.Adj u m1) (h2 : graphJ.Adj m1 w)
    (h3 : graphJ.Adj u m2) (h4 : graphJ.Adj m2 w) : m1 = m2 := by
  have hm1 : jColor m1 = true := by
    have := jColor_adj h1; cases h : jColor m1 <;> simp_all
  have hm2 : jColor m2 = true := by
    have := jColor_adj h3; cases h : jColor m2 <;> simp_all
  have h1' := (graphJ_adj_iff m1 u).mp h1.symm
  have h2' := (graphJ_adj_iff m1 w).mp h2
  have h3' := (graphJ_adj_iff m2 u).mp h3.symm
  have h4' := (graphJ_adj_iff m2 w).mp h4
  cases m1 <;> cases m2 <;> simp [jColor] at hm1 hm2
  · rfl
  · rename_i s b c
    simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h1' h2' h3' h4'
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
      rcases h3' with h3' | h3' <;> rcases h4' with h4' | h4' <;>
      (fin_cases b <;>
        simp only [JVert.base, JVert.baseX.injEq, reduceCtorEq] at h3' h4' <;>
        first | exact (huw rfl).elim | exact absurd (h3'.trans h4'.symm) (by decide))
  · rename_i s b c
    simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h1' h2' h3' h4'
    rcases h3' with rfl | rfl <;> rcases h4' with rfl | rfl <;>
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
      (fin_cases b <;>
        simp only [JVert.base, JVert.baseX.injEq, reduceCtorEq] at h1' h2' <;>
        first | exact (huw rfl).elim | exact absurd (h1'.trans h2'.symm) (by decide))
  · rename_i s1 b1 c1 s2 b2 c2
    simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h1' h2' h3' h4'
    have hbase_ne_c : ∀ s b s' c', JVert.base s b ≠ JVert.centre s' c' := by
      intro s b s' c'; fin_cases b <;> simp [JVert.base]
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
      rcases h3' with h3' | h3' <;> rcases h4' with h4' | h4'
    all_goals first
      | exact (huw rfl).elim
      | exact (hbase_ne_c _ _ _ _ h3').elim
      | exact (hbase_ne_c _ _ _ _ h3'.symm).elim
      | exact (hbase_ne_c _ _ _ _ h4').elim
      | exact (hbase_ne_c _ _ _ _ h4'.symm).elim
      | (cases h4'; fin_cases b1 <;> fin_cases b2 <;> simp [JVert.base] at h3' ⊢)
      | (cases h3'; fin_cases b1 <;> fin_cases b2 <;> simp [JVert.base] at h4' ⊢)

private lemma j_no4 (a b c d : JVert) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : graphJ.Adj a b) (hbc : graphJ.Adj b c) (hcd : graphJ.Adj c d) (hda : graphJ.Adj d a) :
    False := by
  cases hca : jColor a
  · exact hbd (j_common_unique hca hac hab hbc hda.symm hcd.symm)
  · have hcb : jColor b = false := by
      have := jColor_adj hab; cases h : jColor b <;> simp_all
    exact hac (j_common_unique hcb hbd hbc hcd hab.symm hda.symm).symm

private def jIsCentre : JVert → Bool
  | .centre _ _ => true
  | _ => false

private lemma j_no6 : IsHFree cycle6 graphJ := by
  have hsub_flip : ∀ {u m w : JVert}, jColor m = true → m ≠ .joinV → u ≠ w →
      graphJ.Adj u m → graphJ.Adj m w → jIsCentre u ≠ jIsCentre w := by
    intro u m w hm hnj huw h1 h2
    have h1' := (graphJ_adj_iff m u).mp h1.symm
    have h2' := (graphJ_adj_iff m w).mp h2
    cases m <;> simp [jColor] at hm
    · exact (hnj rfl).elim
    · rename_i s b c
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at h1' h2'
      rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
      · exact (huw rfl).elim
      · fin_cases b <;> simp [JVert.base, jIsCentre]
      · fin_cases b <;> simp [JVert.base, jIsCentre]
      · exact (huw rfl).elim
  have hjoin_no : ∀ {x m1 m2 : JVert}, jColor m1 = true → jColor m2 = true →
      m1 ≠ .joinV → m2 ≠ .joinV →
      graphJ.Adj (.baseX false) m1 → graphJ.Adj m1 x →
      graphJ.Adj (.baseX true) m2 → graphJ.Adj m2 x →
      x ≠ .baseX false → x ≠ .baseX true → False := by
    intro x m1 m2 hm1 hm2 h1j h2j a1 b1 a2 b2 hx0 hx1
    have a1' := (graphJ_adj_iff m1 _).mp a1.symm
    have b1' := (graphJ_adj_iff m1 _).mp b1
    have a2' := (graphJ_adj_iff m2 _).mp a2.symm
    have b2' := (graphJ_adj_iff m2 _).mp b2
    cases m1 <;> cases m2 <;> simp [jColor] at hm1 hm2
    · exact (h1j rfl).elim
    · exact (h1j rfl).elim
    · exact (h2j rfl).elim
    · rename_i s1 bx1 cx1 s2 bx2 cx2
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at a1' b1' a2' b2'
      rcases a1' with h | h
      · fin_cases bx1 <;> simp [JVert.base] at h
        subst h
        rcases b1' with rfl | rfl
        · exact hx0 rfl
        · rcases a2' with h' | h'
          · fin_cases bx2 <;> simp [JVert.base] at h'
            subst h'
            rcases b2' with h'' | h''
            · cases h''
            · cases h''
          · cases h'
      · cases h
  have aux : ∀ a0 m1 a2 m3 a4 m5 : JVert,
      [a0, m1, a2, m3, a4, m5].Nodup →
      jColor m1 = true → jColor m3 = true → jColor m5 = true →
      graphJ.Adj a0 m1 → graphJ.Adj m1 a2 →
      graphJ.Adj a2 m3 → graphJ.Adj m3 a4 →
      graphJ.Adj a4 m5 → graphJ.Adj m5 a0 → False := by
    intro a0 m1 a2 m3 a4 m5 hnd hm1 hm3 hm5 e01 e12 e23 e34 e45 e50
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have ha02 : a0 ≠ a2 := hnd.1.2.1
    have ha24 : a2 ≠ a4 := hnd.2.2.1.2.1
    have ha40 : a4 ≠ a0 := Ne.symm hnd.1.2.2.2.1
    have hm13 : m1 ≠ m3 := hnd.2.1.2.1
    have hm15 : m1 ≠ m5 := hnd.2.1.2.2.2
    have hm35 : m3 ≠ m5 := hnd.2.2.2.1.2
    have hcase : ∀ {u v w ma mb mc : JVert},
        jColor mb = true → jColor mc = true →
        ma = .joinV → mb ≠ .joinV → mc ≠ .joinV →
        u ≠ v → w ≠ u → w ≠ v →
        graphJ.Adj u ma → graphJ.Adj ma v →
        graphJ.Adj v mb → graphJ.Adj mb w →
        graphJ.Adj w mc → graphJ.Adj mc u → False := by
      intro u v w ma mb mc hmb hmc hma hmbj hmcj huv hwu hwv g1 g2 g3 g4 g5 g6
      subst hma
      have g1' := (graphJ_adj_iff .joinV u).mp g1.symm
      have g2' := (graphJ_adj_iff .joinV v).mp g2
      simp only [jNbrs, Finset.mem_insert, Finset.mem_singleton] at g1' g2'
      rcases g1' with rfl | rfl <;> rcases g2' with rfl | rfl
      · exact huv rfl
      · exact hjoin_no hmc hmb hmcj hmbj g6.symm g5.symm g3 g4 hwu hwv
      · exact hjoin_no hmb hmc hmbj hmcj g3 g4 g6.symm g5.symm hwv hwu
      · exact huv rfl
    by_cases h1 : m1 = .joinV
    · exact hcase hm3 hm5 h1 (h1 ▸ hm13.symm) (h1 ▸ hm15.symm)
        ha02 ha40 ha24.symm e01 e12 e23 e34 e45 e50
    by_cases h3 : m3 = .joinV
    · exact hcase hm5 hm1 h3 (h3 ▸ hm35.symm) (h3 ▸ hm13)
        ha24 ha02 ha40.symm e23 e34 e45 e50 e01 e12
    by_cases h5 : m5 = .joinV
    · exact hcase hm1 hm3 h5 (h5 ▸ hm15) (h5 ▸ hm35)
        ha40 ha24 ha02.symm e45 e50 e01 e12 e23 e34
    exact hsub_flip hm5 h5 ha40 e45 e50
      (bool_ne_ne (hsub_flip hm1 h1 ha02 e01 e12) (hsub_flip hm3 h3 ha24 e23 e34)).symm
  refine ⟨fun f => ?_⟩
  rcases six_cycle_of_copy f with ⟨v0, v1, v2, v3, v4, v5, hnd, e01, e12, e23, e34, e45, e50⟩
  have flip : ∀ {x y}, graphJ.Adj x y → jColor x = false → jColor y = true :=
    fun h hx => bool_flip_f (jColor_adj h) hx
  have flip' : ∀ {x y}, graphJ.Adj x y → jColor x = true → jColor y = false :=
    fun h hx => bool_flip_t (jColor_adj h) hx
  cases h0 : jColor v0
  · have h1 := flip e01 h0; have h2 := flip' e12 h1; have h3 := flip e23 h2
    have h4 := flip' e34 h3; have h5 := flip e45 h4
    exact aux v0 v1 v2 v3 v4 v5 hnd h1 h3 h5 e01 e12 e23 e34 e45 e50
  · have h1 := flip' e01 h0; have h2 := flip e12 h1; have h3 := flip' e23 h2
    have h4 := flip e34 h3
    exact aux v1 v2 v3 v4 v5 v0 (nodup_rot1 hnd) h2 h4 h0 e12 e23 e34 e45 e50 e01

private def jVertEquiv :
    Bool ⊕ Unit ⊕ Unit ⊕ Unit ⊕ (Bool × Fin 2) ⊕ (Bool × Fin 3 × Fin 2) ≃ JVert where
  toFun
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
  left_inv := by rintro (_ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> rfl

theorem graphJ_props :
    Fintype.card JVert = 21 ∧
    graphJ.edgeSet.ncard = 26 ∧
    IsBipartite graphJ ∧
    IsTwoConnected graphJ ∧
    GirthEq graphJ 8 ∧
    MaxDegEq graphJ 4 := by
  have hcard : Fintype.card JVert = 21 := by
    rw [← Fintype.card_congr jVertEquiv]
    simp
  have hedges : graphJ.edgeSet.ncard = 26 := by
    classical
    have h2 := edgeSet_ncard_eq_half_sum_deg graphJ
    have hsum : ∑ v : JVert, graphJ.degree v = 52 := by
      calc
        ∑ v : JVert, graphJ.degree v = ∑ v : JVert, jDeg v :=
          Finset.sum_congr rfl fun v _ => by rw [degree_eq_card_nbrs graphJ v _ (graphJ_adj_iff v),
            jNbrs_card]
        _ = ∑ x, jDeg (jVertEquiv x) := (Fintype.sum_equiv jVertEquiv _ _ fun _ => rfl).symm
        _ = 52 := by simp [jVertEquiv, jDeg]
    omega
  have hbip : IsBipartite graphJ := ⟨jColor, fun _ _ => jColor_adj⟩
  have h2c : IsTwoConnected graphJ := by
    refine isTwoConnected_of_anchor (by omega) fun v => ?_
    let r : JVert := if v = .baseY then .baseZ else .baseY
    have hr : r ≠ v := by
      dsimp [r]; split_ifs with h
      · simp [h]
      · exact Ne.symm h
    have hr_mem : ∀ s : Bool, ∃ x : SubdivVert 2, embS2InJ s x = r := fun s => by
      dsimp [r]; split_ifs
      · exact ⟨Sum.inl 2, rfl⟩
      · exact ⟨Sum.inl 1, rfl⟩
    have hside : ∀ (s : Bool) (x : SubdivVert 2) (hx : embS2InJ s x ≠ v),
        (graphJ.induce { u | u ≠ v }).Reachable ⟨embS2InJ s x, hx⟩ ⟨r, hr⟩ := by
      intro s x hx
      rcases hr_mem s with ⟨xr, hxr⟩
      have hxr' : (copyS2InJ s) xr ≠ v := by change embS2InJ s xr ≠ v; rw [hxr]; exact hr
      have hrc := twoConnected_copy_reach (copyS2InJ s) (s_del_connected (by omega))
        (s_connected (by omega)) (a := x) (b := xr) hx hxr'
      exact hrc.trans (by
        have heq : (⟨(copyS2InJ s) xr, hxr'⟩ : { u | u ≠ v }) = ⟨r, hr⟩ := Subtype.ext hxr
        rw [heq])
    refine ⟨r, hr, fun u hu => ?_⟩
    cases u with
    | baseX s => exact hside s (Sum.inl 0) hu
    | baseY => exact hside false (Sum.inl 1) hu
    | baseZ => exact hside false (Sum.inl 2) hu
    | centre s c => exact hside s (Sum.inr (Sum.inl c)) hu
    | sub s b c => exact hside s (Sum.inr (Sum.inr (b, c))) hu
    | joinV =>
      by_cases hf : JVert.baseX false = v
      · have ht : JVert.baseX true ≠ v := by simp [← hf]
        exact (reach_induce_adj hu ht (Or.inl ⟨rfl, Or.inr rfl⟩)).trans (hside true (Sum.inl 0) ht)
      · exact (reach_induce_adj hu hf (Or.inl ⟨rfl, Or.inl rfl⟩)).trans (hside false (Sum.inl 0) hf)
  have hgirth : GirthEq graphJ 8 :=
    ⟨girthAtLeast_eight_of_bipartite hbip j_no4 j_no6,
      exists_cycle8_of_copy (copyS2InJ false) (s_exists_cycle8 (by omega))⟩
  have hmax : MaxDegEq graphJ 4 := by
    refine ⟨fun v => ?_, .baseY, ?_⟩
    · rw [neighborSet_ncard_eq_card graphJ v _ (graphJ_adj_iff v), jNbrs_card]
      cases v <;> simp [jDeg]
    · rw [neighborSet_ncard_eq_card graphJ .baseY _ (graphJ_adj_iff .baseY), jNbrs_card]; rfl
  exact ⟨hcard, hedges, hbip, h2c, hgirth, hmax⟩

/-! ### Graph `K` -/

private lemma embS3InK_injective (s : Bool) : Function.Injective (embS3InK s) := by
  rintro (b1 | c1 | p1) (b2 | c2 | p2) h <;> simp only [embS3InK] at h
  · cases h; rfl
  · rcases c2 with ⟨_ | k, hk⟩ <;> cases h
  · split_ifs at h
  · rcases c1 with ⟨_ | k, hk⟩ <;> cases h
  · rcases c1 with ⟨_ | k1, hk1⟩ <;> rcases c2 with ⟨_ | k2, hk2⟩ <;> cases h <;> rfl
  · rcases c1 with ⟨_ | k, hk⟩ <;> dsimp only at h <;> split_ifs at h
    cases s <;> cases h
  · split_ifs at h
  · rcases c2 with ⟨_ | k, hk⟩ <;> dsimp only at h <;> split_ifs at h
    cases s <;> cases h
  · split_ifs at h with h1 h2
    · subst h1; subst h2; rfl
    · cases h; rfl

private def copyS3InK (s : Bool) : (oneSubdivK3 3).Copy graphK :=
  ⟨⟨embS3InK s, fun h => ⟨s, _, _, h, rfl, rfl⟩⟩, embS3InK_injective s⟩

private def kNbrs : KVert → Finset KVert
  | .seam w => {.seam (!w), .sub w ⟨(1, 0), by decide⟩, .sub w ⟨(2, 0), by decide⟩, .base (!w) 0}
  | .base s ⟨0, _⟩ => {.seam (!s), .sub s ⟨(0, 1), by decide⟩, .sub s ⟨(0, 2), by decide⟩}
  | .base s ⟨1, _⟩ => {.sub s ⟨(1, 0), by decide⟩, .sub s ⟨(1, 1), by decide⟩,
      .sub s ⟨(1, 2), by decide⟩}
  | .base s ⟨2, _⟩ => {.sub s ⟨(2, 0), by decide⟩, .sub s ⟨(2, 1), by decide⟩,
      .sub s ⟨(2, 2), by decide⟩}
  | .centre s c => {.sub s ⟨(0, c.succ), by simp⟩, .sub s ⟨(1, c.succ), by simp⟩,
      .sub s ⟨(2, c.succ), by simp⟩}
  | .sub s ⟨(b, ⟨0, _⟩), _⟩ => {.base s b, .seam s}
  | .sub s ⟨(b, ⟨k + 1, hk⟩), _⟩ => {.base s b, .centre s ⟨k, by omega⟩}

private lemma graphK_adj_iff (u v : KVert) : graphK.Adj u v ↔ v ∈ kNbrs u := by
  constructor
  · rintro ⟨s, x, y, hadj, rfl, rfl⟩
    rcases x with b | c | ⟨b, c⟩ <;> rcases y with b' | c' | ⟨b', c'⟩ <;>
      simp only [oneSubdivK3, embS3InK] at hadj ⊢
    · subst hadj; fin_cases b <;> fin_cases c' <;> simp [kNbrs]
    · subst hadj; fin_cases c <;> fin_cases b' <;> simp [kNbrs]
    · subst hadj; fin_cases b' <;> fin_cases c <;> simp [kNbrs]
    · subst hadj; fin_cases b <;> fin_cases c' <;> simp [kNbrs]
  · intro hv
    cases u with
    | seam w =>
      simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (copyS3InK w).toHom.map_rel' (a := Sum.inr (Sum.inl 0)) (b := Sum.inr (Sum.inr (0, 0))) rfl
      · exact (copyS3InK w).toHom.map_rel' (a := Sum.inr (Sum.inl 0)) (b := Sum.inr (Sum.inr (1, 0))) rfl
      · exact (copyS3InK w).toHom.map_rel' (a := Sum.inr (Sum.inl 0)) (b := Sum.inr (Sum.inr (2, 0))) rfl
      · exact ⟨!w, Sum.inr (Sum.inr (0, 0)), Sum.inl 0, rfl, by simp [embS3InK], rfl⟩
    | base s b =>
      fin_cases b <;> simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at hv <;>
        rcases hv with rfl | rfl | rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 0) (b := Sum.inr (Sum.inr (0, 0))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 0) (b := Sum.inr (Sum.inr (0, 1))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 0) (b := Sum.inr (Sum.inr (0, 2))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 1) (b := Sum.inr (Sum.inr (1, 0))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 1) (b := Sum.inr (Sum.inr (1, 1))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 1) (b := Sum.inr (Sum.inr (1, 2))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 2) (b := Sum.inr (Sum.inr (2, 0))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 2) (b := Sum.inr (Sum.inr (2, 1))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inl 2) (b := Sum.inr (Sum.inr (2, 2))) rfl
    | centre s c =>
      simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inr (Sum.inl c.succ))
          (b := Sum.inr (Sum.inr (0, c.succ))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inr (Sum.inl c.succ))
          (b := Sum.inr (Sum.inr (1, c.succ))) rfl
      · exact (copyS3InK s).toHom.map_rel' (a := Sum.inr (Sum.inl c.succ))
          (b := Sum.inr (Sum.inr (2, c.succ))) rfl
    | sub s p =>
      rcases p with ⟨⟨b, c⟩, hp⟩
      rcases c with ⟨_ | k, hk⟩
      · have hb0 : b ≠ 0 := fun h => hp (by subst h; rfl)
        simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨s, Sum.inr (Sum.inr (b, 0)), Sum.inl b, rfl, by simp [embS3InK, hb0], rfl⟩
        · exact ⟨s, Sum.inr (Sum.inr (b, 0)), Sum.inr (Sum.inl 0), rfl,
            by simp [embS3InK, hb0], rfl⟩
      · simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨s, Sum.inr (Sum.inr (b, ⟨k + 1, hk⟩)), Sum.inl b, rfl,
            by simp [embS3InK, hp], rfl⟩
        · exact ⟨s, Sum.inr (Sum.inr (b, ⟨k + 1, hk⟩)), Sum.inr (Sum.inl ⟨k + 1, hk⟩), rfl,
            by simp [embS3InK, hp], rfl⟩

private def kDeg : KVert → ℕ
  | .seam _ => 4
  | .base _ _ => 3
  | .centre _ _ => 3
  | .sub _ _ => 2

private lemma kNbrs_card (v : KVert) : (kNbrs v).card = kDeg v := by
  cases v with
  | seam w => simp [kNbrs, kDeg]
  | base s b => fin_cases b <;> simp [kNbrs, kDeg]
  | centre s c => simp [kNbrs, kDeg]
  | sub s p =>
    rcases p with ⟨⟨b, c⟩, hp⟩
    rcases c with ⟨_ | k, hk⟩ <;> simp [kNbrs, kDeg]

private def kColor : KVert → Bool
  | .seam w => w
  | .base s _ => s
  | .centre s _ => s
  | .sub s _ => !s

private lemma kColor_adj {u v : KVert} (h : graphK.Adj u v) : kColor u ≠ kColor v := by
  rw [graphK_adj_iff] at h
  cases u with
  | seam w =>
    simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> cases w <;> decide
  | base s b =>
    fin_cases b <;> simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at h <;>
      rcases h with rfl | rfl | rfl <;> cases s <;> decide
  | centre s c =>
    simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> cases s <;> simp [kColor]
  | sub s p =>
    rcases p with ⟨⟨b, c⟩, hp⟩
    rcases c with ⟨_ | k, hk⟩ <;>
      simp only [kNbrs, Finset.mem_insert, Finset.mem_singleton] at h <;>
      rcases h with rfl | rfl <;> cases s <;> simp [kColor]

private def kSide : KVert → Option Bool
  | .seam _ => none
  | .base s _ => some s
  | .centre s _ => some s
  | .sub s _ => some s

private def kIn (s : Bool) (v : KVert) : Prop := kSide v = none ∨ kSide v = some s

private def pullK (s : Bool) : KVert → SubdivVert 3
  | .seam w => if w = s then Sum.inr (Sum.inl 0) else Sum.inr (Sum.inr (0, 0))
  | .base _ b => Sum.inl b
  | .centre _ c => Sum.inr (Sum.inl c.succ)
  | .sub _ p => Sum.inr (Sum.inr p.1)

private lemma emb_pullK {s : Bool} {v : KVert} (hv : kIn s v) : embS3InK s (pullK s v) = v := by
  cases v with
  | seam w =>
    simp only [pullK]
    split_ifs with h
    · subst h; rfl
    · simp only [embS3InK, ↓reduceDIte]
      cases s <;> cases w <;> simp_all
  | base s' b =>
    rcases hv with h | h <;> simp [kSide] at h
    subst h; rfl
  | centre s' c =>
    rcases hv with h | h <;> simp [kSide] at h
    subst h; rfl
  | sub s' p =>
    rcases hv with h | h <;> simp [kSide] at h
    subst h; simp [pullK, embS3InK, p.2]

private lemma kIn_emb (s : Bool) (x : SubdivVert 3) : kIn s (embS3InK s x) := by
  rcases x with b | c | p
  · exact Or.inr rfl
  · rcases c with ⟨_ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [embS3InK]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma k_no_cross {u v : KVert} {s1 s2 : Bool} (h : graphK.Adj u v)
    (hu : kSide u = some s1) (hv : kSide v = some s2) : s1 = s2 := by
  rcases h with ⟨s, x, y, _, rfl, rfl⟩
  have h1 := kIn_emb s x
  have h2 := kIn_emb s y
  rcases h1 with h1 | h1 <;> rw [hu] at h1 <;> try cases h1
  rcases h2 with h2 | h2 <;> rw [hv] at h2 <;> try cases h2
  rfl

private lemma pullK_adj {s : Bool} {u v : KVert} (hu : kIn s u) (hv : kIn s v)
    (h : graphK.Adj u v) : (oneSubdivK3 3).Adj (pullK s u) (pullK s v) := by
  rcases h with ⟨s', x, y, hxy, rfl, rfl⟩
  by_cases hss : s' = s
  · subst hss
    rw [embS3InK_injective _ (emb_pullK hu), embS3InK_injective _ (emb_pullK hv)]
    exact hxy
  · have hux : kSide (embS3InK s' x) = none := by
      rcases hu with h1 | h1
      · exact h1
      · rcases kIn_emb s' x with h2 | h2
        · exact h2
        · rw [h1] at h2; cases h2; exact (hss rfl).elim
    have hvy : kSide (embS3InK s' y) = none := by
      rcases hv with h1 | h1
      · exact h1
      · rcases kIn_emb s' y with h2 | h2
        · exact h2
        · rw [h1] at h2; cases h2; exact (hss rfl).elim
    have hne : embS3InK s' x ≠ embS3InK s' y :=
      fun heq => hxy.ne (embS3InK_injective s' heq)
    cases hx : embS3InK s' x <;> rw [hx] at hux <;> simp [kSide] at hux
    cases hy : embS3InK s' y <;> rw [hy] at hvy <;> simp [kSide] at hvy
    rw [hx, hy] at hne
    rename_i w1 w2
    cases s <;> cases w1 <;> cases w2 <;> simp_all [pullK, oneSubdivK3]

private lemma k_none_eq_of_color {u v : KVert} (hu : kSide u = none) (hv : kSide v = none)
    (hc : kColor u = kColor v) : u = v := by
  cases u <;> simp [kSide] at hu
  cases v <;> simp [kSide] at hv
  simp [kColor] at hc
  subst hc; rfl

private lemma k_no4 (v0 v1 v2 v3 : KVert) (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (e01 : graphK.Adj v0 v1) (e12 : graphK.Adj v1 v2)
    (e23 : graphK.Adj v2 v3) (e30 : graphK.Adj v3 v0) : False := by
  have pull_side : ∀ s : Bool, kIn s v0 → kIn s v1 → kIn s v2 → kIn s v3 → False := by
    intro s i0 i1 i2 i3
    exact s_no4 (pullK s v0) (pullK s v1) (pullK s v2) (pullK s v3)
      (fun h => h02 (by rw [← emb_pullK i0, ← emb_pullK i2, h]))
      (fun h => h13 (by rw [← emb_pullK i1, ← emb_pullK i3, h]))
      (pullK_adj i0 i1 e01) (pullK_adj i1 i2 e12) (pullK_adj i2 i3 e23) (pullK_adj i3 i0 e30)
  have hc02 : kColor v0 = kColor v2 := bool_ne_ne (kColor_adj e01) (kColor_adj e12)
  have hc13 : kColor v1 = kColor v3 := bool_ne_ne (kColor_adj e12) (kColor_adj e23)
  by_cases hF : kIn false v0 ∧ kIn false v1 ∧ kIn false v2 ∧ kIn false v3
  · exact pull_side false hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
  by_cases hT : kIn true v0 ∧ kIn true v1 ∧ kIn true v2 ∧ kIn true v3
  · exact pull_side true hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  have hFT : ∀ {a b c d : KVert}, a ≠ c → b ≠ d → kColor b = kColor d →
      graphK.Adj a b → graphK.Adj b c → graphK.Adj c d → graphK.Adj d a →
      kSide a = some false →
      ¬ (kSide a = some true ∨ kSide b = some true ∨ kSide c = some true ∨ kSide d = some true) := by
    intro a b c d _ hbd hcbd g1 g2 g3 g4 ha hor
    rcases hor with h | h | h | h
    · rw [ha] at h; cases h
    · cases k_no_cross g1 ha h
    · have hb : kSide b = none := by
        cases h' : kSide b with
        | none => rfl
        | some s =>
          have := k_no_cross g1 ha h'; have := k_no_cross g2 h' h; simp_all
      have hd : kSide d = none := by
        cases h' : kSide d with
        | none => rfl
        | some s =>
          have := k_no_cross g3 h h'; have := k_no_cross g4 h' ha; simp_all
      exact hbd (k_none_eq_of_color hb hd hcbd)
    · cases k_no_cross g4 h ha
  have notIn : ∀ s w, ¬ kIn s w → kSide w = some (!s) := by
    intro s w hw; cases hs : kSide w <;> cases s <;> simp_all [kIn]
  simp only [not_and_or] at hF hT
  have hhasT : kSide v0 = some true ∨ kSide v1 = some true ∨ kSide v2 = some true ∨ kSide v3 = some true := by
    rcases hF with h | h | h | h
    · exact Or.inl (notIn false v0 h)
    · exact Or.inr (Or.inl (notIn false v1 h))
    · exact Or.inr (Or.inr (Or.inl (notIn false v2 h)))
    · exact Or.inr (Or.inr (Or.inr (notIn false v3 h)))
  rcases hT with h | h | h | h
  · exact hFT h02 h13 hc13 e01 e12 e23 e30 (notIn true v0 h) hhasT
  · exact hFT h13 h02.symm hc02.symm e12 e23 e30 e01 (notIn true v1 h) (by tauto)
  · exact hFT h02.symm h13.symm hc13.symm e23 e30 e01 e12 (notIn true v2 h) (by tauto)
  · exact hFT h13.symm h02 hc02 e30 e01 e12 e23 (notIn true v3 h) (by tauto)

private lemma k_no_seam_path3 {w1 a b w2 : KVert}
    (hw1 : kSide w1 = none) (hw2 : kSide w2 = none)
    (ha : kSide a = some false) (hb : kSide b = some false)
    (e1 : graphK.Adj w1 a) (e2 : graphK.Adj a b) (e3 : graphK.Adj b w2) : False := by
  have core : ∀ {x y : KVert}, kSide x = some false → kSide y = some false →
      graphK.Adj (.seam false) x → graphK.Adj x y → graphK.Adj y (.seam true) → False := by
    intro x y hx hy g1 g2 g3
    have h1 := pullK_adj (s := false) (Or.inl rfl) (Or.inr hx) g1
    have h2 := pullK_adj (s := false) (Or.inr hx) (Or.inr hy) g2
    have h3 := pullK_adj (s := false) (Or.inr hy) (Or.inl rfl) g3
    change (oneSubdivK3 3).Adj (Sum.inr (Sum.inl 0)) (pullK false x) at h1
    change (oneSubdivK3 3).Adj (pullK false y) (Sum.inr (Sum.inr (0, 0))) at h3
    have hxne : pullK false x ≠ Sum.inr (Sum.inr (0, 0)) := by
      intro h
      have := emb_pullK (Or.inr hx)
      rw [h] at this
      simp [embS3InK] at this
      rw [← this] at hx; cases hx
    have hyne : pullK false y ≠ Sum.inr (Sum.inl 0) := by
      intro h
      have := emb_pullK (Or.inr hy)
      rw [h] at this
      simp [embS3InK] at this
      rw [← this] at hy; cases hy
    generalize pullK false x = ax at h1 h2 hxne
    generalize pullK false y = ay at h2 h3 hyne
    rcases ax with bx | cx | ⟨bx, cx⟩ <;> simp only [oneSubdivK3] at h1
    cases h1
    rcases ay with by' | cy | ⟨by', cy⟩ <;> simp only [oneSubdivK3] at h2 h3
    · cases h2; cases h3; exact hxne rfl
    · cases h2; exact hyne rfl
  cases w1 <;> simp [kSide] at hw1
  cases w2 <;> simp [kSide] at hw2
  rename_i b1 b2
  have hne : b1 ≠ b2 := by
    have h1 := bool_ne_ne (kColor_adj e1) (kColor_adj e2)
    have h2 := kColor_adj e3
    rw [← h1] at h2
    exact h2
  cases b1 <;> cases b2 <;> simp at hne
  · exact core ha hb e1 e2 e3
  · exact core hb ha e3.symm e2.symm e1.symm

private lemma k_no6 : IsHFree cycle6 graphK := by
  have aux : ∀ v0 v1 v2 v3 v4 v5 : KVert,
      [v0, v1, v2, v3, v4, v5].Nodup →
      kSide v0 = some false →
      (∃ s ∈ [v1, v2, v3, v4, v5], kSide s = some true) →
      graphK.Adj v0 v1 → graphK.Adj v1 v2 → graphK.Adj v2 v3 →
      graphK.Adj v3 v4 → graphK.Adj v4 v5 → graphK.Adj v5 v0 → False := by
    intro v0 v1 v2 v3 v4 v5 hnd hs0 htrue e01 e12 e23 e34 e45 e50
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hev : ∀ {x y z}, graphK.Adj x y → graphK.Adj y z → kColor x = kColor z :=
      fun h1 h2 => bool_ne_ne (kColor_adj h1) (kColor_adj h2)
    have hnn13 : ¬ (kSide v1 = none ∧ kSide v3 = none) := fun ⟨a, b⟩ =>
      hnd.2.1.2.1 (k_none_eq_of_color a b (hev e12 e23))
    have hnn35 : ¬ (kSide v3 = none ∧ kSide v5 = none) := fun ⟨a, b⟩ =>
      hnd.2.2.2.1.2 (k_none_eq_of_color a b (hev e34 e45))
    have hnn51 : ¬ (kSide v5 = none ∧ kSide v1 = none) := fun ⟨a, b⟩ =>
      hnd.2.1.2.2.2 (k_none_eq_of_color b a (hev e50 e01).symm)
    have hnn24 : ¬ (kSide v2 = none ∧ kSide v4 = none) := fun ⟨a, b⟩ =>
      hnd.2.2.1.2.1 (k_none_eq_of_color a b (hev e23 e34))
    have ht1 : kSide v1 ≠ some true := fun h => by
      have := k_no_cross e01 hs0 h; cases this
    have ht5 : kSide v5 ≠ some true := fun h => by
      have := k_no_cross e50 h hs0; cases this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htrue
    rcases htrue with ⟨w, rfl | rfl | rfl | rfl | rfl, hwt⟩
    · exact ht1 hwt
    · have s1 : kSide v1 = none := by
        cases h : kSide v1
        · rfl
        · rename_i b; have := k_no_cross e01 hs0 h; have := k_no_cross e12 h hwt; simp_all
      have s3 : kSide v3 = some true := by
        cases h : kSide v3
        · exact (hnn13 ⟨s1, h⟩).elim
        · rename_i b; have := k_no_cross e23 hwt h; simp_all
      have s5 : kSide v5 = some false := by
        cases h : kSide v5
        · exact (hnn51 ⟨h, s1⟩).elim
        · rename_i b; have := k_no_cross e50 h hs0; simp_all
      have s4 : kSide v4 = none := by
        cases h : kSide v4
        · rfl
        · rename_i b; have := k_no_cross e34 s3 h; have := k_no_cross e45 h s5; simp_all
      exact k_no_seam_path3 s4 s1 s5 hs0 e45 e50 e01
    · cases s1 : kSide v1 with
      | none =>
        have s5 : kSide v5 = some false := by
          cases h : kSide v5
          · exact (hnn51 ⟨h, s1⟩).elim
          · rename_i b; have := k_no_cross e50 h hs0; simp_all
        have s4 : kSide v4 = none := by
          cases h : kSide v4
          · rfl
          · rename_i b; have := k_no_cross e34 hwt h; have := k_no_cross e45 h s5; simp_all
        exact k_no_seam_path3 s4 s1 s5 hs0 e45 e50 e01
      | some b1 =>
        have hb1 : b1 = false := (k_no_cross e01 hs0 s1).symm
        subst hb1
        have s2 : kSide v2 = none := by
          cases h : kSide v2
          · rfl
          · rename_i b; have := k_no_cross e12 s1 h; have := k_no_cross e23 h hwt; simp_all
        have s4 : kSide v4 = some true := by
          cases h : kSide v4
          · exact (hnn24 ⟨s2, h⟩).elim
          · rename_i b; have := k_no_cross e34 hwt h; simp_all
        have s5 : kSide v5 = none := by
          cases h : kSide v5
          · rfl
          · rename_i b; have := k_no_cross e45 s4 h; have := k_no_cross e50 h hs0; simp_all
        exact k_no_seam_path3 s5 s2 hs0 s1 e50 e01 e12
    · have s5 : kSide v5 = none := by
        cases h : kSide v5
        · rfl
        · rename_i b; have := k_no_cross e45 hwt h; have := k_no_cross e50 h hs0; simp_all
      have s1 : kSide v1 = some false := by
        cases h : kSide v1
        · exact (hnn51 ⟨s5, h⟩).elim
        · rename_i b; have := k_no_cross e01 hs0 h; simp_all
      have s3 : kSide v3 = some true := by
        cases h : kSide v3
        · exact (hnn35 ⟨h, s5⟩).elim
        · rename_i b; have := k_no_cross e34 h hwt; simp_all
      have s2 : kSide v2 = none := by
        cases h : kSide v2
        · rfl
        · rename_i b; have := k_no_cross e12 s1 h; have := k_no_cross e23 h s3; simp_all
      exact k_no_seam_path3 s5 s2 hs0 s1 e50 e01 e12
    · exact ht5 hwt
  refine ⟨fun f => ?_⟩
  rcases six_cycle_of_copy f with ⟨v0, v1, v2, v3, v4, v5, hnd, e01, e12, e23, e34, e45, e50⟩
  have pull_side : ∀ s : Bool, kIn s v0 → kIn s v1 → kIn s v2 → kIn s v3 → kIn s v4 → kIn s v5 →
      False := by
    intro s i0 i1 i2 i3 i4 i5
    have hpnd : [pullK s v0, pullK s v1, pullK s v2, pullK s v3, pullK s v4, pullK s v5].Nodup := by
      have hinj : ∀ {x y : KVert}, kIn s x → kIn s y → pullK s x = pullK s y → x = y :=
        fun hx hy h => by rw [← emb_pullK hx, ← emb_pullK hy, h]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true] at hnd ⊢
      refine ⟨⟨fun h => hnd.1.1 (hinj i0 i1 h), fun h => hnd.1.2.1 (hinj i0 i2 h),
               fun h => hnd.1.2.2.1 (hinj i0 i3 h), fun h => hnd.1.2.2.2.1 (hinj i0 i4 h),
               fun h => hnd.1.2.2.2.2 (hinj i0 i5 h)⟩,
              ⟨fun h => hnd.2.1.1 (hinj i1 i2 h), fun h => hnd.2.1.2.1 (hinj i1 i3 h),
               fun h => hnd.2.1.2.2.1 (hinj i1 i4 h), fun h => hnd.2.1.2.2.2 (hinj i1 i5 h)⟩,
              ⟨fun h => hnd.2.2.1.1 (hinj i2 i3 h), fun h => hnd.2.2.1.2.1 (hinj i2 i4 h),
               fun h => hnd.2.2.1.2.2 (hinj i2 i5 h)⟩,
              ⟨fun h => hnd.2.2.2.1.1 (hinj i3 i4 h), fun h => hnd.2.2.2.1.2 (hinj i3 i5 h)⟩,
              fun h => hnd.2.2.2.2 (hinj i4 i5 h)⟩
    exact s_no6 _ _ _ _ _ _ hpnd (pullK_adj i0 i1 e01) (pullK_adj i1 i2 e12)
      (pullK_adj i2 i3 e23) (pullK_adj i3 i4 e34) (pullK_adj i4 i5 e45) (pullK_adj i5 i0 e50)
  by_cases hF : kIn false v0 ∧ kIn false v1 ∧ kIn false v2 ∧
      kIn false v3 ∧ kIn false v4 ∧ kIn false v5
  · exact pull_side false hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2
  by_cases hT : kIn true v0 ∧ kIn true v1 ∧ kIn true v2 ∧
      kIn true v3 ∧ kIn true v4 ∧ kIn true v5
  · exact pull_side true hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2
  have hex : ∀ (s : Bool), ¬ (kIn s v0 ∧ kIn s v1 ∧ kIn s v2 ∧
      kIn s v3 ∧ kIn s v4 ∧ kIn s v5) →
      ∃ w ∈ [v0, v1, v2, v3, v4, v5], kSide w = some (!s) := by
    intro s hnot
    have hmem : ∀ w, ¬ kIn s w → kSide w = some (!s) := by
      intro w hw; cases hs : kSide w <;> cases s <;> simp_all [kIn]
    simp only [not_and_or, List.mem_cons, List.not_mem_nil, or_false] at hnot ⊢
    rcases hnot with h | h | h | h | h | h
    · exact ⟨v0, Or.inl rfl, hmem v0 h⟩
    · exact ⟨v1, Or.inr (Or.inl rfl), hmem v1 h⟩
    · exact ⟨v2, Or.inr (Or.inr (Or.inl rfl)), hmem v2 h⟩
    · exact ⟨v3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hmem v3 h⟩
    · exact ⟨v4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hmem v4 h⟩
    · exact ⟨v5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hmem v5 h⟩
  rcases hex false hF with ⟨wt, hwt_mem, hwt⟩
  rcases hex true hT with ⟨wf, hwf_mem, hwf⟩
  simp only [Bool.not_false, Bool.not_true, List.mem_cons, List.not_mem_nil, or_false] at hwt hwf hwt_mem hwf_mem
  have hwt_ne : wt ≠ wf := fun h => by rw [h, hwf] at hwt; cases hwt
  have hwt0 : wt ≠ v0 → ∃ s ∈ [v1, v2, v3, v4, v5], kSide s = some true := fun h =>
    ⟨wt, by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hwt_mem.resolve_left h, hwt⟩
  have hwt1 : wt ≠ v1 → ∃ s ∈ [v2, v3, v4, v5, v0], kSide s = some true := fun h =>
    ⟨wt, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hwt_mem with r | r | r | r | r | r
      · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
      · exact (h r).elim
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inl r))
      · exact Or.inr (Or.inr (Or.inr (Or.inl r))), hwt⟩
  have hwt2 : wt ≠ v2 → ∃ s ∈ [v3, v4, v5, v0, v1], kSide s = some true := fun h =>
    ⟨wt, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hwt_mem with r | r | r | r | r | r
      · exact Or.inr (Or.inr (Or.inr (Or.inl r)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
      · exact (h r).elim
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inl r)), hwt⟩
  have hwt3 : wt ≠ v3 → ∃ s ∈ [v4, v5, v0, v1, v2], kSide s = some true := fun h =>
    ⟨wt, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hwt_mem with r | r | r | r | r | r
      · exact Or.inr (Or.inr (Or.inl r))
      · exact Or.inr (Or.inr (Or.inr (Or.inl r)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
      · exact (h r).elim
      · exact Or.inl r
      · exact Or.inr (Or.inl r), hwt⟩
  have hwt4 : wt ≠ v4 → ∃ s ∈ [v5, v0, v1, v2, v3], kSide s = some true := fun h =>
    ⟨wt, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hwt_mem with r | r | r | r | r | r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inl r))
      · exact Or.inr (Or.inr (Or.inr (Or.inl r)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
      · exact (h r).elim
      · exact Or.inl r, hwt⟩
  have hwt5 : wt ≠ v5 → ∃ s ∈ [v0, v1, v2, v3, v4], kSide s = some true := fun h =>
    ⟨wt, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hwt_mem with r | r | r | r | r | r
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inl r))
      · exact Or.inr (Or.inr (Or.inr (Or.inl r)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
      · exact (h r).elim, hwt⟩
  rcases hwf_mem with h | h | h | h | h | h <;> rw [h] at hwf hwt_ne
  · exact aux v0 v1 v2 v3 v4 v5 hnd hwf (hwt0 hwt_ne) e01 e12 e23 e34 e45 e50
  · exact aux v1 v2 v3 v4 v5 v0 (nodup_rot1 hnd) hwf (hwt1 hwt_ne) e12 e23 e34 e45 e50 e01
  · exact aux v2 v3 v4 v5 v0 v1 (nodup_rot1 (nodup_rot1 hnd)) hwf (hwt2 hwt_ne)
      e23 e34 e45 e50 e01 e12
  · exact aux v3 v4 v5 v0 v1 v2 (nodup_rot1 (nodup_rot1 (nodup_rot1 hnd))) hwf (hwt3 hwt_ne)
      e34 e45 e50 e01 e12 e23
  · exact aux v4 v5 v0 v1 v2 v3 (nodup_rot1 (nodup_rot1 (nodup_rot1 (nodup_rot1 hnd)))) hwf
      (hwt4 hwt_ne) e45 e50 e01 e12 e23 e34
  · exact aux v5 v0 v1 v2 v3 v4
      (nodup_rot1 (nodup_rot1 (nodup_rot1 (nodup_rot1 (nodup_rot1 hnd))))) hwf
      (hwt5 hwt_ne) e50 e01 e12 e23 e34 e45

private def kVertEquiv :
    Bool ⊕ (Bool × Fin 3) ⊕ (Bool × Fin 2) ⊕ (Bool × { p : Fin 3 × Fin 3 // p ≠ (0, 0) }) ≃
      KVert where
  toFun
    | .inl w => .seam w
    | .inr (.inl (s, b)) => .base s b
    | .inr (.inr (.inl (s, c))) => .centre s c
    | .inr (.inr (.inr (s, p))) => .sub s p
  invFun
    | .seam w => .inl w
    | .base s b => .inr (.inl (s, b))
    | .centre s c => .inr (.inr (.inl (s, c)))
    | .sub s p => .inr (.inr (.inr (s, p)))
  left_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl

theorem graphK_props :
    Fintype.card KVert = 28 ∧
    graphK.edgeSet.ncard = 35 ∧
    IsBipartite graphK ∧
    IsTwoConnected graphK ∧
    GirthEq graphK 8 ∧
    MaxDegEq graphK 4 := by
  have hsub8 : Fintype.card { p : Fin 3 × Fin 3 // p ≠ (0, 0) } = 8 := by decide
  have hcard : Fintype.card KVert = 28 := by
    rw [← Fintype.card_congr kVertEquiv]
    simp [hsub8]
  have hedges : graphK.edgeSet.ncard = 35 := by
    classical
    have h2 := edgeSet_ncard_eq_half_sum_deg graphK
    have hsum : ∑ v : KVert, graphK.degree v = 70 := by
      calc
        ∑ v : KVert, graphK.degree v = ∑ v : KVert, kDeg v :=
          Finset.sum_congr rfl fun v _ => by rw [degree_eq_card_nbrs graphK v _ (graphK_adj_iff v),
            kNbrs_card]
        _ = ∑ x, kDeg (kVertEquiv x) := (Fintype.sum_equiv kVertEquiv _ _ fun _ => rfl).symm
        _ = 70 := by simp [kVertEquiv, kDeg, hsub8]
    omega
  have hbip : IsBipartite graphK := ⟨kColor, fun _ _ => kColor_adj⟩
  have h2c : IsTwoConnected graphK := by
    refine isTwoConnected_of_anchor (by omega) fun v => ?_
    let r : KVert := if v = .seam false then .seam true else .seam false
    have hr : r ≠ v := by
      dsimp [r]; split_ifs with h
      · simp [h]
      · exact Ne.symm h
    have hside : ∀ (s : Bool) (u : KVert) (hsu : kIn s u) (hu : u ≠ v),
        (graphK.induce { x | x ≠ v }).Reachable ⟨u, hu⟩ ⟨r, hr⟩ := by
      intro s u hsu hu
      have hsr : kIn s r := by dsimp [r]; split_ifs <;> exact Or.inl rfl
      have h1 : (copyS3InK s) (pullK s u) = u := emb_pullK hsu
      have h2 : (copyS3InK s) (pullK s r) = r := emb_pullK hsr
      have hu' : (copyS3InK s) (pullK s u) ≠ v := by rw [h1]; exact hu
      have hr' : (copyS3InK s) (pullK s r) ≠ v := by rw [h2]; exact hr
      have hrc := twoConnected_copy_reach (copyS3InK s) (s_del_connected (by omega))
        (s_connected (by omega)) (a := pullK s u) (b := pullK s r) hu' hr'
      have e1 : (⟨u, hu⟩ : { x | x ≠ v }) = ⟨(copyS3InK s) (pullK s u), hu'⟩ := Subtype.ext h1.symm
      have e2 : (⟨(copyS3InK s) (pullK s r), hr'⟩ : { x | x ≠ v }) = ⟨r, hr⟩ := Subtype.ext h2
      rw [e1, ← e2]; exact hrc
    refine ⟨r, hr, fun u hu => ?_⟩
    cases hs : kSide u with
    | none => exact hside false u (Or.inl hs) hu
    | some s => exact hside s u (Or.inr hs) hu
  have hgirth : GirthEq graphK 8 :=
    ⟨girthAtLeast_eight_of_bipartite hbip k_no4 k_no6,
      exists_cycle8_of_copy (copyS3InK false) (s_exists_cycle8 (by omega))⟩
  have hmax : MaxDegEq graphK 4 := by
    refine ⟨fun v => ?_, .seam false, ?_⟩
    · rw [neighborSet_ncard_eq_card graphK v _ (graphK_adj_iff v), kNbrs_card]
      cases v <;> simp [kDeg]
    · rw [neighborSet_ncard_eq_card graphK (.seam false) _ (graphK_adj_iff _), kNbrs_card]; rfl
  exact ⟨hcard, hedges, hbip, h2c, hgirth, hmax⟩

/-! ### Graph `H_m` -/

private def embS2InH {m : ℕ} (i : Fin m) : SubdivVert 2 → HVert m
  | Sum.inl ⟨0, _⟩ => .coreY
  | Sum.inl ⟨1, _⟩ => .coreZ
  | Sum.inl ⟨2, _⟩ => .petalX i
  | Sum.inr (Sum.inl ⟨0, _⟩) => .coreU
  | Sum.inr (Sum.inl ⟨1, _⟩) => .petalV i
  | Sum.inr (Sum.inr (⟨0, _⟩, ⟨0, _⟩)) => .coreMidY
  | Sum.inr (Sum.inr (⟨1, _⟩, ⟨0, _⟩)) => .coreMidZ
  | Sum.inr (Sum.inr (⟨2, _⟩, ⟨0, _⟩)) => .coreLam
  | Sum.inr (Sum.inr (⟨0, _⟩, ⟨1, _⟩)) => .petalMidY i
  | Sum.inr (Sum.inr (⟨1, _⟩, ⟨1, _⟩)) => .petalMidZ i
  | Sum.inr (Sum.inr (⟨2, _⟩, ⟨1, _⟩)) => .petalC i

private def unembS2InH {m : ℕ} : HVert m → SubdivVert 2
  | .coreY => Sum.inl 0
  | .coreZ => Sum.inl 1
  | .petalX _ => Sum.inl 2
  | .coreU => Sum.inr (Sum.inl 0)
  | .petalV _ => Sum.inr (Sum.inl 1)
  | .coreMidY => Sum.inr (Sum.inr (0, 0))
  | .coreMidZ => Sum.inr (Sum.inr (1, 0))
  | .coreLam => Sum.inr (Sum.inr (2, 0))
  | .petalMidY _ => Sum.inr (Sum.inr (0, 1))
  | .petalMidZ _ => Sum.inr (Sum.inr (1, 1))
  | .petalC _ => Sum.inr (Sum.inr (2, 1))

private lemma unembS2InH_left {m : ℕ} (i : Fin m) (x : SubdivVert 2) :
    unembS2InH (embS2InH i x) = x := by
  rcases x with ⟨b, hb⟩ | ⟨c, hc⟩ | ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
  · match b, hb with | 0, _ | 1, _ | 2, _ => rfl
  · match c, hc with | 0, _ | 1, _ => rfl
  · match b, hb, c, hc with
    | 0, _, 0, _ | 1, _, 0, _ | 2, _, 0, _ | 0, _, 1, _ | 1, _, 1, _ | 2, _, 1, _ => rfl

private def copyS2InH {m : ℕ} (i : Fin m) : (oneSubdivK3 2).Copy (graphH m) where
  toHom := ⟨embS2InH i, by
    rintro (⟨b1, hb1⟩ | ⟨c1, hc1⟩ | ⟨⟨b1, hb1⟩, ⟨c1, hc1⟩⟩)
      (⟨b2, hb2⟩ | ⟨c2, hc2⟩ | ⟨⟨b2, hb2⟩, ⟨c2, hc2⟩⟩) h
    · cases h
    · cases h
    · change (⟨b1, hb1⟩ : Fin 3) = ⟨b2, hb2⟩ at h; cases h
      match b1, hb1, c2, hc2 with
      | 0, _, 0, _ | 1, _, 0, _ | 2, _, 0, _ | 0, _, 1, _ | 1, _, 1, _ | 2, _, 1, _ =>
        simp [embS2InH, graphH, hDir]
    · cases h
    · cases h
    · change (⟨c1, hc1⟩ : Fin 2) = ⟨c2, hc2⟩ at h; cases h
      match b2, hb2, c1, hc1 with
      | 0, _, 0, _ | 1, _, 0, _ | 2, _, 0, _ | 0, _, 1, _ | 1, _, 1, _ | 2, _, 1, _ =>
        simp [embS2InH, graphH, hDir]
    · change (⟨b2, hb2⟩ : Fin 3) = ⟨b1, hb1⟩ at h; cases h
      match b1, hb1, c1, hc1 with
      | 0, _, 0, _ | 1, _, 0, _ | 2, _, 0, _ | 0, _, 1, _ | 1, _, 1, _ | 2, _, 1, _ =>
        simp [embS2InH, graphH, hDir]
    · change (⟨c2, hc2⟩ : Fin 2) = ⟨c1, hc1⟩ at h; cases h
      match b1, hb1, c1, hc1 with
      | 0, _, 0, _ | 1, _, 0, _ | 2, _, 0, _ | 0, _, 1, _ | 1, _, 1, _ | 2, _, 1, _ =>
        simp [embS2InH, graphH, hDir]
    · cases h⟩
  injective' := fun x y h => by
    change embS2InH i x = embS2InH i y at h
    have := congrArg unembS2InH h
    rwa [unembS2InH_left, unembS2InH_left] at this

private def hNbrs {m : ℕ} : HVert m → Finset (HVert m)
  | .coreU => {.coreMidY, .coreMidZ, .coreLam}
  | .coreY => insert .coreMidY (Finset.univ.image HVert.petalMidY)
  | .coreZ => insert .coreMidZ (Finset.univ.image HVert.petalMidZ)
  | .coreLam => insert .coreU (Finset.univ.image HVert.petalX)
  | .coreMidY => {.coreU, .coreY}
  | .coreMidZ => {.coreU, .coreZ}
  | .petalV i => {.petalMidY i, .petalMidZ i, .petalC i}
  | .petalMidY i => {.petalV i, .coreY}
  | .petalMidZ i => {.petalV i, .coreZ}
  | .petalC i => {.petalV i, .petalX i}
  | .petalX i => {.petalC i, .coreLam}

private lemma graphH_adj_iff {m : ℕ} (u v : HVert m) : (graphH m).Adj u v ↔ v ∈ hNbrs u := by
  cases u <;> cases v <;> simp [graphH, hDir, hNbrs, eq_comm]

private def hDeg (m : ℕ) : HVert m → ℕ
  | .coreU => 3
  | .coreY => 1 + m
  | .coreZ => 1 + m
  | .coreLam => 1 + m
  | .coreMidY => 2
  | .coreMidZ => 2
  | .petalV _ => 3
  | .petalMidY _ => 2
  | .petalMidZ _ => 2
  | .petalC _ => 2
  | .petalX _ => 2

private lemma hNbrs_card {m : ℕ} (v : HVert m) : (hNbrs v).card = hDeg m v := by
  cases v with
  | coreU | coreMidY | coreMidZ | petalV _ | petalMidY _ | petalMidZ _ | petalC _ | petalX _ =>
    simp [hNbrs, hDeg]
  | coreY =>
    rw [hNbrs, hDeg, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_fin]
    omega
  | coreZ =>
    rw [hNbrs, hDeg, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_fin]
    omega
  | coreLam =>
    rw [hNbrs, hDeg, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_fin]
    omega

private def hColor {m : ℕ} : HVert m → Bool
  | .coreU | .coreY | .coreZ | .petalV _ | .petalX _ => false
  | .coreMidY | .coreMidZ | .coreLam | .petalMidY _ | .petalMidZ _ | .petalC _ => true

private lemma hColor_adj {m : ℕ} {u v : HVert m} (h : (graphH m).Adj u v) :
    hColor u ≠ hColor v := by
  cases u <;> cases v <;> simp [graphH, hDir, hColor] at h ⊢

private lemma h_common_unique {m : ℕ} {u w b1 b2 : HVert m} (hu : hColor u = false) (huw : u ≠ w)
    (h1 : (graphH m).Adj u b1) (h2 : (graphH m).Adj b1 w)
    (h3 : (graphH m).Adj u b2) (h4 : (graphH m).Adj b2 w) : b1 = b2 := by
  have hb1 : hColor b1 = true := bool_flip_f (hColor_adj h1) hu
  have hb2 : hColor b2 = true := bool_flip_f (hColor_adj h3) hu
  have h1' := (graphH_adj_iff b1 u).mp h1.symm
  have h2' := (graphH_adj_iff b1 w).mp h2
  have h3' := (graphH_adj_iff b2 u).mp h3.symm
  have h4' := (graphH_adj_iff b2 w).mp h4
  have hne_lam : ∀ {b : HVert m}, hColor b = true → b ≠ .coreLam →
      (u ∈ hNbrs b ∧ w ∈ hNbrs b) → (u ∈ hNbrs (.coreLam : HVert m) ∧ w ∈ hNbrs (.coreLam : HVert m)) →
      False := by
    rintro b hb hnl ⟨bu, bw⟩ ⟨lu, lw⟩
    simp only [hNbrs, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at lu lw
    cases b <;> simp only [hColor, reduceCtorEq] at hb
    · exact hnl rfl
    all_goals
      simp only [hNbrs, Finset.mem_insert, Finset.mem_singleton] at bu bw
      rcases bu with rfl | rfl <;> rcases bw with rfl | rfl <;>
        first
        | exact huw rfl
        | (rcases lu with lu | ⟨_, lu⟩ <;> rcases lw with lw | ⟨_, lw⟩ <;>
            simp only [reduceCtorEq] at lu lw)
  by_cases hl1 : b1 = .coreLam
  · by_cases hl2 : b2 = .coreLam
    · rw [hl1, hl2]
    · exact (hne_lam hb2 hl2 ⟨h3', h4'⟩ ⟨hl1 ▸ h1', hl1 ▸ h2'⟩).elim
  by_cases hl2 : b2 = .coreLam
  · exact (hne_lam hb1 hl1 ⟨h1', h2'⟩ ⟨hl2 ▸ h3', hl2 ▸ h4'⟩).elim
  cases b1 <;> simp only [hColor, reduceCtorEq] at hb1
  · exact (hl1 rfl).elim
  all_goals
    cases b2 <;> simp only [hColor, reduceCtorEq] at hb2
    · exact (hl2 rfl).elim
    all_goals
      simp only [hNbrs, Finset.mem_insert, Finset.mem_singleton] at h1' h2' h3' h4'
      rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
        rcases h3' with h3' | h3' <;> rcases h4' with h4' | h4' <;>
        first
          | exact (huw rfl).elim
          | rfl
          | (simp only [HVert.petalV.injEq, HVert.petalX.injEq, reduceCtorEq] at h3' h4' <;>
             (subst_vars; rfl))

private lemma h_no4 {m : ℕ} (a b c d : HVert m) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : (graphH m).Adj a b) (hbc : (graphH m).Adj b c)
    (hcd : (graphH m).Adj c d) (hda : (graphH m).Adj d a) : False := by
  cases hca : hColor a
  · exact hbd (h_common_unique hca hac hab hbc hda.symm hcd.symm)
  · have hcb : hColor b = false := by
      have := hColor_adj hab; cases h : hColor b <;> simp_all
    exact hac (h_common_unique hcb hbd hbc hcd hab.symm hda.symm).symm

private def hSubColor {m : ℕ} : HVert m → Bool
  | .coreU | .petalV _ => false
  | _ => true

private lemma h_no6 {m : ℕ} : IsHFree cycle6 (graphH m) := by
  have hflip : ∀ {u b w : HVert m}, hColor b = true → b ≠ .coreLam → u ≠ w →
      (graphH m).Adj u b → (graphH m).Adj b w → hSubColor u ≠ hSubColor w := by
    intro u b w hb hnl huw h1 h2
    have h1' := (graphH_adj_iff b u).mp h1.symm
    have h2' := (graphH_adj_iff b w).mp h2
    cases b <;> simp only [hColor, reduceCtorEq] at hb
    · exact (hnl rfl).elim
    all_goals
      simp only [hNbrs, Finset.mem_insert, Finset.mem_singleton] at h1' h2'
      rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
        first | exact (huw rfl).elim | simp [hSubColor]
  have hlam : ∀ {u w v b1 b2 : HVert m}, hColor b1 = true → hColor b2 = true →
      b1 ≠ .coreLam → b2 ≠ .coreLam → u ≠ w → u ≠ v → w ≠ v →
      (graphH m).Adj u .coreLam → (graphH m).Adj .coreLam w →
      (graphH m).Adj w b1 → (graphH m).Adj b1 v →
      (graphH m).Adj v b2 → (graphH m).Adj b2 u → False := by
    intro u w v b1 b2 hb1 hb2 h1l h2l huw huv hwv gu gw g1 g2 g3 g4
    have f1 := hflip hb1 h1l hwv g1 g2
    have f2 := hflip hb2 h2l huv.symm g3 g4
    have heq : hSubColor u = hSubColor w := (bool_ne_ne f1 f2).symm
    have gu' := (graphH_adj_iff .coreLam u).mp gu.symm
    have gw' := (graphH_adj_iff .coreLam w).mp gw
    simp only [hNbrs, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at gu' gw'
    rcases gu' with rfl | ⟨i, rfl⟩ <;> rcases gw' with rfl | ⟨j, rfl⟩
    · exact huw rfl
    · simp [hSubColor] at heq
    · simp [hSubColor] at heq
    · have hij : i ≠ j := fun h => huw (by subst h; rfl)
      have hb2_mem := (graphH_adj_iff (.petalX i) b2).mp g4.symm
      simp only [hNbrs, Finset.mem_insert, Finset.mem_singleton] at hb2_mem
      have hb2_eq : b2 = .petalC i := hb2_mem.resolve_right h2l
      subst hb2_eq
      have hv_mem := (graphH_adj_iff (.petalC i) v).mp g3.symm
      simp only [hNbrs, Finset.mem_insert, Finset.mem_singleton] at hv_mem
      have hv_eq : v = .petalV i := hv_mem.resolve_right huv.symm
      subst hv_eq
      have hb1_mem := (graphH_adj_iff (.petalX j) b1).mp g1
      simp only [hNbrs, Finset.mem_insert, Finset.mem_singleton] at hb1_mem
      have hb1_eq : b1 = .petalC j := hb1_mem.resolve_right h1l
      subst hb1_eq
      have hg2 := (graphH_adj_iff (.petalC j) (.petalV i)).mp g2
      simp only [hNbrs, Finset.mem_insert, Finset.mem_singleton, HVert.petalV.injEq,
        reduceCtorEq, or_false] at hg2
      exact hij hg2
  have aux : ∀ a0 b1 a2 b3 a4 b5 : HVert m,
      [a0, b1, a2, b3, a4, b5].Nodup →
      hColor b1 = true → hColor b3 = true → hColor b5 = true →
      (graphH m).Adj a0 b1 → (graphH m).Adj b1 a2 →
      (graphH m).Adj a2 b3 → (graphH m).Adj b3 a4 →
      (graphH m).Adj a4 b5 → (graphH m).Adj b5 a0 → False := by
    intro a0 b1 a2 b3 a4 b5 hnd hb1 hb3 hb5 e01 e12 e23 e34 e45 e50
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have ha02 : a0 ≠ a2 := hnd.1.2.1
    have ha24 : a2 ≠ a4 := hnd.2.2.1.2.1
    have ha40 : a4 ≠ a0 := Ne.symm hnd.1.2.2.2.1
    have hb13 : b1 ≠ b3 := hnd.2.1.2.1
    have hb15 : b1 ≠ b5 := hnd.2.1.2.2.2
    have hb35 : b3 ≠ b5 := hnd.2.2.2.1.2
    by_cases h1 : b1 = .coreLam
    · subst h1
      exact hlam hb3 hb5 hb13.symm hb15.symm
        ha02 ha40.symm ha24 e01 e12 e23 e34 e45 e50
    by_cases h3 : b3 = .coreLam
    · subst h3
      exact hlam hb5 hb1 hb35.symm hb13
        ha24 ha02.symm ha40 e23 e34 e45 e50 e01 e12
    by_cases h5 : b5 = .coreLam
    · subst h5
      exact hlam hb1 hb3 hb15 hb35
        ha40 ha24.symm ha02 e45 e50 e01 e12 e23 e34
    exact hflip hb5 h5 ha40 e45 e50
      (bool_ne_ne (hflip hb1 h1 ha02 e01 e12) (hflip hb3 h3 ha24 e23 e34)).symm
  refine ⟨fun f => ?_⟩
  rcases six_cycle_of_copy f with ⟨v0, v1, v2, v3, v4, v5, hnd, e01, e12, e23, e34, e45, e50⟩
  have flip : ∀ {x y}, (graphH m).Adj x y → hColor x = false → hColor y = true :=
    fun h hx => bool_flip_f (hColor_adj h) hx
  have flip' : ∀ {x y}, (graphH m).Adj x y → hColor x = true → hColor y = false :=
    fun h hx => bool_flip_t (hColor_adj h) hx
  cases h0 : hColor v0
  · have h1 := flip e01 h0; have h2 := flip' e12 h1; have h3 := flip e23 h2
    have h4 := flip' e34 h3; have h5 := flip e45 h4
    exact aux v0 v1 v2 v3 v4 v5 hnd h1 h3 h5 e01 e12 e23 e34 e45 e50
  · have h1 := flip' e01 h0; have h2 := flip e12 h1; have h3 := flip' e23 h2
    have h4 := flip e34 h3
    exact aux v1 v2 v3 v4 v5 v0 (nodup_rot1 hnd) h2 h4 h0 e12 e23 e34 e45 e50 e01

private def hVertEquiv (m : ℕ) : Fin 6 ⊕ (Fin 5 × Fin m) ≃ HVert m where
  toFun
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
    rintro (i | ⟨i, j⟩) <;> fin_cases i <;> rfl
  right_inv := by
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

theorem graphH_props (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (HVert m) = 6 + 5 * m ∧
    (graphH m).edgeSet.ncard = 5 + 7 * m ∧
    IsBipartite (graphH m) ∧
    IsTwoConnected (graphH m) ∧
    GirthEq (graphH m) 8 := by
  have hcard : Fintype.card (HVert m) = 6 + 5 * m := by
    rw [← Fintype.card_congr (hVertEquiv m)]
    simp
  have hedges : (graphH m).edgeSet.ncard = 5 + 7 * m := by
    classical
    have h2 := edgeSet_ncard_eq_half_sum_deg (graphH m)
    have hsum : ∑ v : HVert m, (graphH m).degree v = 10 + 14 * m := by
      calc
        ∑ v : HVert m, (graphH m).degree v = ∑ v : HVert m, hDeg m v :=
          Finset.sum_congr rfl fun v _ => by
            rw [degree_eq_card_nbrs (graphH m) v _ (graphH_adj_iff v), hNbrs_card]
        _ = ∑ x, hDeg m (hVertEquiv m x) := (Fintype.sum_equiv (hVertEquiv m) _ _ fun _ => rfl).symm
        _ = 10 + 14 * m := by
            rw [Fintype.sum_sum_type, Fin.sum_univ_six, Fintype.sum_prod_type, Fin.sum_univ_five]
            simp [hVertEquiv, hDeg]
            ring
    omega
  have hbip : IsBipartite (graphH m) := ⟨hColor, fun _ _ => hColor_adj⟩
  have h2c : IsTwoConnected (graphH m) := by
    refine isTwoConnected_of_anchor (by omega) fun v => ?_
    let r : HVert m := if v = .coreY then .coreZ else .coreY
    have hr : r ≠ v := by
      dsimp [r]; split_ifs with h
      · simp [h]
      · exact Ne.symm h
    have hcopy : ∀ (i : Fin m) (x : SubdivVert 2) (hx : embS2InH i x ≠ v),
        ((graphH m).induce { u | u ≠ v }).Reachable ⟨embS2InH i x, hx⟩ ⟨r, hr⟩ := by
      intro i x hx
      have hrm : ∃ xr : SubdivVert 2, embS2InH i xr = r := by
        dsimp [r]; split_ifs
        · exact ⟨Sum.inl 1, rfl⟩
        · exact ⟨Sum.inl 0, rfl⟩
      rcases hrm with ⟨xr, hxr⟩
      have hxr' : (copyS2InH i) xr ≠ v := by change embS2InH i xr ≠ v; rw [hxr]; exact hr
      have hrc := twoConnected_copy_reach (copyS2InH i) (s_del_connected (by omega))
        (s_connected (by omega)) (a := x) (b := xr) hx hxr'
      exact hrc.trans (by
        have heq : (⟨(copyS2InH i) xr, hxr'⟩ : { u | u ≠ v }) = ⟨r, hr⟩ := Subtype.ext hxr
        rw [heq])
    let i0 : Fin m := ⟨0, by omega⟩
    refine ⟨r, hr, fun u hu => ?_⟩
    cases u with
    | coreY => exact hcopy i0 (Sum.inl 0) hu
    | coreZ => exact hcopy i0 (Sum.inl 1) hu
    | coreU => exact hcopy i0 (Sum.inr (Sum.inl 0)) hu
    | coreMidY => exact hcopy i0 (Sum.inr (Sum.inr (0, 0))) hu
    | coreMidZ => exact hcopy i0 (Sum.inr (Sum.inr (1, 0))) hu
    | coreLam => exact hcopy i0 (Sum.inr (Sum.inr (2, 0))) hu
    | petalX i => exact hcopy i (Sum.inl 2) hu
    | petalV i => exact hcopy i (Sum.inr (Sum.inl 1)) hu
    | petalMidY i => exact hcopy i (Sum.inr (Sum.inr (0, 1))) hu
    | petalMidZ i => exact hcopy i (Sum.inr (Sum.inr (1, 1))) hu
    | petalC i => exact hcopy i (Sum.inr (Sum.inr (2, 1))) hu
  have hgirth : GirthEq (graphH m) 8 :=
    ⟨girthAtLeast_eight_of_bipartite hbip h_no4 h_no6,
      exists_cycle8_of_copy (copyS2InH ⟨0, by omega⟩) (s_exists_cycle8 (by omega))⟩
  exact ⟨hcard, hedges, hbip, h2c, hgirth⟩

/-! ## Section 3: Self-contained girth-8 extraction and `ex(n, C_6) = O(n^{4/3})` -/

private lemma exists_bipartite_half {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsBipartite H ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  let cut : (V → Bool) → SimpleGraph V := fun c => {
    Adj := fun u v => G.Adj u v ∧ c u ≠ c v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩
  }
  have hsum : 2 * ∑ c : V → Bool, (cut c).edgeSet.ncard =
      Fintype.card (V → Bool) * G.edgeSet.ncard := by
    have h2 : 2 * ∑ c : V → Bool, (2 * (cut c).edgeSet.ncard) =
        Fintype.card (V → Bool) * (2 * G.edgeSet.ncard) := by
      simp_rw [← ord_card_eq_twice_edges, Finset.card_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc
        ∑ p : V × V, 2 * ∑ c : V → Bool, (if G.Adj p.1 p.2 ∧ c p.1 ≠ c p.2 then 1 else 0)
            = ∑ p : V × V, (if G.Adj p.1 p.2 then Fintype.card (V → Bool) else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : G.Adj p.1 p.2
              · simp only [hp, true_and, ↓reduceIte, ← Finset.card_filter]
                exact card_ne_bool hp.ne
              · simp [hp]
        _ = Fintype.card (V → Bool) * ∑ p : V × V, (if G.Adj p.1 p.2 then 1 else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [← Finset.mul_sum] at h2
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by linarith)
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun c => (cut c).edgeSet.ncard) hne with ⟨c, _, hc⟩
  refine ⟨cut c, fun _ _ h => h.1, ⟨c, fun _ _ h => h.2⟩, ?_⟩
  have hle : ∑ c' : V → Bool, (cut c').edgeSet.ncard ≤
      Fintype.card (V → Bool) * (cut c).edgeSet.ncard := by
    calc
      ∑ c' : V → Bool, (cut c').edgeSet.ncard
          ≤ ∑ _c' : V → Bool, (cut c).edgeSet.ncard := Finset.sum_le_sum fun c' h' => hc c' h'
      _ = Fintype.card (V → Bool) * (cut c).edgeSet.ncard := by simp
  have hpos : 0 < Fintype.card (V → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  nlinarith

private lemma c4_remove_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hno6 : IsHFree cycle6 G)
    {x1 x2 y1 y2 : V} (hx : x1 ≠ x2) (hy : y1 ≠ y2)
    (e11 : G.Adj x1 y1) (e12 : G.Adj x1 y2) (e21 : G.Adj x2 y1) (e22 : G.Adj x2 y2)
    (hmaxX : ∀ x : V, G.Adj x y1 → G.Adj x y2 → x = x1 ∨ x = x2) :
    ∃ G' T : SimpleGraph V, G' ≤ G ∧ T ≤ G ∧
      (∀ u v, ¬ (G'.Adj u v ∧ T.Adj u v)) ∧
      G'.edgeSet.ncard < G.edgeSet.ncard ∧
      G.edgeSet.ncard ≤ G'.edgeSet.ncard + 2 * T.edgeSet.ncard ∧
      (∀ H' : SimpleGraph V, H' ≤ G' →
        (∀ a b c d : V, a ≠ c → b ≠ d →
          H'.Adj a b → H'.Adj b c → H'.Adj c d → H'.Adj d a → False) →
        ∀ a b c d : V, a ≠ c → b ≠ d →
          (H' ⊔ T).Adj a b → (H' ⊔ T).Adj b c → (H' ⊔ T).Adj c d → (H' ⊔ T).Adj d a → False) := by
  classical
  let Y : Finset V := Finset.univ.filter (fun y => G.Adj x1 y ∧ G.Adj x2 y)
  have hy1Y : y1 ∈ Y := by simp [Y, e11, e21]
  have hy2Y : y2 ∈ Y := by simp [Y, e12, e22]
  have hYcard : 2 ≤ Y.card := by
    have : ({y1, y2} : Finset V) ⊆ Y := by intro y h; simp at h; rcases h with rfl | rfl <;> assumption
    simpa [Finset.card_pair hy] using Finset.card_le_card this
  have hcx : col x2 = col x1 := (bool_ne_ne (hcol x1 y1 e11) (hcol x2 y1 e21).symm).symm
  have hcxy : col x1 ≠ col y1 := hcol x1 y1 e11
  have hcY : ∀ y ∈ Y, col y = col y1 := fun y hyY =>
    (bool_ne_ne (hcol x1 y1 e11).symm (hcol x1 y (Finset.mem_filter.mp hyY).2.1)).symm
  have hYadj : ∀ y ∈ Y, G.Adj x1 y ∧ G.Adj x2 y := fun y hyY => (Finset.mem_filter.mp hyY).2
  have hxnotY : ∀ x, (x = x1 ∨ x = x2) → x ∉ Y := by
    intro x hxx hxy
    have c1 := hcY x hxy
    rcases hxx with rfl | rfl
    · exact hcxy c1
    · exact hcxy (hcx.symm.trans c1)
  let inM : V → V → Prop := fun u v =>
    ((u = x1 ∨ u = x2) ∧ v ∈ Y) ∨ ((v = x1 ∨ v = x2) ∧ u ∈ Y)
  let inT : V → V → Prop := fun u v =>
    (u = x1 ∧ v ∈ Y) ∨ (v = x1 ∧ u ∈ Y) ∨ (u = x2 ∧ v = y1) ∨ (v = x2 ∧ u = y1)
  have hMG : ∀ u v, inM u v → G.Adj u v := by
    rintro u v (⟨rfl | rfl, hv⟩ | ⟨rfl | rfl, hu⟩)
    · exact (hYadj v hv).1
    · exact (hYadj v hv).2
    · exact (hYadj u hu).1.symm
    · exact (hYadj u hu).2.symm
  have hTM : ∀ u v, inT u v → inM u v := by
    rintro u v (⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨Or.inl rfl, hv⟩
    · exact Or.inr ⟨Or.inl rfl, hu⟩
    · exact Or.inl ⟨Or.inr rfl, hy1Y⟩
    · exact Or.inr ⟨Or.inr rfl, hy1Y⟩
  let G' : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ ¬ inM u v
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 (by rcases hm with h' | h' <;> tauto)⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩
  }
  let T : SimpleGraph V := {
    Adj := inT
    symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ (hMG _ _ (hTM _ _ h))⟩
  }
  have hMcard : (Finset.univ.filter (fun p : V × V => inM p.1 p.2)).card = 4 * Y.card := by
    let P1 := ({x1, x2} : Finset V) ×ˢ Y
    let P2 := Y ×ˢ ({x1, x2} : Finset V)
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [P1, P2, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      exact hxnotY u h1.1 h2.1
    have heq : Finset.univ.filter (fun p : V × V => inM p.1 p.2) = P1 ∪ P2 := by
      ext ⟨u, v⟩
      simp only [P1, P2, inM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_pair hx]
    ring
  have hTcard : 2 * T.edgeSet.ncard = 2 * (Y.card + 1) := by
    rw [← ord_card_eq_twice_edges T]
    let S1 : Finset (V × V) := Y.image (fun y => (x1, y))
    let S2 : Finset (V × V) := Y.image (fun y => (y, x1))
    let S3 : Finset (V × V) := {(x2, y1), (y1, x2)}
    have heq : Finset.univ.filter (fun p : V × V => T.Adj p.1 p.2) = (S1 ∪ S2) ∪ S3 := by
      ext ⟨u, v⟩
      simp only [T, inT, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨v, hv, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨u, hu, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · rintro ((⟨y, hyY, rfl, rfl⟩ | ⟨y, hyY, rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, hyY⟩
        · exact Or.inr (Or.inl ⟨rfl, hyY⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [S1, S2, Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨y, hyY, rfl, _⟩
      exact hxnotY _ (Or.inl rfl) hyY
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨y, hyY, rfl, rfl⟩ | ⟨y, hyY, rfl, rfl⟩ <;>
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hx h3
      · subst h3; exact hxnotY _ (Or.inl rfl) hy1Y
      · subst h4; exact hxnotY _ (Or.inl rfl) hy1Y
      · exact hx h4
    have hS1 : S1.card = Y.card := Finset.card_image_of_injective Y (fun _ _ h => by cases h; rfl)
    have hS2 : S2.card = Y.card := Finset.card_image_of_injective Y (fun _ _ h => by cases h; rfl)
    have hS3 : S3.card = 2 := Finset.card_pair (fun h => by
      cases h; exact hxnotY x2 (Or.inr rfl) hy1Y)
    rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hS1, hS2, hS3]
    ring
  have hsplit : 2 * G.edgeSet.ncard = 2 * G'.edgeSet.ncard + 4 * Y.card := by
    rw [← ord_card_eq_twice_edges G, ← ord_card_eq_twice_edges G', ← hMcard]
    let A := Finset.univ.filter (fun p : V × V => G'.Adj p.1 p.2)
    let B := Finset.univ.filter (fun p : V × V => inM p.1 p.2)
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p h1 h2; simp [A, B, G'] at h1 h2; exact h1.2 h2
    have hu : A ∪ B = Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := by
      ext p; simp only [A, B, G', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | h); exact h; exact hMG _ _ h
      · intro h; by_cases hm : inM p.1 p.2; exact Or.inr hm; exact Or.inl ⟨h, hm⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  refine ⟨G', T, fun _ _ h => h.1, fun _ _ h => hMG _ _ (hTM _ _ h),
    fun _ _ ⟨h1, h2⟩ => h1.2 (hTM _ _ h2), by omega, by omega, ?_⟩
  intro H' hH'G' hH'no4
  have hT_c4 : ∀ u0 u1 u2 u3 : V, u0 ≠ u2 → u1 ≠ u3 →
      (u0 = x1 ∨ u0 = x2) → u1 ∈ Y →
      (H' ⊔ T).Adj u0 u1 → (H' ⊔ T).Adj u1 u2 → (H' ⊔ T).Adj u2 u3 → (H' ⊔ T).Adj u3 u0 → False := by
    intro u0 u1 u2 u3 h02 h13 hu0 hu1 f01 f12 f23 f30
    have toG : ∀ {a b}, (H' ⊔ T).Adj a b → G.Adj a b := fun h => by
      rcases h with h | h
      · exact (hH'G' h).1
      · exact hMG _ _ (hTM _ _ h)
    have g01 := toG f01; have g12 := toG f12; have g23 := toG f23; have g30 := toG f30
    have hcu0 : col u0 = col x1 := by rcases hu0 with rfl | rfl; rfl; exact hcx
    have hcu1 : col u1 = col y1 := hcY u1 hu1
    have hcu2 : col u2 = col x1 := (bool_ne_ne hcxy (hcu1 ▸ hcol u1 u2 g12)).symm
    have hcu3 : col u3 = col y1 := (bool_ne_ne hcxy.symm (hcu0 ▸ hcol u0 u3 g30.symm)).symm
    by_cases hu2 : u2 = x1 ∨ u2 = x2
    · have hu3Y : u3 ∈ Y := by
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hu0 with rfl | rfl <;> rcases hu2 with rfl | rfl
        · exact (h02 rfl).elim
        · exact ⟨g30.symm, g23⟩
        · exact ⟨g23, g30.symm⟩
        · exact (h02 rfl).elim
      have onlyT : ∀ {a b}, (a = x1 ∨ a = x2) → b ∈ Y → (H' ⊔ T).Adj a b → T.Adj a b :=
        fun ha hb hab => hab.resolve_left fun h => (hH'G' h).2 (Or.inl ⟨ha, hb⟩)
      have t_x2_y : ∀ {y}, y ∈ Y → T.Adj x2 y → y = y1 := by
        intro y _ hty
        rcases hty with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact (hx h.symm).elim
        · exact (hxnotY x2 (Or.inr rfl) h).elim
        · exact h
        · exact (hxnotY x2 (Or.inr rfl) (h ▸ hy1Y)).elim
      rcases hu0 with rfl | rfl
      · rcases hu2 with rfl | rfl
        · exact h02 rfl
        · exact h13 ((t_x2_y hu1 (onlyT (Or.inr rfl) hu1 f12.symm)).trans
            (t_x2_y hu3Y (onlyT (Or.inr rfl) hu3Y f23)).symm)
      · exact h13 ((t_x2_y hu1 (onlyT (Or.inr rfl) hu1 f01)).trans
          (t_x2_y hu3Y (onlyT (Or.inr rfl) hu3Y f30.symm)).symm)
    · let x' : V := if u0 = x1 then x2 else x1
      have hx'm : x' = x1 ∨ x' = x2 := by dsimp [x']; split_ifs <;> simp
      have hcx' : col x' = col x1 := by
        rcases hx'm with h | h
        · rw [h]
        · rw [h]; exact hcx
      have hu0x' : u0 ≠ x' := by dsimp [x']; rcases hu0 with rfl | rfl <;> simp [hx, hx.symm]
      have hu2x' : u2 ≠ x' := fun h => hu2 (h ▸ hx'm)
      have hx'Y : ∀ y ∈ Y, G.Adj x' y := fun y hyY => by
        rcases hx'm with h | h
        · rw [h]; exact (hYadj y hyY).1
        · rw [h]; exact (hYadj y hyY).2
      have hu0Y : ∀ y ∈ Y, G.Adj u0 y := fun y hyY => by
        rcases hu0 with rfl | rfl
        · exact (hYadj y hyY).1
        · exact (hYadj y hyY).2
      by_cases hu3 : u3 ∈ Y
      · by_cases hY3 : 3 ≤ Y.card
        · have hsub : 0 < (Y \ {u1, u3}).card := by
            have h1 := Finset.card_sdiff_add_card_inter Y {u1, u3}
            have h2 : (Y ∩ {u1, u3}).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_pair h13).le
            omega
          rcases Finset.card_pos.mp hsub with ⟨ys, hys⟩
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hys
          exact not_six_of_isHFree hno6 u0 u1 u2 u3 x' ys
            (nodup_six_of_bipartite col hcxy hcu0 hcu2 hcx' hcu1 hcu3 (hcY ys hys.1)
              h02 hu0x' hu2x' h13 (Ne.symm hys.2.1) (Ne.symm hys.2.2))
            g01 g12 g23 (hx'Y u3 hu3).symm (hx'Y ys hys.1) (hu0Y ys hys.1).symm
        · have hYeq : Y = {y1, y2} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro y hyY; simp at hyY; rcases hyY with rfl | rfl <;> assumption
            · rw [Finset.card_pair hy]; omega
          have h1m : u1 = y1 ∨ u1 = y2 := by simpa [hYeq] using hu1
          have h3m : u3 = y1 ∨ u3 = y2 := by simpa [hYeq] using hu3
          rcases h1m with rfl | rfl <;> rcases h3m with rfl | rfl
          · exact h13 rfl
          · exact hu2 (hmaxX u2 g12.symm g23)
          · exact hu2 (hmaxX u2 g23 g12.symm)
          · exact h13 rfl
      · have hsub : 0 < (Y.erase u1).card := by rw [Finset.card_erase_of_mem hu1]; omega
        rcases Finset.card_pos.mp hsub with ⟨ys, hys⟩
        rw [Finset.mem_erase] at hys
        have hys3 : u3 ≠ ys := fun h => hu3 (h ▸ hys.2)
        exact not_six_of_isHFree hno6 u0 u3 u2 u1 x' ys
          (nodup_six_of_bipartite col hcxy hcu0 hcu2 hcx' hcu3 hcu1 (hcY ys hys.2)
            h02 hu0x' hu2x' h13.symm hys3 hys.1.symm)
          g30.symm g23.symm g12.symm (hx'Y u1 hu1).symm (hx'Y ys hys.2) (hu0Y ys hys.2).symm
  have hT_edge : ∀ a b c d : V, a ≠ c → b ≠ d → T.Adj a b →
      (H' ⊔ T).Adj a b → (H' ⊔ T).Adj b c → (H' ⊔ T).Adj c d → (H' ⊔ T).Adj d a → False := by
    intro a b c d hac hbd hab f01 f12 f23 f30
    rcases hTM a b hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hT_c4 a b c d hac hbd ha hb f01 f12 f23 f30
    · exact hT_c4 b a d c hbd hac hb ha f01.symm f30.symm f23.symm f12.symm
  intro a b c d hac hbd f01 f12 f23 f30
  by_cases t01 : T.Adj a b
  · exact hT_edge a b c d hac hbd t01 f01 f12 f23 f30
  by_cases t12 : T.Adj b c
  · exact hT_edge b c d a hbd hac.symm t12 f12 f23 f30 f01
  by_cases t23 : T.Adj c d
  · exact hT_edge c d a b hac.symm hbd.symm t23 f23 f30 f01 f12
  by_cases t30 : T.Adj d a
  · exact hT_edge d a b c hbd.symm hac t30 f30 f01 f12 f23
  exact hH'no4 a b c d hac hbd (f01.resolve_right t01) (f12.resolve_right t12)
    (f23.resolve_right t23) (f30.resolve_right t30)

private lemma exists_c4free_half {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hno6 : IsHFree cycle6 G) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ a b c d : V, a ≠ c → b ≠ d →
        H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → False) ∧
      G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  have aux : ∀ n : ℕ, ∀ G : SimpleGraph V, G.edgeSet.ncard = n →
      (∀ u v, G.Adj u v → col u ≠ col v) → IsHFree cycle6 G →
      ∃ H : SimpleGraph V, H ≤ G ∧
        (∀ a b c d : V, a ≠ c → b ≠ d →
          H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → False) ∧
        G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro G hn hcolG hno6G
      by_cases hc4 : ∃ a1 b1 a2 b2 : V, a1 ≠ a2 ∧ b1 ≠ b2 ∧
          G.Adj a1 b1 ∧ G.Adj b1 a2 ∧ G.Adj a2 b2 ∧ G.Adj b2 a1
      · rcases hc4 with ⟨a1, b1, a2, b2, ha, hb, e1, e2, e3, e4⟩
        let A' := Finset.univ.filter (fun a => G.Adj a b1 ∧ G.Adj a b2)
        let B' := Finset.univ.filter (fun b => G.Adj a1 b ∧ G.Adj a2 b)
        have ha1A : a1 ∈ A' := by simp [A', e1, e4.symm]
        have ha2A : a2 ∈ A' := by simp [A', e2.symm, e3]
        have hb1B : b1 ∈ B' := by simp [B', e1, e2.symm]
        have hb2B : b2 ∈ B' := by simp [B', e4.symm, e3]
        have hsmall : A'.card ≤ 2 ∨ B'.card ≤ 2 := by
          by_contra hbig
          push Not at hbig
          have hApos : 0 < (A' \ {a1, a2}).card := by
            have := Finset.card_sdiff_add_card_inter A' {a1, a2}
            have : (A' ∩ {a1, a2}).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_pair ha).le
            omega
          have hBpos : 0 < (B' \ {b1, b2}).card := by
            have := Finset.card_sdiff_add_card_inter B' {b1, b2}
            have : (B' ∩ {b1, b2}).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_pair hb).le
            omega
          rcases Finset.card_pos.mp hApos with ⟨a3, ha3⟩
          rcases Finset.card_pos.mp hBpos with ⟨b3, hb3⟩
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
            A', B', Finset.mem_filter, Finset.mem_univ, true_and] at ha3 hb3
          have hca2 : col a2 = col a1 := (bool_ne_ne (hcolG a1 b1 e1) (hcolG b1 a2 e2)).symm
          have hca3 : col a3 = col a1 :=
            (bool_ne_ne (hcolG a1 b1 e1) (hcolG a3 b1 ha3.1.1).symm).symm
          have hcb2 : col b2 = col b1 :=
            (bool_ne_ne (hcolG a1 b1 e1).symm (hcolG b2 a1 e4).symm).symm
          have hcb3 : col b3 = col b1 :=
            (bool_ne_ne (hcolG a1 b1 e1).symm (hcolG a1 b3 hb3.1.1)).symm
          exact not_six_of_isHFree hno6G a1 b3 a2 b1 a3 b2
            (nodup_six_of_bipartite col (hcolG a1 b1 e1) rfl hca2 hca3 hcb3 rfl hcb2
              ha (Ne.symm ha3.2.1) (Ne.symm ha3.2.2) hb3.2.1 hb3.2.2 hb)
            hb3.1.1 hb3.1.2.symm e2.symm ha3.1.1.symm ha3.1.2 e4
        have finish : ∀ G' T : SimpleGraph V, G' ≤ G → T ≤ G →
            (∀ u v, ¬ (G'.Adj u v ∧ T.Adj u v)) →
            G'.edgeSet.ncard < G.edgeSet.ncard →
            G.edgeSet.ncard ≤ G'.edgeSet.ncard + 2 * T.edgeSet.ncard →
            (∀ H' : SimpleGraph V, H' ≤ G' →
              (∀ a b c d : V, a ≠ c → b ≠ d →
                H'.Adj a b → H'.Adj b c → H'.Adj c d → H'.Adj d a → False) →
              ∀ a b c d : V, a ≠ c → b ≠ d →
                (H' ⊔ T).Adj a b → (H' ⊔ T).Adj b c → (H' ⊔ T).Adj c d → (H' ⊔ T).Adj d a →
                False) →
            ∃ H : SimpleGraph V, H ≤ G ∧
              (∀ a b c d : V, a ≠ c → b ≠ d →
                H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → False) ∧
              G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
          intro G' T hG' hT hdisj hlt hge hnoc4
          rcases ih G'.edgeSet.ncard (hn ▸ hlt) G' rfl
            (fun u v h => hcolG u v (hG' h)) (isHFree_mono hG' hno6G) with
            ⟨H', hH'G', hH'no4, hH'e⟩
          have hsum : (H' ⊔ T).edgeSet.ncard = H'.edgeSet.ncard + T.edgeSet.ncard := by
            have h2 : 2 * (H' ⊔ T).edgeSet.ncard = 2 * H'.edgeSet.ncard + 2 * T.edgeSet.ncard := by
              rw [← ord_card_eq_twice_edges, ← ord_card_eq_twice_edges, ← ord_card_eq_twice_edges]
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext p; simp
              · rw [Finset.disjoint_left]; intro p h1 h2
                simp at h1 h2; exact hdisj p.1 p.2 ⟨hH'G' h1, h2⟩
            omega
          exact ⟨H' ⊔ T, sup_le (hH'G'.trans hG') hT, hnoc4 H' hH'G' hH'no4, by omega⟩
        rcases hsmall with hA2 | hB2
        · have hmaxA : ∀ x : V, G.Adj x b1 → G.Adj x b2 → x = a1 ∨ x = a2 := by
            intro x hx1 hx2
            have hAeq : A' = {a1, a2} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro a ha'; simp at ha'; rcases ha' with rfl | rfl <;> assumption
              · rw [Finset.card_pair ha]; omega
            have hxm : x ∈ A' := by simp [A', hx1, hx2]
            simpa [hAeq] using hxm
          rcases c4_remove_step G col hcolG hno6G ha hb e1 e4.symm e2.symm e3 hmaxA with
            ⟨G', T, h1, h2, h3, h4, h5, h6⟩
          exact finish G' T h1 h2 h3 h4 h5 h6
        · have hmaxB : ∀ y : V, G.Adj y a1 → G.Adj y a2 → y = b1 ∨ y = b2 := by
            intro y hy1 hy2
            have hBeq : B' = {b1, b2} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro b hb'; simp at hb'; rcases hb' with rfl | rfl <;> assumption
              · rw [Finset.card_pair hb]; omega
            have hym : y ∈ B' := by simp [B', hy1.symm, hy2.symm]
            simpa [hBeq] using hym
          rcases c4_remove_step G col hcolG hno6G hb ha e1.symm e2 e4 e3.symm hmaxB with
            ⟨G', T, h1, h2, h3, h4, h5, h6⟩
          exact finish G' T h1 h2 h3 h4 h5 h6
      · push Not at hc4
        exact ⟨G, le_rfl, hc4, by omega⟩
  exact aux G.edgeSet.ncard G rfl hcol hno6

/-- Every finite `C_6`-free simple graph contains a bipartite subgraph of girth at least `8`
    retaining at least one quarter of its edges. -/
theorem girth8_of_C6_free {V : Type*} [Fintype V] (G : SimpleGraph V) (hfree : IsHFree cycle6 G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsBipartite H ∧ GirthAtLeast H 8 ∧
      G.edgeSet.ncard ≤ 4 * H.edgeSet.ncard := by
  rcases exists_bipartite_half G with ⟨G1, hG1, ⟨col, hcol⟩, he1⟩
  rcases exists_c4free_half G1 col hcol (isHFree_mono hG1 hfree) with ⟨H, hHG1, hno4, he2⟩
  refine ⟨H, hHG1.trans hG1, ⟨col, fun u v h => hcol u v (hHG1 h)⟩, ?_, by omega⟩
  exact girthAtLeast_eight_of_bipartite ⟨col, fun u v h => hcol u v (hHG1 h)⟩ hno4
    (isHFree_mono (hHG1.trans hG1) hfree)

private lemma exists_min_degree_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : Fintype.card V * d < G.edgeSet.ncard) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, d + 1 ≤ (S.filter (G.Adj v)).card := by
  have aux : ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      2 * S.card * d < ∑ v ∈ S, (S.filter (G.Adj v)).card →
      ∃ T : Finset V, T.Nonempty ∧ ∀ v ∈ T, d + 1 ≤ (T.filter (G.Adj v)).card := by
    intro k
    induction k with
    | zero =>
      intro S hS hgt
      rw [Finset.card_eq_zero.mp hS] at hgt
      simp at hgt
    | succ k ih =>
      intro S hS hgt
      by_cases hall : ∀ v ∈ S, d + 1 ≤ (S.filter (G.Adj v)).card
      · exact ⟨S, Finset.card_pos.mp (by omega), hall⟩
      · push Not at hall
        rcases hall with ⟨v, hvS, hvd⟩
        let S' := S.erase v
        have hS' : S'.card = k := by rw [Finset.card_erase_of_mem hvS, hS]; omega
        have hdrop : ∑ u ∈ S, (S.filter (G.Adj u)).card =
            (∑ u ∈ S', (S'.filter (G.Adj u)).card) + 2 * (S.filter (G.Adj v)).card := by
          rw [← Finset.add_sum_erase S (fun u => (S.filter (G.Adj u)).card) hvS]
          have hstep : ∀ u ∈ S', (S.filter (G.Adj u)).card =
              (S'.filter (G.Adj u)).card + (if G.Adj v u then 1 else 0) := by
            intro u _
            by_cases huv : G.Adj u v
            · have hmem : v ∈ S.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvS, huv⟩
              have heq : (S.filter (G.Adj u)).erase v = S'.filter (G.Adj u) := by
                ext x; simp [S', and_assoc]
              simp only [huv.symm, ↓reduceIte, ← heq, Finset.card_erase_add_one hmem]
            · have hnot : ¬ G.Adj v u := fun h => huv h.symm
              have heq : S.filter (G.Adj u) = S'.filter (G.Adj u) := by
                ext x
                simp only [S', Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hxS, hux⟩
                  exact ⟨⟨fun h => huv (h ▸ hux), hxS⟩, hux⟩
                · rintro ⟨⟨_, hxS⟩, hux⟩
                  exact ⟨hxS, hux⟩
              simp only [hnot, ↓reduceIte, add_zero, heq]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.card_filter]
          have hf : S'.filter (G.Adj v) = S.filter (G.Adj v) := by
            ext x
            simp only [S', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          rw [hf]; ring
        refine ih S' hS' ?_
        rw [hS] at hgt
        rw [hS']
        nlinarith
  refine aux (Fintype.card V) Finset.univ Finset.card_univ ?_
  have hord := ord_card_eq_twice_edges G
  have hsum : ∑ v : V, (Finset.univ.filter (G.Adj v)).card =
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card := by
    simp_rw [Finset.card_filter]
    exact (Fintype.sum_prod_type (fun p : V × V => if G.Adj p.1 p.2 then 1 else 0)).symm
  rw [hsum, hord, Finset.card_univ]
  linarith

/-- Upper bound `ex(n, C_6) = O(n^{4/3})` via girth-8 extraction and radius-3 tree counting. -/
theorem ex_C6_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n cycle6 : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  classical
  refine ⟨8, by norm_num, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have h0 : extremalNumber 0 cycle6 = 0 := by
      refine Nat.eq_zero_of_le_zero (csSup_le ?_ ?_)
      · exact ⟨0, ⊥, ⟨fun f => Fin.elim0 (f 0)⟩, by simp⟩
      · rintro m ⟨G, _, rfl⟩
        have : G.edgeSet = ∅ := Set.eq_empty_of_isEmpty _
        simp [this]
    simp [h0]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hbdd : BddAbove { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree cycle6 G ∧ G.edgeSet.ncard = m } := by
    refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro m ⟨G, _, rfl⟩
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact Finset.card_le_univ _
  have hne : { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree cycle6 G ∧ G.edgeSet.ncard = m }.Nonempty :=
    ⟨0, ⊥, ⟨fun f => f.toHom.map_rel' (show cycle6.Adj 0 1 from Or.inl rfl)⟩, by simp⟩
  have hmem : ∀ G : SimpleGraph (Fin n), IsHFree cycle6 G →
      (G.edgeSet.ncard : ℝ) ≤ 8 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    intro G hfree
    rcases girth8_of_C6_free G hfree with ⟨H, _, ⟨col, hcol⟩, hg8, hGe⟩
    by_cases hHe0 : H.edgeSet.ncard = 0
    · have : G.edgeSet.ncard = 0 := by omega
      rw [this, Nat.cast_zero]
      positivity
    let d := (H.edgeSet.ncard - 1) / n
    have hd_lt : Fintype.card (Fin n) * d < H.edgeSet.ncard := by
      rw [Fintype.card_fin]
      dsimp only [d]
      have := Nat.mul_div_le (H.edgeSet.ncard - 1) n
      omega
    have hd_le : H.edgeSet.ncard ≤ n * (d + 1) := by
      dsimp only [d]
      have := Nat.lt_mul_div_succ (H.edgeSet.ncard - 1) (by omega : 0 < n)
      omega
    rcases exists_min_degree_finset H d hd_lt with ⟨S, ⟨r, hrS⟩, hdeg⟩
    let L1 := S.filter (H.Adj r)
    let T3 := L1.sigma fun x =>
      ((S.filter (H.Adj x)).erase r).sigma fun y => (S.filter (H.Adj y)).erase x
    have hT3card : d ^ 3 ≤ T3.card := by
      simp only [T3, Finset.card_sigma]
      calc
        d ^ 3 = d * (d * d) := by ring
        _ ≤ L1.card * (d * d) := Nat.mul_le_mul_right _ (by
          have := hdeg r hrS; dsimp only [L1]; omega)
        _ = ∑ _x ∈ L1, d * d := by simp
        _ ≤ ∑ x ∈ L1, ∑ y ∈ (S.filter (H.Adj x)).erase r, ((S.filter (H.Adj y)).erase x).card := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
            calc
              d * d ≤ ((S.filter (H.Adj x)).erase r).card * d := by
                refine Nat.mul_le_mul_right _ ?_
                have h1 := hdeg x hxS
                have h2 := Finset.pred_card_le_card_erase (s := S.filter (H.Adj x)) (a := r)
                omega
              _ = ∑ _y ∈ (S.filter (H.Adj x)).erase r, d := by simp
              _ ≤ ∑ y ∈ (S.filter (H.Adj x)).erase r, ((S.filter (H.Adj y)).erase x).card := by
                refine Finset.sum_le_sum fun y hy => ?_
                have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1
                have h1 := hdeg y hyS
                have h2 := Finset.pred_card_le_card_erase (s := S.filter (H.Adj y)) (a := x)
                omega
    have hinj : Set.InjOn (fun t : (Σ _ : Fin n, Σ _ : Fin n, Fin n) => t.2.2) (T3 : Set _) := by
      rintro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 hz
      dsimp only at hz
      subst hz
      simp only [T3, L1, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_erase] at h1 h2
      rcases h1 with ⟨⟨_, hrx1⟩, ⟨hy1r, _, hx1y1⟩, ⟨hzx1, _, hy1z⟩⟩
      rcases h2 with ⟨⟨_, hrx2⟩, ⟨hy2r, _, hx2y2⟩, ⟨hzx2, _, hy2z⟩⟩
      have hx : x1 = x2 := by
        by_contra hne
        have hy : y1 ≠ y2 := fun hy =>
          not_four_of_girth8 hg8 hy1r.symm hne hrx1 hx1y1 (hy ▸ hx2y2.symm) hrx2.symm
        have hcx1 := hcol r x1 hrx1
        have hcx2 : col x2 = col x1 := (bool_ne_ne hcx1.symm (hcol r x2 hrx2)).symm
        have hcy1 : col y1 = col r := (bool_ne_ne hcx1 (hcol x1 y1 hx1y1)).symm
        have hcy2 : col y2 = col r := (bool_ne_ne (hcol r x2 hrx2) (hcol x2 y2 hx2y2)).symm
        have hcz : col z1 = col x1 := (bool_ne_ne hcx1.symm (hcy1 ▸ hcol y1 z1 hy1z)).symm
        exact not_six_of_girth8 hg8 r x1 y1 z1 y2 x2
          (nodup_six_of_bipartite col hcx1 rfl hcy1 hcy2 rfl hcz hcx2
            hy1r.symm hy2r.symm hy hzx1.symm hne hzx2)
          hrx1 hx1y1 hy1z hy2z.symm hx2y2.symm hrx2.symm
      subst hx
      have hy : y1 = y2 := by
        by_contra hne
        exact not_four_of_girth8 hg8 hzx1.symm hne hx1y1 hy1z hy2z.symm hx2y2.symm
      subst hy; rfl
    have hcube : d ^ 3 ≤ n := by
      have := Finset.card_image_of_injOn hinj
      have hle : (T3.image fun t => t.2.2).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      rw [this, Fintype.card_fin] at hle
      exact hT3card.trans hle
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hdR : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h := rpow_bound_of_pow_le (a := (d : ℝ)) (k := 3) (r := 1) hnR (by omega)
        (by rw [pow_one]; exact_mod_cast hcube)
      simpa using h
    have h1R : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn1R (by norm_num)
    have hpow : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add (by linarith)]
      norm_num
    have hGeR : (G.edgeSet.ncard : ℝ) ≤ 4 * (n : ℝ) * ((d : ℝ) + 1) := by
      have h1 : G.edgeSet.ncard ≤ 4 * n * (d + 1) := by
        calc G.edgeSet.ncard ≤ 4 * H.edgeSet.ncard := hGe
          _ ≤ 4 * (n * (d + 1)) := Nat.mul_le_mul_left 4 hd_le
          _ = 4 * n * (d + 1) := by ring
      exact_mod_cast h1
    nlinarith
  have hsup : ∃ G : SimpleGraph (Fin n), IsHFree cycle6 G ∧
      G.edgeSet.ncard = extremalNumber n cycle6 := Nat.sSup_mem hne hbdd
  rcases hsup with ⟨G, hfree, hG⟩
  rw [← hG]
  exact hmem G hfree

/-! ## Section 4: `K`-free orientation reduction and `ex(n, {C_6, K, H_m}) = O_m(n^{9/7})` -/

private def HasS3At {V : Type*} (G : SimpleGraph V) (B : Finset V) (u t : V) : Prop :=
  ∃ f : (oneSubdivK3 3).Copy G,
    f (Sum.inr (Sum.inl 0)) = u ∧ f (Sum.inr (Sum.inr (0, 0))) = t ∧ ∀ x, f x ∉ B

private lemma orient_reduce_K_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hK : IsHFree graphK G) :
    ∃ (H : SimpleGraph V) (col' : V → Bool), H ≤ G ∧
      (∀ u v, H.Adj u v → col' u ≠ col' v) ∧
      (∀ f : (oneSubdivK3 3).Copy H, col' (f (Sum.inr (Sum.inl 0))) ≠ false) ∧
      G.edgeSet.ncard ≤ 2 ^ 16 * H.edgeSet.ncard := by
  classical
  let fail : V → V → Prop := fun u t =>
    ∃ B : Finset V, B.card ≤ 13 ∧ u ∉ B ∧ t ∉ B ∧ ¬ HasS3At G B u t
  have hfail_dir : ∀ u t : V, G.Adj u t → fail u t ∨ fail t u := by
    intro u t hut
    by_contra hboth
    dsimp only [fail] at hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    rcases h1 ∅ (by simp) (by simp) (by simp) with ⟨f0, hf0u, hf0t, _⟩
    let B := ((Finset.univ.image f0).erase u).erase t
    have hcardS : Fintype.card (SubdivVert 3) = 15 := by simp
    have hu_mem : u ∈ Finset.univ.image f0 := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hf0u⟩
    have ht_mem : t ∈ (Finset.univ.image f0).erase u :=
      Finset.mem_erase.mpr ⟨hut.ne.symm, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hf0t⟩⟩
    have hBcard : B.card ≤ 13 := by
      have hle : (Finset.univ.image f0).card ≤ 15 :=
        Finset.card_image_le.trans (by simp [hcardS])
      rw [show B.card = ((Finset.univ.image f0).erase u).card - 1 from
        Finset.card_erase_of_mem ht_mem, Finset.card_erase_of_mem hu_mem]
      omega
    rcases h2 B hBcard (fun h => (Finset.mem_erase.mp h).1 rfl)
      (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl) with ⟨f1, hf1t, hf1u, hf1B⟩
    let g : KVert → V
      | .seam false => u
      | .seam true => t
      | .base false b => f0 (Sum.inl b)
      | .base true b => f1 (Sum.inl b)
      | .centre false c => f0 (Sum.inr (Sum.inl c.succ))
      | .centre true c => f1 (Sum.inr (Sum.inl c.succ))
      | .sub false p => f0 (Sum.inr (Sum.inr p.1))
      | .sub true p => f1 (Sum.inr (Sum.inr p.1))
    have hg0 : ∀ x, g (embS3InK false x) = f0 x := by
      rintro (b | c | p)
      · rfl
      · rcases c with ⟨_ | k, hk⟩; exact hf0u.symm; rfl
      · simp only [embS3InK]; split_ifs with hp
        · subst hp; exact hf0t.symm
        · rfl
    have hg1 : ∀ x, g (embS3InK true x) = f1 x := by
      rintro (b | c | p)
      · rfl
      · rcases c with ⟨_ | k, hk⟩; exact hf1t.symm; rfl
      · simp only [embS3InK]; split_ifs with hp
        · subst hp; exact hf1u.symm
        · rfl
    have hginj : Function.Injective g := by
      have hcross : ∀ x y : SubdivVert 3, f0 x = f1 y → embS3InK false x = embS3InK true y := by
        intro x y hxy
        have hnotB := hf1B y
        have hmem : f1 y ∈ Finset.univ.image f0 :=
          Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hxy⟩
        have hor : f1 y = t ∨ f1 y = u := by
          by_contra hnu; push Not at hnu
          exact hnotB (Finset.mem_erase.mpr ⟨hnu.1, Finset.mem_erase.mpr ⟨hnu.2, hmem⟩⟩)
        rcases hor with ht | hu
        · have hy : y = Sum.inr (Sum.inl 0) := f1.injective (ht.trans hf1t.symm)
          have hx : x = Sum.inr (Sum.inr (0, 0)) := f0.injective ((hxy.trans ht).trans hf0t.symm)
          subst hx; subst hy; rfl
        · have hy : y = Sum.inr (Sum.inr (0, 0)) := f1.injective (hu.trans hf1u.symm)
          have hx : x = Sum.inr (Sum.inl 0) := f0.injective ((hxy.trans hu).trans hf0u.symm)
          subst hx; subst hy; rfl
      intro a b hab
      have hcov : ∀ v : KVert, ∃ (s : Bool) (x : SubdivVert 3), embS3InK s x = v := fun v => by
        cases hs : kSide v with
        | none => exact ⟨false, pullK false v, emb_pullK (Or.inl hs)⟩
        | some s => exact ⟨s, pullK s v, emb_pullK (Or.inr hs)⟩
      rcases hcov a with ⟨sa, xa, rfl⟩
      rcases hcov b with ⟨sb, xb, rfl⟩
      cases sa <;> cases sb
      · rw [hg0, hg0] at hab; rw [f0.injective hab]
      · rw [hg0, hg1] at hab; exact hcross xa xb hab
      · rw [hg1, hg0] at hab; exact (hcross xb xa hab.symm).symm
      · rw [hg1, hg1] at hab; rw [f1.injective hab]
    have hgcopy : graphK.Copy G := ⟨⟨g, by
      rintro a b ⟨s, x, y, hxy, rfl, rfl⟩
      cases s
      · rw [hg0, hg0]; exact f0.toHom.map_rel' hxy
      · rw [hg1, hg1]; exact f1.toHom.map_rel' hxy⟩, hginj⟩
    exact hK.false hgcopy
  let Eord := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
  let F := Eord.filter (fun p : V × V => fail p.1 p.2)
  have hFcard : G.edgeSet.ncard ≤ F.card := by
    have hsub : Eord ⊆ F ∪ F.image Prod.swap := by
      rintro ⟨u, t⟩ hp
      have hadj : G.Adj u t := (Finset.mem_filter.mp hp).2
      rcases hfail_dir u t hadj with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(t, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, h⟩,
            rfl⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le F (F.image Prod.swap)
    have h3 : (F.image Prod.swap).card ≤ F.card := Finset.card_image_le
    have hE : Eord.card = 2 * G.edgeSet.ncard := ord_card_eq_twice_edges G
    omega
  let Ffalse := F.filter (fun p => col p.1 = false)
  let Ftrue := F.filter (fun p => col p.1 = true)
  have hFsplit : F.card ≤ Ffalse.card + Ftrue.card := by
    have hsub : F ⊆ Ffalse ∪ Ftrue := by
      intro p hp; cases h : col p.1 <;> simp [Ffalse, Ftrue, hp, h]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  let s0 : Bool := if Ftrue.card ≤ Ffalse.card then false else true
  let F0 := F.filter (fun p => col p.1 = s0)
  let col' : V → Bool := fun v => xor (col v) s0
  have hF0card : F.card ≤ 2 * F0.card := by
    dsimp only [F0, s0]; split_ifs with h
    · change F.card ≤ 2 * Ffalse.card; omega
    · change F.card ≤ 2 * Ftrue.card; omega
  have hcol'_adj : ∀ u v, G.Adj u v → col' u ≠ col' v := by
    intro u v h; have hne := hcol u v h
    dsimp [col']; cases hu : col u <;> cases hv : col v <;> cases hs : s0 <;> simp_all
  have hF0_col : ∀ p ∈ F0, G.Adj p.1 p.2 ∧ col' p.1 = false ∧ col' p.2 = true ∧ fail p.1 p.2 := by
    intro p hp
    simp only [F0, F, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 : col' p.1 = false := by dsimp [col']; rw [hp.2]; cases s0 <;> rfl
    have h2 : col' p.2 = true := by
      have := hcol'_adj p.1 p.2 hp.1.1; cases h : col' p.2 <;> simp_all
    exact ⟨hp.1.1, h1, h2, hp.1.2⟩
  let blk : V × V → Finset V := fun p =>
    if h : fail p.1 p.2 then Classical.choose h else ∅
  have hblk : ∀ p ∈ F0, (blk p).card ≤ 13 ∧ p.1 ∉ blk p ∧ p.2 ∉ blk p ∧
      ¬ HasS3At G (blk p) p.1 p.2 := by
    intro p hp
    have hf : fail p.1 p.2 := (hF0_col p hp).2.2.2
    simpa [blk, hf] using Classical.choose_spec hf
  let kept : (V → Bool) → V × V → Prop := fun m p =>
    m p.1 = true ∧ m p.2 = true ∧ ∀ w ∈ blk p, m w = false
  have hprob : ∀ p ∈ F0,
      Fintype.card (V → Bool) ≤ 2 ^ 15 * (Finset.univ.filter (fun m : V → Bool => kept m p)).card := by
    intro p hp
    rcases hblk p hp with ⟨hbc, h1n, h2n, _⟩
    have hadj := (hF0_col p hp).1
    let U := insert p.1 (insert p.2 (blk p))
    let tgt : V → Bool := fun v => decide (v = p.1 ∨ v = p.2)
    have hUc : U.card ≤ 15 := by
      have h1 : p.1 ∉ insert p.2 (blk p) := by simp [hadj.ne, h1n]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2n]
      omega
    have hfilt : Finset.univ.filter (fun m : V → Bool => ∀ v ∈ U, m v = tgt v) =
        Finset.univ.filter (fun m : V → Bool => kept m p) := by
      ext m
      simp only [U, tgt, kept, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp, true_or, or_true, decide_true]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun w =>
        imp_congr_right fun hw => ?_
      have hw1 : w ≠ p.1 := fun h => h1n (h ▸ hw)
      have hw2 : w ≠ p.2 := fun h => h2n (h ▸ hw)
      simp [hw1, hw2]
    have hagree := card_agree_on U tgt
    rw [hfilt] at hagree
    have hpow : 2 ^ U.card ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hUc
    nlinarith
  have hsum : F0.card * Fintype.card (V → Bool) ≤
      2 ^ 15 * ∑ m : V → Bool, (F0.filter (kept m)).card := by
    calc
      F0.card * Fintype.card (V → Bool) = ∑ _p ∈ F0, Fintype.card (V → Bool) := by simp
      _ ≤ ∑ p ∈ F0, 2 ^ 15 * (Finset.univ.filter (fun m : V → Bool => kept m p)).card :=
          Finset.sum_le_sum hprob
      _ = 2 ^ 15 * ∑ p ∈ F0, ∑ m : V → Bool, (if kept m p then 1 else 0) := by
          rw [← Finset.mul_sum]; simp_rw [Finset.card_filter]
      _ = 2 ^ 15 * ∑ m : V → Bool, (F0.filter (kept m)).card := by
          rw [Finset.sum_comm]; simp_rw [Finset.card_filter]
  have hneM : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun m => (F0.filter (kept m)).card) hneM with
    ⟨mark, _, hmark⟩
  let F1 := F0.filter (kept mark)
  have hF1card : F0.card ≤ 2 ^ 15 * F1.card := by
    have hle : ∑ m : V → Bool, (F0.filter (kept m)).card ≤ Fintype.card (V → Bool) * F1.card := by
      calc ∑ m : V → Bool, (F0.filter (kept m)).card
          ≤ ∑ _m : V → Bool, F1.card := Finset.sum_le_sum fun m hm => hmark m hm
        _ = Fintype.card (V → Bool) * F1.card := by simp
    have hpos : 0 < Fintype.card (V → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
    nlinarith
  let H : SimpleGraph V := {
    Adj := fun u v => (u, v) ∈ F1 ∨ (v, u) ∈ F1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => by
      rcases h with h | h <;> exact G.loopless.irrefl u (hF0_col (u, u) (Finset.mem_filter.mp h).1).1⟩
  }
  have hHG : H ≤ G := by
    rintro u v (h | h)
    · exact (hF0_col (u, v) (Finset.mem_filter.mp h).1).1
    · exact (hF0_col (v, u) (Finset.mem_filter.mp h).1).1.symm
  have hHe : F1.card ≤ H.edgeSet.ncard := by
    have hsub : F1 ∪ F1.image Prod.swap ⊆ Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2) := by
      rintro ⟨u, v⟩ h
      simp only [Finset.mem_union, Finset.mem_image, Prod.swap_prod_mk, Prod.exists,
        Prod.mk.injEq] at h
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h with h | ⟨a, b, hab, rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr hab
    have hdisj : Disjoint F1 (F1.image Prod.swap) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h2
      rcases h2 with ⟨a, b, hab, rfl, rfl⟩
      have c1 := (hF0_col (b, a) (Finset.mem_filter.mp h1).1).2.1
      have c2 := (hF0_col (a, b) (Finset.mem_filter.mp hab).1).2.2.1
      simp_all
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective F1 Prod.swap_injective, ord_card_eq_twice_edges H] at h1
    omega
  have hnoS3 : ∀ f : (oneSubdivK3 3).Copy H, col' (f (Sum.inr (Sum.inl 0))) ≠ false := by
    intro f hcf
    let u := f (Sum.inr (Sum.inl 0))
    let t := f (Sum.inr (Sum.inr (0, 0)))
    have hut : H.Adj u t := f.toHom.map_rel' (show (oneSubdivK3 3).Adj (Sum.inr (Sum.inl 0))
      (Sum.inr (Sum.inr (0, 0))) from rfl)
    have hmem1 : (u, t) ∈ F1 := by
      rcases hut with h | h
      · exact h
      · have ct := (hF0_col (t, u) (Finset.mem_filter.mp h).1).2.2.1
        simp_all [u]
    have hmem0 : (u, t) ∈ F0 := (Finset.mem_filter.mp hmem1).1
    have hkept : kept mark (u, t) := (Finset.mem_filter.mp hmem1).2
    have hmarked : ∀ x : SubdivVert 3, mark (f x) = true := by
      have hinc : ∀ x : SubdivVert 3, ∃ y : SubdivVert 3, (oneSubdivK3 3).Adj x y := by
        rintro (b | c | ⟨b, c⟩)
        · exact ⟨Sum.inr (Sum.inr (b, 0)), rfl⟩
        · exact ⟨Sum.inr (Sum.inr (0, c)), rfl⟩
        · exact ⟨Sum.inl b, rfl⟩
      intro x
      rcases hinc x with ⟨y, hxy⟩
      rcases f.toHom.map_rel' hxy with h | h
      · exact (Finset.mem_filter.mp h).2.1
      · exact (Finset.mem_filter.mp h).2.2.1
    refine (hblk (u, t) hmem0).2.2.2 ⟨copy_of_le hHG f, rfl, rfl, fun x hx => ?_⟩
    have h1 := hkept.2.2 (f x) hx
    have h2 := hmarked x
    simp_all
  refine ⟨H, col', hHG, fun u v h => hcol'_adj u v (hHG h), hnoS3, by omega⟩

private lemma triple_min_deg_bound {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ) (hm : 2 ≤ m)
    (H : SimpleGraph V) [DecidableRel H.Adj] (col : V → Bool)
    (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (hg8 : GirthAtLeast H 8)
    (hnoS3 : ∀ f : (oneSubdivK3 3).Copy H, col (f (Sum.inr (Sum.inl 0))) ≠ false)
    (hnoHm : IsHFree (graphH m) H)
    {d : ℕ} (S : Finset V) (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, d + 1 ≤ (S.filter (H.Adj v)).card) :
    d ^ 7 ≤ 135 * m * Fintype.card V ^ 2 := by
  classical
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  let n := Fintype.card V
  let Rel : V → V → Prop := fun x y =>
    col x = false ∧ col y = false ∧ x ≠ y ∧ ∃ w : V, H.Adj x w ∧ H.Adj w y
  have hrel_symm : ∀ {x y}, Rel x y → Rel y x := by
    rintro x y ⟨cx, cy, hne, w, h1, h2⟩
    exact ⟨cy, cx, hne.symm, w, h2.symm, h1.symm⟩
  have hrel_uniq : ∀ {x y w1 w2}, x ≠ y → H.Adj x w1 → H.Adj w1 y →
      H.Adj x w2 → H.Adj w2 y → w1 = w2 := by
    intro x y w1 w2 hxy h1 h2 h3 h4
    by_contra hne
    exact not_four_of_girth8 hg8 hxy hne h1 h2 h4.symm h3.symm
  have hrel_tri : ∀ {x y z w1 w2 w3},
      col x = false → col y = false → col z = false →
      x ≠ y → y ≠ z → z ≠ x →
      H.Adj x w1 → H.Adj w1 y → H.Adj y w2 → H.Adj w2 z → H.Adj z w3 → H.Adj w3 x →
      w1 = w2 := by
    intro x y z w1 w2 w3 cx cy cz hxy hyz hzx a1 a2 b1 b2 c1 c2
    by_cases h13 : w1 = w3
    · subst h13; exact hrel_uniq hyz a2.symm c1.symm b1 b2
    by_cases h23 : w2 = w3
    · subst h23; exact hrel_uniq hxy a1 a2 c2.symm b1.symm
    by_contra h12
    have cw1 : col w1 = true := bool_flip_f (hcol x w1 a1) cx
    have cw2 : col w2 = true := bool_flip_f (hcol y w2 b1) cy
    have cw3 : col w3 = true := bool_flip_f (hcol z w3 c1) cz
    exact not_six_of_girth8 hg8 x w1 y w2 z w3
      (nodup_six_of_bipartite col (by decide : false ≠ true) cx cy cz cw1 cw2 cw3
        hxy hzx.symm hyz h12 h13 h23)
      a1 a2 b1 b2 c1 c2
  have hrel_indep : ∀ {y z a b}, col y = false → col z = false → y ≠ z → ¬ Rel y z →
      a ≠ b → Rel a y → Rel a z → Rel b y → Rel b z → ¬ Rel a b := by
    intro y z a b cy cz hyz hnyz hab ray raz rby rbz rab
    rcases ray with ⟨ca, _, hay, way, ay1, ay2⟩
    rcases raz with ⟨_, _, haz, waz, az1, az2⟩
    rcases rby with ⟨cb, _, hby, wby, by1, by2⟩
    rcases rbz with ⟨_, _, hbz, wbz, bz1, bz2⟩
    rcases rab with ⟨_, _, _, wab, ab1, ab2⟩
    have e1 : wab = way :=
      hrel_tri cb ca cy hab.symm hay hby.symm ab2.symm ab1.symm ay1 ay2 by2.symm by1.symm
    have e2 : wab = waz :=
      hrel_tri cb ca cz hab.symm haz hbz.symm ab2.symm ab1.symm az1 az2 bz2.symm bz1.symm
    exact hnyz ⟨cy, cz, hyz, wab, e1 ▸ ay2.symm, e2 ▸ az2⟩
  let cn : V → V → V := fun a b =>
    if h : ∃ w : V, H.Adj a w ∧ H.Adj w b then Classical.choose h else a
  have hcn_spec : ∀ {a b}, Rel a b → H.Adj a (cn a b) ∧ H.Adj (cn a b) b := by
    rintro a b ⟨_, _, _, h⟩
    simpa [cn, h] using Classical.choose_spec h
  have hcn_eq : ∀ {a b w}, a ≠ b → H.Adj a w → H.Adj w b → cn a b = w := by
    intro a b w hab h1 h2
    have hex : ∃ w', H.Adj a w' ∧ H.Adj w' b := ⟨w, h1, h2⟩
    have hs : H.Adj a (cn a b) ∧ H.Adj (cn a b) b := by
      simpa [cn, hex] using Classical.choose_spec hex
    exact hrel_uniq hab hs.1 hs.2 h1 h2
  have hno3 : ∀ (bs cs : Fin 3 → V), Function.Injective bs → Function.Injective cs →
      (∀ i, col (bs i) = false) → (∀ i j, ¬ Rel (bs i) (bs j)) →
      (∀ i j, Rel (bs i) (cs j)) → False := by
    intro bs cs hbs hcs hcbs hnb hrel
    have hccs : ∀ j, col (cs j) = false := fun j => (hrel 0 j).2.1
    have hnc : ∀ j1 j2, ¬ Rel (cs j1) (cs j2) := fun j1 j2 h => by
      by_cases hj : j1 = j2
      · subst hj; exact h.2.2.1 rfl
      · exact hrel_indep (hcbs 0) (hcbs 1) (fun e => absurd (hbs e) (by decide)) (hnb 0 1)
          (fun e => hj (hcs e)) (hrel_symm (hrel 0 j1)) (hrel_symm (hrel 1 j1))
          (hrel_symm (hrel 0 j2)) (hrel_symm (hrel 1 j2)) h
    have hcw : ∀ i j, col (cn (bs i) (cs j)) = true := fun i j =>
      bool_flip_f (hcol _ _ (hcn_spec (hrel i j)).1) (hcbs i)
    let f : SubdivVert 3 → V
      | Sum.inl i => bs i
      | Sum.inr (Sum.inl j) => cs j
      | Sum.inr (Sum.inr (i, j)) => cn (bs i) (cs j)
    have hfinj : Function.Injective f := by
      rintro (i1 | j1 | ⟨i1, j1⟩) (i2 | j2 | ⟨i2, j2⟩) h
      · exact congrArg Sum.inl (hbs h)
      · exact ((hrel i1 j2).2.2.1 h).elim
      · have := congrArg col h; rw [hcbs, hcw] at this; cases this
      · exact ((hrel i2 j1).2.2.1 h.symm).elim
      · exact congrArg (fun j => Sum.inr (Sum.inl j)) (hcs h)
      · have := congrArg col h; rw [hccs, hcw] at this; cases this
      · have := congrArg col h; rw [hcw, hcbs] at this; cases this
      · have := congrArg col h; rw [hcw, hccs] at this; cases this
      · dsimp [f] at h
        have s1 := hcn_spec (hrel i1 j1)
        have s2 := hcn_spec (hrel i2 j2)
        have hi : i1 = i2 := by
          by_contra hne
          exact hnb i1 i2 ⟨hcbs i1, hcbs i2, fun e => hne (hbs e), cn (bs i1) (cs j1),
            s1.1, h ▸ s2.1.symm⟩
        have hj : j1 = j2 := by
          by_contra hne
          exact hnc j1 j2 ⟨hccs j1, hccs j2, fun e => hne (hcs e), cn (bs i1) (cs j1),
            s1.2.symm, h ▸ s2.2⟩
        subst hi; subst hj; rfl
    let hfcopy : (oneSubdivK3 3).Copy H := ⟨⟨f, by
      rintro (i1 | j1 | ⟨i1, j1⟩) (i2 | j2 | ⟨i2, j2⟩) h <;> simp [oneSubdivK3] at h
      · subst h; exact (hcn_spec (hrel i1 j2)).1
      · subst h; exact (hcn_spec (hrel i2 j1)).2.symm
      · subst h; exact (hcn_spec (hrel i2 j1)).1.symm
      · subst h; exact (hcn_spec (hrel i1 j2)).2⟩, hfinj⟩
    exact hnoS3 hfcopy (hccs 0)
  have hexU : ∃ u ∈ S, col u = false := by
    rcases hS with ⟨u0, hu0⟩
    cases hc0 : col u0
    · exact ⟨u0, hu0, hc0⟩
    · have hpos : 0 < (S.filter (H.Adj u0)).card := by have := hdeg u0 hu0; omega
      rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
      rw [Finset.mem_filter] at hu
      exact ⟨u, hu.1, bool_flip_t (hcol u0 u hu.2) hc0⟩
  rcases hexU with ⟨u, huS, hcu⟩
  let N1 := S.filter (H.Adj u)
  let D := N1.card
  have hD : d + 1 ≤ D := hdeg u huS
  have hD1 : 1 ≤ D := by omega
  let Bu := N1.biUnion (fun lam => (S.filter (H.Adj lam)).erase u)
  let b := Bu.card
  have hBu_mem : ∀ y ∈ Bu, y ∈ S ∧ col y = false ∧ y ≠ u ∧ Rel u y ∧ cn u y ∈ N1 := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨lam, hlam, hyl⟩
    rw [Finset.mem_filter] at hlam
    rw [Finset.mem_erase, Finset.mem_filter] at hyl
    have hcy : col y = false := (bool_ne_ne (hcol u lam hlam.2) (hcol lam y hyl.2.2)).symm.trans hcu
    refine ⟨hyl.2.1, hcy, hyl.1, ⟨hcu, hcy, hyl.1.symm, lam, hlam.2, hyl.2.2⟩, ?_⟩
    rw [hcn_eq hyl.1.symm hlam.2 hyl.2.2]
    exact Finset.mem_filter.mpr hlam
  have hDdb : D * d ≤ b := by
    have hdisj : (N1 : Set V).PairwiseDisjoint (fun lam => (S.filter (H.Adj lam)).erase u) := by
      intro l1 hl1 l2 hl2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_erase, Finset.mem_filter] at hy1 hy2
      simp only [N1, Finset.mem_coe, Finset.mem_filter] at hl1 hl2
      exact hne (hrel_uniq hy1.1.symm hl1.2 hy1.2.2 hl2.2 hy2.2.2)
    have hbc : b = ∑ lam ∈ N1, ((S.filter (H.Adj lam)).erase u).card :=
      Finset.card_biUnion hdisj
    rw [hbc]
    calc D * d = ∑ _lam ∈ N1, d := by simp [D]
      _ ≤ ∑ lam ∈ N1, ((S.filter (H.Adj lam)).erase u).card := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          have h1 := hdeg lam (Finset.mem_filter.mp hlam).1
          have h2 := Finset.pred_card_le_card_erase (s := S.filter (H.Adj lam)) (a := u)
          omega
  have hb1 : 1 ≤ b := by nlinarith
  by_cases hsmall : b * d ^ 2 < 6 * n
  · have hd2b : d ^ 2 ≤ b := by
      have : d * d ≤ D * d := Nat.mul_le_mul_right d (by omega)
      nlinarith
    have hd4 : d ^ 4 ≤ 6 * n := by
      have : d ^ 4 ≤ b * d ^ 2 := by
        calc d ^ 4 = d ^ 2 * d ^ 2 := by ring
          _ ≤ b * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) hd2b
      omega
    have hd8 : d ^ 8 ≤ 36 * n ^ 2 := by
      calc d ^ 8 = (d ^ 4) ^ 2 := by ring
        _ ≤ (6 * n) ^ 2 := Nat.pow_le_pow_left hd4 2
        _ = 36 * n ^ 2 := by ring
    have hd78 : d ^ 7 ≤ d ^ 8 := Nat.pow_le_pow_right hd1 (by omega)
    nlinarith
  push Not at hsmall
  let Ufar := S.filter (fun v => col v = false ∧ v ≠ u ∧ ¬ Rel u v)
  let Z : V → Finset V := fun v => Bu.filter (fun y => Rel v y)
  have hUfar_le : Ufar.card ≤ n := Finset.card_le_univ _
  have hsumZ : b * d ^ 2 ≤ ∑ v ∈ Ufar, (Z v).card := by
    let W4 := Bu.sigma fun y =>
      ((S.filter (H.Adj y)).erase (cn u y)).sigma fun mu => (S.filter (H.Adj mu)).erase y
    have hW4card : b * d ^ 2 ≤ W4.card := by
      simp only [W4, Finset.card_sigma]
      calc b * d ^ 2 = ∑ _y ∈ Bu, d * d := by simp [b, sq]
        _ ≤ ∑ y ∈ Bu, ∑ mu ∈ (S.filter (H.Adj y)).erase (cn u y),
              ((S.filter (H.Adj mu)).erase y).card := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyS := (hBu_mem y hy).1
            calc d * d ≤ ((S.filter (H.Adj y)).erase (cn u y)).card * d := by
                  refine Nat.mul_le_mul_right _ ?_
                  have h1 := hdeg y hyS
                  have h2 := Finset.pred_card_le_card_erase (s := S.filter (H.Adj y)) (a := cn u y)
                  omega
              _ = ∑ _mu ∈ (S.filter (H.Adj y)).erase (cn u y), d := by simp
              _ ≤ ∑ mu ∈ (S.filter (H.Adj y)).erase (cn u y),
                    ((S.filter (H.Adj mu)).erase y).card := by
                  refine Finset.sum_le_sum fun mu hmu => ?_
                  have hmuS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmu)).1
                  have h1 := hdeg mu hmuS
                  have h2 := Finset.pred_card_le_card_erase (s := S.filter (H.Adj mu)) (a := y)
                  omega
    let tgt : (Σ _ : V, Σ _ : V, V) → (Σ _ : V, V) := fun t => ⟨t.2.2, t.1⟩
    have hsub : W4.image tgt ⊆ Ufar.sigma Z := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨y, mu, v⟩, hmem, rfl⟩
      simp only [W4, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter] at hmem
      rcases hmem with ⟨hyBu, ⟨hmu_ne, _, hymu⟩, ⟨hvy, hvS, hmuv⟩⟩
      rcases hBu_mem y hyBu with ⟨_, hcy, hyu, hruy, _⟩
      have hulam := hcn_spec hruy
      have hcv : col v = false := (bool_ne_ne (hcol y mu hymu) (hcol mu v hmuv)).symm.trans hcy
      have hvu : v ≠ u := by
        intro h; subst h
        exact hmu_ne (hrel_uniq hyu.symm hmuv.symm hymu.symm hulam.1 hulam.2)
      have hnruv : ¬ Rel u v := by
        rintro ⟨_, _, _, nu, hunu, hnuv⟩
        exact hmu_ne (hrel_tri hcu hcy hcv hyu.symm hvy.symm hvu
          hulam.1 hulam.2 hymu hmuv hnuv.symm hunu.symm).symm
      simp only [tgt, Ufar, Z, Finset.mem_sigma, Finset.mem_filter]
      exact ⟨⟨hvS, hcv, hvu, hnruv⟩, hyBu, hcv, hcy, hvy, mu, hmuv.symm, hymu.symm⟩
    have hinj : Set.InjOn tgt (W4 : Set _) := by
      rintro ⟨y1, mu1, v1⟩ h1 ⟨y2, mu2, v2⟩ h2 heq
      simp only [tgt, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simp only [W4, Finset.mem_coe, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter] at h1 h2
      have hmu : mu1 = mu2 := hrel_uniq h1.2.2.1.symm h1.2.1.2.2 h1.2.2.2.2 h2.2.1.2.2 h2.2.2.2.2
      subst hmu; rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hle
    exact hW4card.trans (hle.trans_eq (Finset.card_sigma Ufar Z))
  let Tri : V → Finset (V × V × V) := fun v =>
    (Z v ×ˢ Z v ×ˢ Z v).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  let Q := Ufar.sigma Tri
  have hQcard : Q.card = ∑ v ∈ Ufar, (Z v).card * ((Z v).card - 1) * ((Z v).card - 2) := by
    simp only [Q, Finset.card_sigma]
    exact Finset.sum_congr rfl fun v _ => card_offTriple (Z v)
  let tv : V → ℕ := fun v => if 3 ≤ (Z v).card then (Z v).card else 0
  have htv_sum : 2 * (b * d ^ 2) ≤ 3 * ∑ v ∈ Ufar, tv v := by
    have hsle : ∑ v ∈ Ufar, (Z v).card ≤ (∑ v ∈ Ufar, tv v) + 2 * Ufar.card := by
      calc ∑ v ∈ Ufar, (Z v).card ≤ ∑ v ∈ Ufar, (tv v + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            dsimp [tv]; split_ifs <;> omega
        _ = (∑ v ∈ Ufar, tv v) + 2 * Ufar.card := by simp [Finset.sum_add_distrib, mul_comm]
    omega
  have htv_cube : ∑ v ∈ Ufar, tv v ^ 3 ≤ 5 * Q.card := by
    rw [hQcard, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp [tv]
    split_ifs with h
    · obtain ⟨k, hk⟩ : ∃ k, (Z v).card = k + 3 := ⟨(Z v).card - 3, by omega⟩
      rw [hk, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
      have hsq : (k + 3) ^ 2 ≤ 5 * ((k + 2) * (k + 1)) := by nlinarith
      calc (k + 3) ^ 3 = (k + 3) * (k + 3) ^ 2 := by ring
        _ ≤ (k + 3) * (5 * ((k + 2) * (k + 1))) := Nat.mul_le_mul_left _ hsq
        _ = 5 * ((k + 3) * (k + 2) * (k + 1)) := by ring
    · simp
  have hQlower : 8 * (b * d ^ 2) ^ 3 ≤ 135 * n ^ 2 * Q.card := by
    have hc1 : 8 * (b * d ^ 2) ^ 3 ≤ 27 * (∑ v ∈ Ufar, tv v) ^ 3 := by
      have := Nat.pow_le_pow_left htv_sum 3
      calc 8 * (b * d ^ 2) ^ 3 = (2 * (b * d ^ 2)) ^ 3 := by ring
        _ ≤ (3 * ∑ v ∈ Ufar, tv v) ^ 3 := this
        _ = 27 * (∑ v ∈ Ufar, tv v) ^ 3 := by ring
    have hc2 := sum_cube_le_sq_mul_sum_cube Ufar tv
    have hc3 : Ufar.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hUfar_le 2
    calc 8 * (b * d ^ 2) ^ 3 ≤ 27 * (∑ v ∈ Ufar, tv v) ^ 3 := hc1
      _ ≤ 27 * (Ufar.card ^ 2 * ∑ v ∈ Ufar, tv v ^ 3) := Nat.mul_le_mul_left 27 hc2
      _ ≤ 27 * (n ^ 2 * (5 * Q.card)) :=
          Nat.mul_le_mul_left 27 (Nat.mul_le_mul hc3 htv_cube)
      _ = 135 * n ^ 2 * Q.card := by ring
  let proj : (Σ _ : V, V × V × V) → V × V × V := fun q => (q.2.1, q.2.2.1, cn u q.2.2.2)
  let Grps := Bu ×ˢ Bu ×ˢ N1
  have hproj_mem : ∀ q ∈ Q, proj q ∈ Grps := by
    rintro ⟨v, y, z, x⟩ hq
    simp only [Q, Tri, Z, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hq
    simp only [proj, Grps, Finset.mem_product]
    exact ⟨hq.2.1.1.1, hq.2.1.2.1.1, (hBu_mem x hq.2.1.2.2.1).2.2.2.2⟩
  have hfiber : ∀ g ∈ Grps, (Q.filter (fun q => proj q = g)).card ≤ m := by
    intro g _
    by_contra hgt
    push Not at hgt
    rcases Finset.exists_subset_card_eq (Nat.le_of_lt hgt) with ⟨P, hPsub, hPcard⟩
    let eqv : Fin m ≃ P := (Fintype.equivFinOfCardEq (by simpa using hPcard)).symm
    let e : Fin m → (Σ _ : V, V × V × V) := fun i => (eqv i).1
    have he_inj : Function.Injective e := fun i j h => eqv.injective (Subtype.ext h)
    have he_Q : ∀ i, e i ∈ Q := fun i => (Finset.mem_filter.mp (hPsub (eqv i).2)).1
    have he_g : ∀ i, proj (e i) = g := fun i => (Finset.mem_filter.mp (hPsub (eqv i).2)).2
    rcases g with ⟨y, z, lam⟩
    let vs : Fin m → V := fun i => (e i).1
    let xs : Fin m → V := fun i => (e i).2.2.2
    have hei : ∀ i : Fin m, vs i ∈ Ufar ∧ y ∈ Z (vs i) ∧ z ∈ Z (vs i) ∧ xs i ∈ Z (vs i) ∧
        y ≠ z ∧ y ≠ xs i ∧ z ≠ xs i ∧ cn u (xs i) = lam := by
      intro i
      have hq := he_Q i
      have hp := he_g i
      simp only [proj, Prod.mk.injEq] at hp
      simp only [Q, Tri, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨hq.1, hp.1 ▸ hq.2.1.1, hp.2.1 ▸ hq.2.1.2.1, hq.2.1.2.2,
        hp.1 ▸ hp.2.1 ▸ hq.2.2.1, hp.1 ▸ hq.2.2.2.1, hp.2.1 ▸ hq.2.2.2.2, hp.2.2⟩
    let i0 : Fin m := ⟨0, by omega⟩
    have hyBu : y ∈ Bu := (Finset.mem_filter.mp (hei i0).2.1).1
    have hzBu : z ∈ Bu := (Finset.mem_filter.mp (hei i0).2.2.1).1
    have hcy : col y = false := (hBu_mem y hyBu).2.1
    have hcz : col z = false := (hBu_mem z hzBu).2.1
    have hyu : y ≠ u := (hBu_mem y hyBu).2.2.1
    have hzu : z ≠ u := (hBu_mem z hzBu).2.2.1
    have hruy : Rel u y := (hBu_mem y hyBu).2.2.2.1
    have hruz : Rel u z := (hBu_mem z hzBu).2.2.2.1
    have hyz : y ≠ z := (hei i0).2.2.2.2.1
    have hcv : ∀ i, col (vs i) = false := fun i => (Finset.mem_filter.mp (hei i).1).2.1
    have hvu : ∀ i, vs i ≠ u := fun i => (Finset.mem_filter.mp (hei i).1).2.2.1
    have hnruv : ∀ i, ¬ Rel u (vs i) := fun i => (Finset.mem_filter.mp (hei i).1).2.2.2
    have hcx : ∀ i, col (xs i) = false := fun i =>
      (hBu_mem (xs i) (Finset.mem_filter.mp (hei i).2.2.2.1).1).2.1
    have hxu : ∀ i, xs i ≠ u := fun i =>
      (hBu_mem (xs i) (Finset.mem_filter.mp (hei i).2.2.2.1).1).2.2.1
    have hrux : ∀ i, Rel u (xs i) := fun i =>
      (hBu_mem (xs i) (Finset.mem_filter.mp (hei i).2.2.2.1).1).2.2.2.1
    have hrvy : ∀ i, Rel (vs i) y := fun i => (Finset.mem_filter.mp (hei i).2.1).2
    have hrvz : ∀ i, Rel (vs i) z := fun i => (Finset.mem_filter.mp (hei i).2.2.1).2
    have hrvx : ∀ i, Rel (vs i) (xs i) := fun i => (Finset.mem_filter.mp (hei i).2.2.2.1).2
    have hyx : ∀ i, y ≠ xs i := fun i => (hei i).2.2.2.2.2.1
    have hzx : ∀ i, z ≠ xs i := fun i => (hei i).2.2.2.2.2.2.1
    have hxlam : ∀ i, cn u (xs i) = lam := fun i => (hei i).2.2.2.2.2.2.2
    have hul : H.Adj u lam := by rw [← hxlam i0]; exact (hcn_spec (hrux i0)).1
    have hlx : ∀ i, H.Adj lam (xs i) := fun i => by rw [← hxlam i]; exact (hcn_spec (hrux i)).2
    have hnryz : ¬ Rel y z :=
      hrel_indep hcu (hcv i0) (hvu i0).symm (hnruv i0) hyz
        (hrel_symm hruy) (hrel_symm (hrvy i0)) (hrel_symm hruz) (hrel_symm (hrvz i0))
    have hnryx : ∀ i, ¬ Rel y (xs i) := fun i =>
      hrel_indep hcu (hcv i) (hvu i).symm (hnruv i) (hyx i)
        (hrel_symm hruy) (hrel_symm (hrvy i)) (hrel_symm (hrux i)) (hrel_symm (hrvx i))
    have hnrzx : ∀ i, ¬ Rel z (xs i) := fun i =>
      hrel_indep hcu (hcv i) (hvu i).symm (hnruv i) (hzx i)
        (hrel_symm hruz) (hrel_symm (hrvz i)) (hrel_symm (hrux i)) (hrel_symm (hrvx i))
    have hx_inj : Function.Injective xs := by
      intro i j hij
      by_contra hne
      have hvij : vs i ≠ vs j := by
        intro hv; apply hne; apply he_inj
        have pi := he_g i; have pj := he_g j
        simp only [proj, Prod.mk.injEq] at pi pj
        rcases hi' : e i with ⟨vi, yi, zi, xi⟩
        rcases hj' : e j with ⟨vj, yj, zj, xj⟩
        simp only [vs, xs, hi', hj'] at hv hij pi pj
        subst hv; subst hij; rw [pi.1, pj.1, pi.2.1, pj.2.1]
      let bs : Fin 3 → V | 0 => y | 1 => z | 2 => xs i
      let cs : Fin 3 → V | 0 => u | 1 => vs i | 2 => vs j
      refine hno3 bs cs ?_ ?_ ?_ ?_ ?_
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [bs] at hab ⊢ <;>
          first | exact hyz hab | exact hyz hab.symm | exact hyx i hab | exact hyx i hab.symm |
            exact hzx i hab | exact hzx i hab.symm
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [cs] at hab ⊢ <;>
          first | exact hvu i hab.symm | exact hvu i hab | exact hvu j hab.symm |
            exact hvu j hab | exact hvij hab | exact hvij hab.symm
      · intro a; fin_cases a; exact hcy; exact hcz; exact hcx i
      · intro a b; fin_cases a <;> fin_cases b <;> simp only [bs]
        all_goals first | (intro h; exact h.2.2.1 rfl) | exact hnryz | exact hnryx i |
          exact hnrzx i | (exact fun h => hnryz (hrel_symm h)) |
          (exact fun h => hnryx i (hrel_symm h)) | (exact fun h => hnrzx i (hrel_symm h))
      · intro a b; fin_cases a <;> fin_cases b <;> simp only [bs, cs]
        · exact hrel_symm hruy
        · exact hrel_symm (hrvy i)
        · exact hrel_symm (hrvy j)
        · exact hrel_symm hruz
        · exact hrel_symm (hrvz i)
        · exact hrel_symm (hrvz j)
        · exact hrel_symm (hrux i)
        · exact hrel_symm (hrvx i)
        · rw [hij]; exact hrel_symm (hrvx j)
    have hv_inj : Function.Injective vs := by
      intro i j hij
      by_contra hne
      have hxij : xs i ≠ xs j := fun h => hne (hx_inj h)
      have si := hcn_spec (hrvx i)
      have sj := hcn_spec (hrvx j)
      have heq : cn (vs i) (xs i) = lam :=
        hrel_tri (hcv i) (hcx i) (hcx j) (hrvx i).2.2.1 hxij (hij ▸ (hrvx j).2.2.1.symm)
          si.1 si.2 (hlx i).symm (hlx j) sj.2.symm (hij ▸ sj.1.symm)
      exact hnruv i ⟨hcu, hcv i, (hvu i).symm, lam, hul, heq ▸ si.1.symm⟩
    have hnrvv : ∀ i j, ¬ Rel (vs i) (vs j) := by
      intro i j h
      by_cases hij : i = j
      · subst hij; exact h.2.2.1 rfl
      · exact hrel_indep hcy hcz hyz hnryz (fun e => hij (hv_inj e))
          (hrvy i) (hrvz i) (hrvy j) (hrvz j) h
    have hxv : ∀ i j, xs i ≠ vs j := fun i j h => hnruv j (h ▸ hrux i)
    let ctr : Option (Fin m) → V | none => u | some i => vs i
    have hctr_col : ∀ a, col (ctr a) = false := fun a => by cases a; exact hcu; exact hcv _
    have hctr_inj : Function.Injective ctr := by
      rintro (_ | i) (_ | j) h
      · rfl
      · exact (hvu j h.symm).elim
      · exact (hvu i h).elim
      · exact congrArg some (hv_inj h)
    have hctr_nr : ∀ a b, ¬ Rel (ctr a) (ctr b) := by
      rintro (_ | i) (_ | j) h
      · exact h.2.2.1 rfl
      · exact hnruv j h
      · exact hnruv i (hrel_symm h)
      · exact hnrvv i j h
    have hctr_sep : ∀ {a b w1 w2}, a ≠ b → H.Adj (ctr a) w1 → H.Adj (ctr b) w2 → w1 ≠ w2 := by
      intro a b w1 w2 hab h1 h2 heq
      subst heq
      exact hctr_nr a b ⟨hctr_col a, hctr_col b, fun e => hab (hctr_inj e), w1, h1, h2.symm⟩
    let emb : HVert m → V
      | .coreU => u
      | .coreY => y
      | .coreZ => z
      | .coreLam => lam
      | .coreMidY => cn u y
      | .coreMidZ => cn u z
      | .petalV i => vs i
      | .petalMidY i => cn (vs i) y
      | .petalMidZ i => cn (vs i) z
      | .petalC i => cn (vs i) (xs i)
      | .petalX i => xs i
    have hmap : ∀ a b : HVert m, hDir a b → H.Adj (emb a) (emb b) := by
      intro a b h
      cases a <;> cases b <;> simp only [hDir] at h
      all_goals try cases h
      all_goals simp only [emb]
      · exact hul
      · exact (hcn_spec hruy).1
      · exact (hcn_spec hruz).1
      · exact (hcn_spec hruy).2
      · exact (hcn_spec hruz).2
      · exact (hcn_spec (hrvy _)).1
      · exact (hcn_spec (hrvz _)).1
      · exact (hcn_spec (hrvx _)).1
      · exact (hcn_spec (hrvy _)).2
      · exact (hcn_spec (hrvz _)).2
      · exact (hcn_spec (hrvx _)).2
      · exact (hlx _).symm
    have hcol_emb : ∀ a : HVert m, col (emb a) = hColor a := by
      have ctrue : ∀ {p q}, col p = false → H.Adj p q → col q = true := by
        intro p q hp hpq; exact bool_flip_f (hcol p q hpq) hp
      intro a; cases a with
      | coreU => exact hcu
      | coreY => exact hcy
      | coreZ => exact hcz
      | coreLam => exact ctrue hcu hul
      | coreMidY => exact ctrue hcu (hcn_spec hruy).1
      | coreMidZ => exact ctrue hcu (hcn_spec hruz).1
      | petalV i => exact hcv i
      | petalMidY i => exact ctrue (hcv i) (hcn_spec (hrvy i)).1
      | petalMidZ i => exact ctrue (hcv i) (hcn_spec (hrvz i)).1
      | petalC i => exact ctrue (hcv i) (hcn_spec (hrvx i)).1
      | petalX i => exact hcx i
    let fVert : Fin 3 ⊕ Fin m ⊕ Fin m → V
      | Sum.inl 0 => u
      | Sum.inl 1 => y
      | Sum.inl 2 => z
      | Sum.inr (Sum.inl i) => vs i
      | Sum.inr (Sum.inr i) => xs i
    have hfVert_inj : Function.Injective fVert := by
      intro a b hab
      rcases a with ⟨fa, hfa⟩ | i | i <;> rcases b with ⟨fb, hfb⟩ | j | j
      · match fa, hfa, fb, hfb with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
        | 0, _, 1, _ => exact (hyu hab.symm).elim
        | 0, _, 2, _ => exact (hzu hab.symm).elim
        | 1, _, 0, _ => exact (hyu hab).elim
        | 1, _, 2, _ => exact (hyz hab).elim
        | 2, _, 0, _ => exact (hzu hab).elim
        | 2, _, 1, _ => exact (hyz hab.symm).elim
      · match fa, hfa with
        | 0, _ => exact (hvu j hab.symm).elim
        | 1, _ => exact ((hrvy j).2.2.1 hab.symm).elim
        | 2, _ => exact ((hrvz j).2.2.1 hab.symm).elim
      · match fa, hfa with
        | 0, _ => exact (hxu j hab.symm).elim
        | 1, _ => exact (hyx j hab).elim
        | 2, _ => exact (hzx j hab).elim
      · match fb, hfb with
        | 0, _ => exact (hvu i hab).elim
        | 1, _ => exact ((hrvy i).2.2.1 hab).elim
        | 2, _ => exact ((hrvz i).2.2.1 hab).elim
      · exact congrArg (fun k => Sum.inr (Sum.inl k)) (hv_inj hab)
      · exact (hxv j i hab.symm).elim
      · match fb, hfb with
        | 0, _ => exact (hxu i hab).elim
        | 1, _ => exact (hyx i hab.symm).elim
        | 2, _ => exact (hzx i hab.symm).elim
      · exact (hxv i j hab).elim
      · exact congrArg (fun k => Sum.inr (Sum.inr k)) (hx_inj hab)
    let tVert : Option (Fin m) → Fin 3 → V
      | none, 0 => cn u y
      | none, 1 => cn u z
      | none, 2 => lam
      | some i, 0 => cn (vs i) y
      | some i, 1 => cn (vs i) z
      | some i, 2 => cn (vs i) (xs i)
    let tBase : Option (Fin m) → Fin 3 → V
      | none, 0 => y
      | none, 1 => z
      | none, 2 => xs i0
      | some _, 0 => y
      | some _, 1 => z
      | some i, 2 => xs i
    have htAdjCtr : ∀ o k, H.Adj (ctr o) (tVert o k) := by
      rintro (_ | i) ⟨k, hk⟩
      · match k, hk with
        | 0, _ => exact (hcn_spec hruy).1
        | 1, _ => exact (hcn_spec hruz).1
        | 2, _ => exact hul
      · match k, hk with
        | 0, _ => exact (hcn_spec (hrvy i)).1
        | 1, _ => exact (hcn_spec (hrvz i)).1
        | 2, _ => exact (hcn_spec (hrvx i)).1
    have htAdjBase : ∀ o k, H.Adj (tBase o k) (tVert o k) := by
      rintro (_ | i) ⟨k, hk⟩
      · match k, hk with
        | 0, _ => exact (hcn_spec hruy).2.symm
        | 1, _ => exact (hcn_spec hruz).2.symm
        | 2, _ => exact (hlx i0).symm
      · match k, hk with
        | 0, _ => exact (hcn_spec (hrvy i)).2.symm
        | 1, _ => exact (hcn_spec (hrvz i)).2.symm
        | 2, _ => exact (hcn_spec (hrvx i)).2.symm
    have htb_col : ∀ o k, col (tBase o k) = false := by
      rintro (_ | i) ⟨k, hk⟩
      · match k, hk with | 0, _ => exact hcy | 1, _ => exact hcz | 2, _ => exact hcx i0
      · match k, hk with | 0, _ => exact hcy | 1, _ => exact hcz | 2, _ => exact hcx i
    have htb_ne : ∀ o (k1 k2 : Fin 3), k1 ≠ k2 → tBase o k1 ≠ tBase o k2 := by
      rintro (_ | i) ⟨a, ha⟩ ⟨b', hb'⟩ hk
      · match a, ha, b', hb' with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact (hk rfl).elim
        | 0, _, 1, _ => exact hyz
        | 1, _, 0, _ => exact hyz.symm
        | 0, _, 2, _ => exact hyx i0
        | 2, _, 0, _ => exact (hyx i0).symm
        | 1, _, 2, _ => exact hzx i0
        | 2, _, 1, _ => exact (hzx i0).symm
      · match a, ha, b', hb' with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact (hk rfl).elim
        | 0, _, 1, _ => exact hyz
        | 1, _, 0, _ => exact hyz.symm
        | 0, _, 2, _ => exact hyx i
        | 2, _, 0, _ => exact (hyx i).symm
        | 1, _, 2, _ => exact hzx i
        | 2, _, 1, _ => exact (hzx i).symm
    have htb_nr : ∀ o (k1 k2 : Fin 3), ¬ Rel (tBase o k1) (tBase o k2) := by
      rintro (_ | i) ⟨a, ha⟩ ⟨b', hb'⟩
      · match a, ha, b', hb' with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact fun h => h.2.2.1 rfl
        | 0, _, 1, _ => exact hnryz
        | 1, _, 0, _ => exact fun h => hnryz (hrel_symm h)
        | 0, _, 2, _ => exact hnryx i0
        | 2, _, 0, _ => exact fun h => hnryx i0 (hrel_symm h)
        | 1, _, 2, _ => exact hnrzx i0
        | 2, _, 1, _ => exact fun h => hnrzx i0 (hrel_symm h)
      · match a, ha, b', hb' with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact fun h => h.2.2.1 rfl
        | 0, _, 1, _ => exact hnryz
        | 1, _, 0, _ => exact fun h => hnryz (hrel_symm h)
        | 0, _, 2, _ => exact hnryx i
        | 2, _, 0, _ => exact fun h => hnryx i (hrel_symm h)
        | 1, _, 2, _ => exact hnrzx i
        | 2, _, 1, _ => exact fun h => hnrzx i (hrel_symm h)
    have htVert_inj : ∀ o1 k1 o2 k2, tVert o1 k1 = tVert o2 k2 → o1 = o2 ∧ k1 = k2 := by
      intro o1 k1 o2 k2 heq
      have ho : o1 = o2 := by
        by_contra hne
        exact hctr_sep hne (htAdjCtr o1 k1) (htAdjCtr o2 k2) heq
      subst ho
      refine ⟨rfl, ?_⟩
      by_contra hk
      exact htb_nr o1 k1 k2 ⟨htb_col o1 k1, htb_col o1 k2, htb_ne o1 k1 k2 hk,
        tVert o1 k2, heq ▸ htAdjBase o1 k1, (htAdjBase o1 k2).symm⟩
    let splitH : HVert m → (Fin 3 ⊕ Fin m ⊕ Fin m) ⊕ (Option (Fin m) × Fin 3)
      | .coreU => Sum.inl (Sum.inl 0)
      | .coreY => Sum.inl (Sum.inl 1)
      | .coreZ => Sum.inl (Sum.inl 2)
      | .petalV i => Sum.inl (Sum.inr (Sum.inl i))
      | .petalX i => Sum.inl (Sum.inr (Sum.inr i))
      | .coreMidY => Sum.inr (none, 0)
      | .coreMidZ => Sum.inr (none, 1)
      | .coreLam => Sum.inr (none, 2)
      | .petalMidY i => Sum.inr (some i, 0)
      | .petalMidZ i => Sum.inr (some i, 1)
      | .petalC i => Sum.inr (some i, 2)
    have hsplit_inj : Function.Injective splitH := by
      intro a b h
      cases a <;> cases b <;> simp only [splitH, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        Option.some.injEq, reduceCtorEq, false_and] at h
      all_goals first
        | rfl
        | (subst h; rfl)
        | (rcases h with ⟨h1, h2⟩; first | exact absurd h2 (by decide) | (subst h1; rfl))
        | exact absurd h (by decide)
    have hinj : Function.Injective emb := by
      intro a b hab
      have hcc : hColor a = hColor b := by rw [← hcol_emb a, ← hcol_emb b, hab]
      apply hsplit_inj
      cases sa : splitH a with
      | inl xa =>
        cases sb : splitH b with
        | inl xb =>
          have hae : emb a = fVert xa := by
            cases a <;> simp only [splitH, Sum.inl.injEq, reduceCtorEq] at sa <;> rw [← sa]
          have hbe : emb b = fVert xb := by
            cases b <;> simp only [splitH, Sum.inl.injEq, reduceCtorEq] at sb <;> rw [← sb]
          rw [hae, hbe] at hab
          exact congrArg Sum.inl (hfVert_inj hab)
        | inr tb =>
          have hca : hColor a = false := by
            cases a <;> simp only [splitH, reduceCtorEq] at sa <;> rfl
          have hcb : hColor b = true := by
            cases b <;> simp only [splitH, reduceCtorEq] at sb <;> rfl
          rw [hca, hcb] at hcc; cases hcc
      | inr ta =>
        cases sb : splitH b with
        | inl xb =>
          have hca : hColor a = true := by
            cases a <;> simp only [splitH, reduceCtorEq] at sa <;> rfl
          have hcb : hColor b = false := by
            cases b <;> simp only [splitH, reduceCtorEq] at sb <;> rfl
          rw [hca, hcb] at hcc; cases hcc
        | inr tb =>
          rcases ta with ⟨oa, ka⟩; rcases tb with ⟨ob, kb⟩
          have hae : emb a = tVert oa ka := by
            cases a <;> simp only [splitH, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at sa <;>
              rcases sa with ⟨rfl, rfl⟩ <;> rfl
          have hbe : emb b = tVert ob kb := by
            cases b <;> simp only [splitH, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at sb <;>
              rcases sb with ⟨rfl, rfl⟩ <;> rfl
          rw [hae, hbe] at hab
          rcases htVert_inj oa ka ob kb hab with ⟨rfl, rfl⟩
          rfl
    refine hnoHm.false ⟨⟨emb, ?_⟩, hinj⟩
    rintro a b (h | h)
    · exact hmap a b h
    · exact (hmap b a h).symm
  have hQupper : Q.card ≤ b ^ 2 * D * m := by
    calc Q.card = ∑ g ∈ Grps, (Q.filter (fun q => proj q = g)).card :=
          Finset.card_eq_sum_card_fiberwise hproj_mem
      _ ≤ ∑ _g ∈ Grps, m := Finset.sum_le_sum hfiber
      _ = Grps.card * m := by simp
      _ = b ^ 2 * D * m := by simp [Grps, b, D, sq, mul_assoc]
  have hcomb : 8 * b ^ 3 * d ^ 6 ≤ 135 * m * n ^ 2 * b ^ 2 * D := by
    calc 8 * b ^ 3 * d ^ 6 = 8 * (b * d ^ 2) ^ 3 := by ring
      _ ≤ 135 * n ^ 2 * Q.card := hQlower
      _ ≤ 135 * n ^ 2 * (b ^ 2 * D * m) := Nat.mul_le_mul_left _ hQupper
      _ = 135 * m * n ^ 2 * b ^ 2 * D := by ring
  have hcancel1 : 8 * b * d ^ 6 ≤ 135 * m * n ^ 2 * D := by
    have hb2 : 0 < b ^ 2 := by positivity
    have hmul : b ^ 2 * (8 * b * d ^ 6) ≤ b ^ 2 * (135 * m * n ^ 2 * D) :=
      calc b ^ 2 * (8 * b * d ^ 6) = 8 * b ^ 3 * d ^ 6 := by ring
        _ ≤ 135 * m * n ^ 2 * b ^ 2 * D := hcomb
        _ = b ^ 2 * (135 * m * n ^ 2 * D) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hb2
  have hcancel2 : 8 * d ^ 7 ≤ 135 * m * n ^ 2 := by
    have hD0 : 0 < D := by omega
    have hmul : D * (8 * d ^ 7) ≤ D * (135 * m * n ^ 2) :=
      calc D * (8 * d ^ 7) = (D * d) * (8 * d ^ 6) := by ring
        _ ≤ b * (8 * d ^ 6) := Nat.mul_le_mul_right (8 * d ^ 6) hDdb
        _ = 8 * b * d ^ 6 := by ring
        _ ≤ 135 * m * n ^ 2 * D := hcancel1
        _ = D * (135 * m * n ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hD0
  dsimp only [n] at hcancel2
  omega

/-- Triple Turán upper bound `ex(n, {C_6, K, H_m}) = O_m(n^{9/7})` for every `m ≥ 2`. -/
theorem ex_triple_upper (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalTriple n cycle6 graphK (graphH m) : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 7) := by
  classical
  let Kconst : ℕ := 135 * m
  have hK1 : 1 ≤ Kconst := by omega
  let C : ℝ := (2 ^ 19 * Kconst : ℕ)
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast (by positivity : 0 < 2 ^ 19 * Kconst)
  refine ⟨C, hCpos, fun n => ?_⟩
  let Sset : Set ℕ := { k : ℕ | ∃ G : SimpleGraph (Fin n),
    IsHFree cycle6 G ∧ IsHFree graphK G ∧ IsHFree (graphH m) G ∧ G.edgeSet.ncard = k }
  have hne : Sset.Nonempty := ⟨0, ⊥,
    ⟨fun f => f.toHom.map_rel' (show cycle6.Adj 0 1 from Or.inl rfl)⟩,
    ⟨fun f => f.toHom.map_rel' (show graphK.Adj (.seam false) (.seam true) from
      ⟨false, Sum.inr (Sum.inl 0), Sum.inr (Sum.inr (0, 0)), rfl, rfl, rfl⟩)⟩,
    ⟨fun f => f.toHom.map_rel' (show (graphH m).Adj .coreU .coreMidY from Or.inl trivial)⟩,
    by simp⟩
  have hbdd : BddAbove Sset := by
    refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro k ⟨G, _, _, _, rfl⟩
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact Finset.card_le_univ _
  rcases Nat.sSup_mem hne hbdd with ⟨G, hC6, hK, hHm, hGeq⟩
  change ((sSup Sset : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 7)
  rw [← hGeq]
  by_cases hn : n = 0
  · subst hn
    have : G.edgeSet = ∅ := Set.eq_empty_of_isEmpty _
    simp [this]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  rcases girth8_of_C6_free G hC6 with ⟨G1, hG1G, ⟨col1, hcol1⟩, hg8_1, he1⟩
  rcases orient_reduce_K_free G1 col1 hcol1 (isHFree_mono hG1G hK) with
    ⟨H, col, hHG1, hcol, hnoS3, he2⟩
  have hHG : H ≤ G := hHG1.trans hG1G
  by_cases hHe0 : H.edgeSet.ncard = 0
  · have : G.edgeSet.ncard = 0 := by omega
    rw [this, Nat.cast_zero]
    positivity
  let d := (H.edgeSet.ncard - 1) / n
  have hd_lt : Fintype.card (Fin n) * d < H.edgeSet.ncard := by
    rw [Fintype.card_fin]
    dsimp only [d]
    have := Nat.mul_div_le (H.edgeSet.ncard - 1) n
    omega
  have hd_le : H.edgeSet.ncard ≤ n * (d + 1) := by
    dsimp only [d]
    have := Nat.lt_mul_div_succ (H.edgeSet.ncard - 1) (by omega : 0 < n)
    omega
  rcases exists_min_degree_finset H d hd_lt with ⟨S, hSne, hdeg⟩
  have hd7 : d ^ 7 ≤ Kconst * n ^ 2 := by
    have := triple_min_deg_bound m hm H col hcol (girthAtLeast_mono hHG1 hg8_1) hnoS3
      (isHFree_mono hHG hHm) S hSne hdeg
    simpa [Fintype.card_fin, Kconst] using this
  have hKpow : Kconst ≤ Kconst ^ 7 := by
    calc Kconst = Kconst ^ 1 := (pow_one _).symm
      _ ≤ Kconst ^ 7 := Nat.pow_le_pow_right hK1 (by omega)
  have hd7' : d ^ 7 ≤ Kconst ^ 7 * n ^ 2 := hd7.trans (Nat.mul_le_mul_right _ hKpow)
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hKR : (0 : ℝ) < (Kconst : ℝ) := by exact_mod_cast (by omega : 0 < Kconst)
  have hdR : (d : ℝ) ≤ (Kconst : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 7) := by
    have hdiv : ((d : ℝ) / (Kconst : ℝ)) ^ 7 ≤ (n : ℝ) ^ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos hKR 7), mul_comm]
      exact_mod_cast hd7'
    have hr := rpow_bound_of_pow_le hnR (by omega) hdiv
    rwa [div_le_iff₀ hKR, mul_comm] at hr
  have h1R : (1 : ℝ) ≤ (Kconst : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 7) := by
    have ha : (1 : ℝ) ≤ (Kconst : ℝ) := by exact_mod_cast hK1
    have hb : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 7) := Real.one_le_rpow hn1R (by norm_num)
    nlinarith
  have hpow : (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 7) = (n : ℝ) ^ ((9 : ℝ) / 7) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hGe : G.edgeSet.ncard ≤ 2 ^ 18 * n * (d + 1) := by
    calc G.edgeSet.ncard ≤ 4 * H.edgeSet.ncard * 2 ^ 16 := by omega
      _ = 2 ^ 18 * H.edgeSet.ncard := by ring
      _ ≤ 2 ^ 18 * (n * (d + 1)) := Nat.mul_le_mul_left _ hd_le
      _ = 2 ^ 18 * n * (d + 1) := by ring
  have hGeR : (G.edgeSet.ncard : ℝ) ≤ (2 : ℝ) ^ 18 * (n : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast hGe
  have hCeq : C = (2 : ℝ) ^ 19 * (Kconst : ℝ) := by dsimp [C]; push_cast; ring
  rw [hCeq]
  nlinarith

end Compactness
