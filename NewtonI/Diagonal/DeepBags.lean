import NewtonI.Diagonal.Bags
import NewtonI.Outside.Deep
import CoulombR3.Section3.DiagonalExtension
import CoulombR3.Section3.DiagonalImpulse
import CoulombR3.Section3.ExternalBounds

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Append
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable {P : Ranks} {H : (Complete A.n).Subgraph} {i : Fin A.n}
variable {c B α ε : ℝ}
local notation "rk" => CoulombR3.Section3.exteriorRank

abbrev diagRules (c : ℝ) : Rules (Fin A.n) :=
  ⟨H, R.marked P.ν, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩

lemma matching_partner (h : R.DeepSet H) {x : Fin A.n} (hx : x ∈ H.verts) :
    ∃ y, H.Adj x y ∧ ∀ z, H.Adj x z → z = y := by
  obtain ⟨y, hy⟩ := h.covers x hx
  exact ⟨y, hy, fun z hz => h.matching x hx z y hz hy⟩

lemma matching_deg (h : R.DeepSet H) {x : Fin A.n} (hx : x ∈ H.verts) :
    subDeg H x = 1 := by
  obtain ⟨y, hy, hu⟩ := matching_partner (R := R) h hx
  unfold subDeg
  have : (Finset.univ.filter fun w => H.Adj x w) = {y} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu w, fun hw => hw ▸ hy⟩
  rw [this, Finset.card_singleton]

lemma matching_ncard (h : R.DeepSet H) :
    2 * H.edgeSet.ncard = H.verts.ncard := by
  have hs := degree_sum H
  have hdeg : ∑ v : Fin A.n, subDeg H v = H.verts.ncard := by
    have hsplit :
        ∑ v : Fin A.n, subDeg H v =
          ∑ v ∈ (Set.toFinite H.verts).toFinset, subDeg H v := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro v _ hv
      exact subDeg_eq_zero_of_not_mem H (by
        simpa [Set.Finite.mem_toFinset] using hv)
    rw [hsplit]
    have hone : ∀ v ∈ (Set.toFinite H.verts).toFinset, subDeg H v = 1 := by
      intro v hv
      exact matching_deg (R := R) h ((Set.Finite.mem_toFinset _).1 hv)
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (Set.ncard_eq_toFinset_card H.verts (Set.toFinite _)).symm
  have hedges : (edges H).card = H.edgeSet.ncard :=
    (Set.ncard_eq_toFinset_card H.edgeSet (Set.toFinite _)).symm
  rw [← hdeg, hs, hedges]

lemma matching_rank (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (h : R.DeepSet H) (hne : H.verts.Nonempty) :
    rk (R.marked P.ν) H = 0 := by
  have hcard := matching_ncard (R := R) h
  have hF : (H.edgeSet ∩ (R.marked P.ν : Set _)).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        exact (hp.free (show H.Adj x y from he.1) he.2).elim
    · intro he
      exact he.elim
  have hv : 2 ≤ H.verts.ncard := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy⟩ := h.covers x hx
    have hsub : ({x, y} : Set (Fin A.n)) ⊆ H.verts := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy.snd_mem
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair (H.adj_sub hy).ne] at this
  unfold CoulombR3.Section3.exteriorRank
  rw [hF, add_zero]
  refine Nat.sub_eq_zero_of_le ?_
  have := hcard
  omega

lemma deep_cross_free
    (hpairs : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (hdeep : R.DeepSet H) (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζs : P.ζ < 1/3 - 5 * R.L.nu)
    (hi : i ∈ H.verts) {j : Fin A.n} (hj : j ∉ H.verts) :
    s(i, j) ∉ R.marked P.ν := by
  have hij : i ≠ j := fun eq => hj (eq ▸ hi)
  obtain ⟨k, hk⟩ := hdeep.covers i hi
  have hne : s(i, j) ≠ s(i, k) := by
    intro eq
    have : j = k := by
      rcases Sym2.eq_iff.mp eq with h|h
      · exact h.2
      · exact (hij h.2.symm).elim
    exact hj (this ▸ hk.snd_mem)
  have hw := hpairs.low hk (Or.inl rfl) hij hne
  intro hm
  have hfuse : R.G.fuse R.L (R.label s(i, j)) := by
    change R.G.Q (R.label s(i, j)) ≤ R.N^(-(1/3:ℝ)+R.L.nu)
    have := (Finset.mem_filter.mp hm).2.2
    rwa [hν] at this
  have hbig := R.G.fuse_weight R.L (R.sizes s) hfuse
  have hlow : R.eventW s(i, j) ≤ R.N^P.ζ := hw
  have hlt : R.N^P.ζ < R.N^(1/3 - 5*R.L.nu) :=
    Real.rpow_lt_rpow_of_exponent_lt R.G.N_one hζs
  have : R.eventW s(i, j) = R.G.w (R.label s(i, j)) := rfl
  exact (hlt.trans_le (this ▸ hbig)).not_ge hlow

lemma matching_walk_short (h : R.DeepSet H) {a b : Fin A.n}
    {P : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (simple : P.IsPath) (inside : P.toSubgraph ≤ H) : P.length ≤ 1 := by
  by_contra hlen
  have h2 : 2 ≤ P.length := Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hlen)
  cases P with
  | nil => simp at h2
  | cons hab Q =>
    cases Q with
    | nil => simp [Walk.length_cons] at h2
    | cons hbc R =>
      rename_i c d
      have hadjA : H.Adj a c := inside.2 (by
        rw [Walk.adj_toSubgraph_iff_mem_edges]
        simp [Walk.edges_cons])
      have hadjB : H.Adj c d := inside.2 (by
        rw [Walk.adj_toSubgraph_iff_mem_edges]
        simp [Walk.edges_cons])
      have hne : a ≠ d := by
        intro eq
        have hmem : a ∈ (Walk.cons hbc R).support := by
          simp [Walk.support_cons, eq]
        exact (List.nodup_cons.mp simple.support_nodup).1 hmem
      exact hne (h.matching c hadjA.snd_mem a d hadjA.symm hadjB)

lemma exists_part_pos (_hm : 0 < blockCount R.N) (e : PairId A.n) :
    ∃ l : Fin (blockCount R.N), 0 < R.partW e l := by
  have hsum := R.part_sum e
  have hpos := R.event_pos e
  by_contra h
  push Not at h
  have hz : ∑ l, R.partW e l ≤ 0 :=
    Finset.sum_nonpos fun l _ => h l
  linarith

lemma deep_range (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (h : R.DeepSet H) (hne : H.verts.Nonempty)
    (hc : 0 < c) (hN : 1 < R.N) :
    RangeData (R.diagRules (P := P) (H := H) c) P.r := by
  refine ⟨P.hk, P.hd, P.hu, rfl, ?_, Nat.ceil_pos.mpr (mul_pos hc (Real.log_pos hN))⟩
  have hr := matching_rank (R := R) (P := P) hp h hne
  have hg : 0 < P.g :=
    lt_trans (lt_of_lt_of_le (by decide : (0 : ℕ) < 10) P.hk) P.range.1
  simpa [diagRules, hr] using hg

lemma along_pair (h : R.DeepSet H) {a b : Fin A.n}
    {J : Family (Fin A.n)} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (tr : Along (R.diagRules (P := P) (H := H) c) J Q) :
    ∃ u v, H.Adj u v ∧ a ∈ ({u, v} : Set _) ∧ b ∈ ({u, v} : Set _) ∧
      ∀ x ∈ Q.support, x = u ∨ x = v := by
  have hlen := matching_walk_short (R := R) h tr.simple tr.inside
  have ha : a ∈ H.verts := tr.old a (by simp)
  obtain ⟨u, hu, huu⟩ := matching_partner (R := R) h ha
  have hshort : Q.length = 0 ∨ Q.length = 1 := by omega
  rcases hshort with h0 | h1
  · have hab : a = b := by
      cases Q with
      | nil => rfl
      | cons _ _ => simp [Walk.length_cons] at h0
    refine ⟨a, u, hu, by simp, ?_, ?_⟩
    · simp [hab]
    · intro x hx
      have : x = a := by
        cases Q with
        | nil => simpa [Walk.support_nil] using hx
        | cons _ _ => simp [Walk.length_cons] at h0
      exact .inl this
  · cases Q with
    | nil => simp at h1
    | cons hab Q' =>
      cases Q' with
      | cons _ _ => simp [Walk.length_cons] at h1
      | nil =>
        have hadj : H.Adj a b := tr.inside.2 (by
          rw [Walk.adj_toSubgraph_iff_mem_edges]
          simp [Walk.edges_cons])
        refine ⟨a, b, hadj, by simp, by simp, ?_⟩
        intro x hx
        simpa [Walk.support_cons, Walk.support_nil] using hx

lemma nil_outer_star {a : Fin A.n}
    {J : Family (Fin A.n)}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    {e : Sym2 (Fin A.n)}
    (he : e ∈ (outer (R.diagRules (P := P) (H := H) c) J : Set _)) :
    ∃ j ∉ H.verts, e = s(a, j) := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases tr.crossing x y (Finset.mem_coe.1 he) with h | h
    · have hx : x = a := by simpa [Walk.support_nil] using h.1
      exact ⟨y, h.2, by simp [hx]⟩
    · have hy : y = a := by simpa [Walk.support_nil] using h.1
      exact ⟨x, h.2, by rw [hy, Sym2.eq_swap]⟩

lemma threshold_zero : rankThreshold P.K P.δ 0 = 1 + P.δ := by
  unfold rankThreshold
  have : 0 ≤ P.K := Nat.zero_le _
  simp [this]

lemma threshold_drop (ht : P.Tilt α) {j : ℕ} (hj : j ≤ P.r) :
    rankThreshold P.K P.δ j ≤ 1 + P.δ - α * j := by
  induction j with
  | zero =>
    simp [threshold_zero (P := P)]
  | succ j ih =>
    have hj' : j < P.r := Nat.lt_of_succ_le hj
    have hgap := ht.2.2 j hj'
    have ih' := ih (Nat.le_of_succ_le hj)
    have : rankThreshold P.K P.δ (j+1) <
        rankThreshold P.K P.δ j - α := by linarith
    have := this.le.trans (sub_le_sub_right ih' α)
    have hcast : (↑(j + 1) : ℝ) = ↑j + 1 := by simp
    rw [hcast]
    linarith

lemma nil_bag_rank
    (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (hdeep : R.DeepSet H) (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζs : P.ζ < 1/3 - 5 * R.L.nu)
    {a : Fin A.n} (ha : a ∈ H.verts)
    {J : Family (Fin A.n)} {n j : ℕ}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    {D : Family (Fin A.n)} (hD : D ∈ bags (R.diagRules (P := P) (H := H) c) J n j) :
    j = 0 := by
  obtain ⟨_, hcard, hrank⟩ := mem_bags hD
  have hsub : ∀ e, e ∈ (D : Set (Sym2 (Fin A.n))) →
      e ∈ (outer (R.diagRules (P := P) (H := H) c) J : Set _) := by
    intro e he
    exact Finset.mem_coe.2
      ((Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1) (Finset.mem_coe.1 he))
  have hH : rk (R.marked P.ν) H = 0 :=
    matching_rank (R := R) (P := P) hp hdeep ⟨a, ha⟩
  have hsubJ : D ⊆ J := by
    intro e he
    have hout : e ∈ (Diagonal.outer (R.diagRules (P := P) (H := H) c) J : Set _) :=
      hsub e (Finset.mem_coe.2 he)
    have : e ∈ J ∧ e ∉ edges H := by
      simpa [Diagonal.outer, Finset.mem_coe, Finset.mem_sdiff, diagRules] using hout
    exact this.1
  have hstar : ∀ e ∈ (D : Set _), ∃ j ∉ H.verts, e = s(a, j) := fun e he =>
    nil_outer_star (R := R) (P := P) tr (hsub e he)
  have : Nonempty (Fin A.n) := ⟨a⟩
  choose! f hf using hstar
  have hinj : Set.InjOn f ↑D := by
    intro e1 h1 e2 h2 eq
    rw [(hf e1 h1).2, (hf e2 h2).2, eq]
  let G := H ⊔ pack D
  have hE : G.edgeSet.ncard = H.edgeSet.ncard + D.card := by
    have hpE := pack_edges tr hsubJ
    rw [Subgraph.edgeSet_sup, hpE, Set.ncard_union_eq]
    · rw [Set.ncard_coe_finset, hcard]
    · refine Set.disjoint_left.mpr ?_
      intro e heH heD
      have hout : e ∈ (Diagonal.outer (R.diagRules (P := P) (H := H) c) J : Set _) :=
        hsub e heD
      have : e ∈ J ∧ e ∉ edges H := by
        simpa [Diagonal.outer, Finset.mem_coe, Finset.mem_sdiff, diagRules] using hout
      exact this.2 ((Set.Finite.mem_toFinset _).2 heH)
  have hV : G.verts.ncard = H.verts.ncard + D.card := by
    have himg : ∀ x ∈ (D.image f : Set _), x ∈ G.verts := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.1 hx)
      refine Or.inr ?_
      refine ⟨a, ?_, ?_⟩
      · change s(f e, a) ∈ (D : Set _)
        rw [Sym2.eq_swap, ← (hf e (Finset.mem_coe.2 he)).2]
        exact he
      · exact fun h => (hf e (Finset.mem_coe.2 he)).1 (h ▸ ha)
    have hdisj : Disjoint H.verts (D.image f : Set _) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx hx'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.1 hx')
      exact (hf e (Finset.mem_coe.2 he)).1 hx
    have hsubV : G.verts ⊆ H.verts ∪ (D.image f : Set _) := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · obtain ⟨w, hw, _⟩ := hx
        have he : s(x, w) ∈ (D : Set _) := hw
        have := (hf (s(x, w)) he).2
        have hmem : x ∈ s(a, f s(x, w)) := by
          rw [← this]
          exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 hmem with hxa | hxf
        · exact Or.inl (hxa ▸ ha)
        · refine Or.inr ?_
          rw [hxf]
          exact Finset.mem_coe.2
            (Finset.mem_image.mpr ⟨s(x, w), Finset.mem_coe.1 he, rfl⟩)
    have hsup : H.verts ∪ (D.image f : Set _) ⊆ G.verts := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact himg x hx
    have heq : G.verts = H.verts ∪ (D.image f : Set _) :=
      Set.Subset.antisymm hsubV hsup
    rw [heq, Set.ncard_union_eq hdisj, Set.ncard_coe_finset,
      Finset.card_image_of_injOn hinj, hcard]
  have hF : (G.edgeSet ∩ (R.marked P.ν : Set _)).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext e
    constructor
    · intro he
      have hpE := pack_edges tr hsubJ
      have heG : e ∈ H.edgeSet ∪ (D : Set _) := by
        simpa [G, Subgraph.edgeSet_sup, hpE] using he.1
      rcases heG with heH | heD
      · induction e using Sym2.ind with
        | _ x y => exact (hp.free (show H.Adj x y from heH) he.2).elim
      · obtain ⟨j', hj', heq⟩ :=
          nil_outer_star (R := R) (P := P) tr (hsub e heD)
        subst heq
        exact (deep_cross_free (R := R) (P := P) hp hdeep s hν hζs ha hj' he.2).elim
    · intro he
      exact he.elim
  have hGr : rk (R.marked P.ν) G = 0 := by
    unfold CoulombR3.Section3.exteriorRank
    rw [hE, hV, hF, add_zero]
    have hcardH := matching_ncard (R := R) hdeep
    have hv : 2 ≤ H.verts.ncard := by
      obtain ⟨y, hy⟩ := hdeep.covers a ha
      have hsub' : ({a, y} : Set (Fin A.n)) ⊆ H.verts := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ha
        · exact hy.snd_mem
      have := Set.ncard_le_ncard hsub' (Set.toFinite _)
      rwa [Set.ncard_pair (H.adj_sub hy).ne] at this
    omega
  have hrank' : edgeRank (R.diagRules (P := P) (H := H) c) D =
      exteriorRank (R.marked P.ν) H + j := hrank
  have hpr := pack_rank tr hsubJ
  simp [diagRules] at hpr hrank'
  rw [← hpr, hGr, hH] at hrank'
  omega

lemma rate_nil (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (hdeep : R.DeepSet H) (hne : H.verts.Nonempty) (he : 0 < ε) :
    Exterior.rate (R.diagRules (P := P) (H := H) c) true ε α 0 = 2 * ε := by
  have hH := matching_rank (R := R) (P := P) hp hdeep hne
  have ht : ¬ rankStop (R.diagRules (P := P) (H := H) c) true 0 := by
    intro hs
    have : rankThreshold P.K P.δ (0 + 0) ≤ -60 := by
      simpa [rankStop, base, diagRules, hH] using hs
    have ht0 := threshold_zero (P := P)
    have : (0 : ℝ) < 1 + P.δ := by linarith [P.hd]
    linarith
  simp [Exterior.rate, ht]

theorem deep_nil_bags_zero
    (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (hdeep : R.DeepSet H) (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζs : P.ζ < 1/3 - 5 * R.L.nu)
    {a : Fin A.n} (ha : a ∈ H.verts)
    {J : Family (Fin A.n)}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    (hc : 0 < c) (he : 0 < ε) (hN : 1 < R.N)
    {j : ℕ} (hj : j ≤ P.r) :
    ∑ D ∈ bags (R.diagRules (P := P) (H := H) c) J 0 j, ∏ e ∈ D, R.eventW e ≤
      Real.exp (203 * (0 : ℝ) / c) *
        R.N ^ Exterior.rate (R.diagRules (P := P) (H := H) c) true ε α j := by
  by_cases hj0 : j = 0
  · subst hj0
    have hbag : bags (R.diagRules (P := P) (H := H) c) J 0 0 = {∅} := by
      ext D
      simp only [bags, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · intro h
        exact Finset.card_eq_zero.1 h.2.1
      · intro h
        subst h
        refine ⟨Finset.empty_subset _, rfl, ?_⟩
        have := rank_empty (R.diagRules (P := P) (H := H) c)
        simpa [diagRules, matching_rank (R := R) (P := P) hp hdeep ⟨a, ha⟩] using this
    rw [hbag, Finset.sum_singleton, Finset.prod_empty, rate_nil (R := R) hp hdeep ⟨a, ha⟩ he]
    have : (1 : ℝ) ≤ R.N ^ (2 * ε) :=
      Real.one_le_rpow hN.le (by linarith)
    simpa using this
  · have hempty : bags (R.diagRules (P := P) (H := H) c) J 0 j = ∅ := by
      ext D
      constructor
      · intro hD
        exact (hj0 (nil_bag_rank (R := R) (P := P) hp hdeep s hν hζs ha tr hD)).elim
      · intro hD
        cases hD
    rw [hempty, Finset.sum_empty]
    positivity

def pairSub {a a' : Fin A.n} (ha : H.Adj a a') : (Complete A.n).Subgraph :=
  (Complete A.n).subgraphOfAdj (H.adj_sub ha)

lemma pairSub_edge {a a' : Fin A.n} (ha : H.Adj a a') :
    (pairSub (H := H) ha).edgeSet = {s(a, a')} :=
  edgeSet_subgraphOfAdj (H.adj_sub ha)

lemma pairSub_connected {a a' : Fin A.n} (ha : H.Adj a a') :
    (pairSub (H := H) ha).Connected :=
  Subgraph.subgraphOfAdj_connected (H.adj_sub ha)

lemma pairSub_acyclic {a a' : Fin A.n} (ha : H.Adj a a') :
    (pairSub (H := H) ha).coe.IsAcyclic :=
  (IsTree.coe_subgraphOfAdj (H.adj_sub ha)).isAcyclic

def pairStamp {a a' : Fin A.n} (ha : H.Adj a a')
    (l : Fin (blockCount R.N)) :
    StampedSubgraph (Complete A.n) (Fin (blockCount R.N)) :=
  stampedOfFun (pairSub (H := H) ha) (fun _ => l)

lemma pairStamp_connected {a a' : Fin A.n} (ha : H.Adj a a')
    (l : Fin (blockCount R.N)) :
    (pairStamp (R := R) (H := H) ha l).IsConnected :=
  pairSub_connected (H := H) ha

lemma pairStamp_count {a a' : Fin A.n} (ha : H.Adj a a')
    (l : Fin (blockCount R.N)) :
    edgeCount (pairStamp (R := R) (H := H) ha l) = 1 := by
  change (pairSub (H := H) ha).edgeSet.ncard = 1
  rw [pairSub_edge, Set.ncard_singleton]

lemma pairStamp_var {a a' : Fin A.n} (ha : H.Adj a a')
    (l : Fin (blockCount R.N)) :
    stampVariation (pairStamp (R := R) (H := H) ha l) ≤ 2 := by
  have := stampVariation_le_two_mul_edgeCount (pairStamp (R := R) (H := H) ha l)
  rw [pairStamp_count (R := R) (H := H) ha l] at this
  norm_num at this
  exact this

lemma exists_max_part (hm : 0 < blockCount R.N) (e : PairId A.n) :
    ∃ l : Fin (blockCount R.N), ∀ l', R.partW e l' ≤ R.partW e l := by
  have : Nonempty (Fin (blockCount R.N)) := ⟨⟨0, hm⟩⟩
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (blockCount R.N)))
    (R.partW e) Finset.univ_nonempty
  exact ⟨l, fun l' => hl l' (Finset.mem_univ _)⟩

lemma max_part_ge (hm : 0 < blockCount R.N) {e : PairId A.n}
    {l : Fin (blockCount R.N)} (hl : ∀ l', R.partW e l' ≤ R.partW e l) :
    R.eventW e ≤ (blockCount R.N : ℝ) * R.partW e l := by
  have hle := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (blockCount R.N)))
    (R.partW e) (R.partW e l) (fun l' _ => hl l')
  rw [R.part_sum e, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact hle

lemma pairStamp_weight_pos {a a' : Fin A.n} (ha : H.Adj a a')
    {l : Fin (blockCount R.N)} (hl : 0 < R.partW s(a, a') l)
    (hM : 0 < R.N^P.ζ) (_hc : 0 < c) (_hB : 0 < B) (_hN : 1 < R.N) :
    0 < R.paperWeight P c B
      ⟨pairStamp (R := R) (H := H) ha l, pairStamp_connected (R := R) (H := H) ha l⟩ := by
  change 0 < weightP (R.N^P.ζ) c B (Real.log R.N) R.eventW R.partW
    ⟨pairStamp (R := R) (H := H) ha l, pairStamp_connected (R := R) (H := H) ha l⟩
  unfold weightP
  have hcap : capFactor (R.N^P.ζ) R.eventW (pairStamp (R := R) (H := H) ha l).sub = 1 :=
    capFactor_eq_one_of_isAcyclic hM R.eventW _ (pairSub_acyclic (H := H) ha)
      (fun e _ => (R.event_pos e).le)
  have hprod : edgeWeightProd R.partW (pairStamp (R := R) (H := H) ha l) =
      R.partW s(a, a') l := by
    unfold edgeWeightProd
    have hE : edgeFinset (pairStamp (R := R) (H := H) ha l) = {s(a, a')} := by
      ext e
      rw [CoulombR3.Section2.mem_edgeFinset, Finset.mem_singleton]
      change e ∈ (pairSub (H := H) ha).edgeSet ↔ e = s(a, a')
      rw [pairSub_edge (H := H) ha, Set.mem_singleton_iff]
    rw [hE, Finset.prod_singleton]
    simp [pairStamp, stampedOfFun, pairSub_edge (H := H) ha]
  rw [hcap, hprod]
  exact mul_pos (mul_pos (Real.exp_pos _) zero_lt_one) hl

lemma star_pack_cover {a : Fin A.n} (ha : a ∈ H.verts)
    {J D : Family (Fin A.n)}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    (hD : D ⊆ Diagonal.outer (R.diagRules (P := P) (H := H) c) J)
    (hne : D.Nonempty) :
    ∀ v ∈ (pack D).verts, ∃ w, (pack D).Adj v w := by
  intro v hv
  obtain ⟨w, hw, _⟩ := hv
  obtain ⟨j, hj, heq⟩ := nil_outer_star (R := R) (P := P) tr
    (Finset.mem_coe.2 (hD (Finset.mem_coe.2 hw)))
  have hmem : v = a ∨ v = j := by
    have : v ∈ s(a, j) := by
      rw [← heq]
      exact Sym2.mem_mk_left _ _
    rwa [Sym2.mem_iff] at this
  have hneaj : a ≠ j := fun h => hj (h ▸ ha)
  have hadj : (pack D).Adj a j := by
    refine ⟨?_, hneaj⟩
    rw [← heq]
    exact Finset.mem_coe.2 hw
  rcases hmem with h | h
  · rw [h]
    exact ⟨j, hadj⟩
  · rw [h]
    exact ⟨a, hadj.symm⟩

lemma pairSub_verts {a a' : Fin A.n} (ha : H.Adj a a') :
    (pairSub (H := H) ha).verts = {a, a'} := by
  simp [pairSub, subgraphOfAdj_verts]

lemma pairSub_ncard {a a' : Fin A.n} (ha : H.Adj a a') :
    (pairSub (H := H) ha).verts.ncard = 2 := by
  rw [pairSub_verts (H := H) ha, Set.ncard_pair (H.adj_sub ha).ne]

lemma pairStamp_rank {a a' : Fin A.n} (ha : H.Adj a a')
    (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (l : Fin (blockCount R.N)) :
    stampedRank (R.marked P.ν) (pairStamp (R := R) (H := H) ha l) = 0 := by
  have hfree : s(a, a') ∉ R.marked P.ν := hp.free ha
  have hF : distinguishedCount (R.marked P.ν) (pairStamp (R := R) (H := H) ha l) = 0 := by
    unfold distinguishedCount
    change ((pairSub (H := H) ha).edgeSet ∩ (R.marked P.ν : Set _)).ncard = 0
    rw [pairSub_edge (H := H) ha]
    simp [hfree]
  have hE : edgeCount (pairStamp (R := R) (H := H) ha l) = 1 :=
    pairStamp_count (R := R) (H := H) ha l
  have hV : vertexCount (pairStamp (R := R) (H := H) ha l) = 2 := by
    change (pairSub (H := H) ha).verts.ncard = 2
    exact pairSub_ncard (H := H) ha
  unfold stampedRank
  rw [hE, hV, hF]

lemma pack_cover {a : Fin A.n}
    {J D : Family (Fin A.n)}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    (hDJ : D ⊆ J) :
    ∀ v ∈ (pack D).verts, ∃ w, (pack D).Adj v w := by
  intro v hv
  obtain ⟨w, hw, hne⟩ := hv
  exact ⟨w, hw, hne⟩

lemma nil_pack_verts {a : Fin A.n} (ha : a ∈ H.verts)
    {J D : Family (Fin A.n)}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    (hD : D ⊆ Diagonal.outer (R.diagRules (P := P) (H := H) c) J)
    (hne : D.Nonempty) :
    a ∈ (pack D).verts ∧
      ∀ v ∈ (pack D).verts, v = a ∨ v ∉ H.verts := by
  have hDJ : D ⊆ J := by
    intro e he
    have hout : e ∈ (Diagonal.outer (R.diagRules (P := P) (H := H) c) J : Set _) :=
      Finset.mem_coe.2 (hD he)
    have : e ∈ J ∧ e ∉ edges H := by
      simpa [Diagonal.outer, Finset.mem_coe, Finset.mem_sdiff, diagRules] using hout
    exact this.1
  constructor
  · obtain ⟨e, he⟩ := hne
    obtain ⟨j, hj, heq⟩ := nil_outer_star (R := R) (P := P) tr
      (Finset.mem_coe.2 (hD (Finset.mem_coe.2 he)))
    refine ⟨j, ?_, fun h => hj (h ▸ ha)⟩
    rw [← heq]
    exact Finset.mem_coe.2 he
  · intro v hv
    obtain ⟨w, hw, _⟩ := hv
    obtain ⟨j, hj, heq⟩ := nil_outer_star (R := R) (P := P) tr
      (Finset.mem_coe.2 (hD (Finset.mem_coe.2 hw)))
    have : v ∈ s(a, j) := by
      rw [← heq]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (h ▸ hj)

lemma nil_union_rank {a a' : Fin A.n} (ha : a ∈ H.verts) (hadj : H.Adj a a')
    (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (hdeep : R.DeepSet H) (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζs : P.ζ < 1/3 - 5 * R.L.nu)
    {J D : Family (Fin A.n)} {n : ℕ}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    (hD : D ⊆ Diagonal.outer (R.diagRules (P := P) (H := H) c) J)
    (hcard : D.card = n) (hne : D.Nonempty) :
    rk (R.marked P.ν) (pairSub (H := H) hadj ⊔ pack D) = 0 := by
  have hDJ : D ⊆ J := by
    intro e he
    have hout : e ∈ (Diagonal.outer (R.diagRules (P := P) (H := H) c) J : Set _) :=
      Finset.mem_coe.2 (hD he)
    have : e ∈ J ∧ e ∉ edges H := by
      simpa [Diagonal.outer, Finset.mem_coe, Finset.mem_sdiff, diagRules] using hout
    exact this.1
  have hpE := pack_edges tr hDJ
  have hdisj : Disjoint (pairSub (H := H) hadj).edgeSet (pack D).edgeSet := by
    rw [pairSub_edge (H := H) hadj, hpE]
    refine Set.disjoint_singleton_left.2 ?_
    intro hmem
    have hout : s(a, a') ∈ (Diagonal.outer (R.diagRules (P := P) (H := H) c) J : Set _) :=
      Finset.mem_coe.2 (hD (Finset.mem_coe.1 hmem))
    obtain ⟨j, hj, heq⟩ := nil_outer_star (R := R) (P := P) tr hout
    have : a' = j := by
      rcases Sym2.eq_iff.1 heq with h | h
      · exact h.2
      · exact (H.adj_sub hadj).ne h.2.symm |>.elim
    exact hj (this ▸ hadj.snd_mem)
  have hE : ((pairSub (H := H) hadj ⊔ pack D).edgeSet).ncard = 1 + n := by
    rw [Subgraph.edgeSet_sup, Set.ncard_union_eq hdisj, pairSub_edge, Set.ncard_singleton,
      hpE, Set.ncard_coe_finset, hcard]
  have hstar : ∀ e ∈ (D : Set _), ∃ j ∉ H.verts, e = s(a, j) := fun e he =>
    nil_outer_star (R := R) (P := P) tr (Finset.mem_coe.2 (hD (Finset.mem_coe.1 he)))
  have : Nonempty (Fin A.n) := ⟨a⟩
  choose! f hf using hstar
  have hinj : Set.InjOn f ↑D := by
    intro e he e' he' eq
    have heq := (hf e he).2
    have heq' := (hf e' he').2
    rw [heq, heq', eq]
  have himg : (D.image f : Set _) = (pack D).verts \ {a} := by
    ext v
    constructor
    · intro hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      obtain ⟨hj, heq⟩ := hf e (Finset.mem_coe.2 he)
      constructor
      · refine ⟨a, ?_, fun h => hj (h ▸ ha)⟩
        have : s(f e, a) = e :=
          (Sym2.eq_swap (a := f e) (b := a)).trans heq.symm
        rw [this]
        exact Finset.mem_coe.2 he
      · intro h
        exact hj ((Set.mem_singleton_iff.1 h) ▸ ha)
    · intro hv
      obtain ⟨hvP, hva⟩ := hv
      obtain ⟨w, hw, _⟩ := hvP
      obtain ⟨j, hj, heq⟩ := nil_outer_star (R := R) (P := P) tr
        (Finset.mem_coe.2 (hD (Finset.mem_coe.2 hw)))
      have hvj : v = j := by
        have : v ∈ s(a, j) := by
          rw [← heq]
          exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 this with h | h
        · exact (hva h).elim
        · exact h
      have hs : s(a, j) ∈ D := by
        have : s(v, w) ∈ D := Finset.mem_coe.1 hw
        rwa [heq] at this
      have hfj : f s(a, j) = j := by
        have heq' := (hf s(a, j) (Finset.mem_coe.2 hs)).2
        rcases Sym2.eq_iff.1 heq' with h | h
        · exact h.2.symm
        · exact ( (hf s(a, j) (Finset.mem_coe.2 hs)).1 (h.1 ▸ ha)).elim
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨s(a, j), hs, ?_⟩)
      rw [hvj, hfj]
  have hV : ((pairSub (H := H) hadj ⊔ pack D).verts).ncard = 2 + n := by
    have hverts : (pairSub (H := H) hadj ⊔ pack D).verts =
        ({a, a'} : Set _) ∪ (D.image f : Set _) := by
      rw [Subgraph.verts_sup, pairSub_verts (H := H) hadj]
      ext v
      constructor
      · intro hv
        rcases hv with hv | hv
        · exact Or.inl hv
        · have := (nil_pack_verts (R := R) (P := P) ha tr hD hne).2 v hv
          rcases this with h | h
          · exact Or.inl (Or.inl h)
          · refine Or.inr ?_
            rw [himg]
            exact ⟨hv, fun hva => h (hva ▸ ha)⟩
      · intro hv
        rcases hv with hv | hv
        · exact Or.inl hv
        · refine Or.inr ?_
          rw [himg] at hv
          exact hv.1
    have hdisjV : Disjoint ({a, a'} : Set (Fin A.n)) (D.image f : Set _) := by
      refine Set.disjoint_left.2 ?_
      intro v hv hv'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv')
      have hj := (hf e (Finset.mem_coe.2 he)).1
      rcases hv with h | h
      · exact hj (h ▸ ha)
      · exact hj (h ▸ hadj.snd_mem)
    rw [hverts, Set.ncard_union_eq hdisjV, Set.ncard_pair (H.adj_sub hadj).ne,
      Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hcard]
  have hF : (((pairSub (H := H) hadj ⊔ pack D).edgeSet) ∩
      (R.marked P.ν : Set _)).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext e
    constructor
    · intro he
      have heU : e ∈ (pairSub (H := H) hadj).edgeSet ∪ (pack D).edgeSet := by
        simpa [Subgraph.edgeSet_sup] using he.1
      rcases heU with heP | heD
      · rw [pairSub_edge (H := H) hadj, Set.mem_singleton_iff] at heP
        subst heP
        exact (hp.free hadj he.2).elim
      · rw [hpE] at heD
        obtain ⟨j, hj, heq⟩ :=
          nil_outer_star (R := R) (P := P) tr
            (Finset.mem_coe.2 (hD (Finset.mem_coe.1 heD)))
        subst heq
        exact (deep_cross_free (R := R) (P := P) hp hdeep s hν hζs ha hj he.2).elim
    · intro he
      exact he.elim
  unfold CoulombR3.Section3.exteriorRank
  rw [hE, hV, hF, add_zero]
  omega

lemma extension_le_rankSum {m : ℕ}
    {W : ConnStampedSubgraph (Complete A.n) (Fin m) → ℝ}
    (hW : ∀ X, 0 ≤ W X)
    {Hstamp : ConnStampedSubgraph (Complete A.n) (Fin m)}
    (hpos : 0 < W Hstamp) (limit j : ℕ) :
    extensionWeight (R.marked P.ν) W limit Hstamp j ≤
      rankSum (R.marked P.ν) W
        (stampedRank (R.marked P.ν) Hstamp.1 + j) / W Hstamp := by
  classical
  unfold extensionWeight rankSum
  have hsum :
      (∑ X : ConnStampedSubgraph (Complete A.n) (Fin m),
        if (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) ≤
              (X : StampedSubgraph (Complete A.n) (Fin m)) ∧
            edgeCount (X : StampedSubgraph (Complete A.n) (Fin m)) ≤ limit ∧
            stampedRank (R.marked P.ν) (X : StampedSubgraph (Complete A.n) (Fin m)) =
              stampedRank (R.marked P.ν) (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) + j
        then W X else 0) ≤
      ∑ X : ConnStampedSubgraph (Complete A.n) (Fin m),
        if stampedRank (R.marked P.ν) (X : StampedSubgraph (Complete A.n) (Fin m)) =
            stampedRank (R.marked P.ν) (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) + j
        then W X else 0 := by
    refine Finset.sum_le_sum fun X _ => ?_
    split_ifs with hX hR hR
    · exact le_rfl
    · exact (hR hX.2.2).elim
    · exact hW X
    · exact le_rfl
  have hdiv :
      (∑ X : ConnStampedSubgraph (Complete A.n) (Fin m),
        if (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) ≤
              (X : StampedSubgraph (Complete A.n) (Fin m)) ∧
            edgeCount (X : StampedSubgraph (Complete A.n) (Fin m)) ≤ limit ∧
            stampedRank (R.marked P.ν) (X : StampedSubgraph (Complete A.n) (Fin m)) =
              stampedRank (R.marked P.ν) (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) + j
        then W X / W Hstamp else 0) =
      (∑ X : ConnStampedSubgraph (Complete A.n) (Fin m),
        if (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) ≤
              (X : StampedSubgraph (Complete A.n) (Fin m)) ∧
            edgeCount (X : StampedSubgraph (Complete A.n) (Fin m)) ≤ limit ∧
            stampedRank (R.marked P.ν) (X : StampedSubgraph (Complete A.n) (Fin m)) =
              stampedRank (R.marked P.ν) (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) + j
        then W X else 0) / W Hstamp := by
    have hterm : ∀ X : ConnStampedSubgraph (Complete A.n) (Fin m),
        (if (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) ≤
              (X : StampedSubgraph (Complete A.n) (Fin m)) ∧
            edgeCount (X : StampedSubgraph (Complete A.n) (Fin m)) ≤ limit ∧
            stampedRank (R.marked P.ν) (X : StampedSubgraph (Complete A.n) (Fin m)) =
              stampedRank (R.marked P.ν) (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) + j
          then W X / W Hstamp else 0) =
        (if (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) ≤
              (X : StampedSubgraph (Complete A.n) (Fin m)) ∧
            edgeCount (X : StampedSubgraph (Complete A.n) (Fin m)) ≤ limit ∧
            stampedRank (R.marked P.ν) (X : StampedSubgraph (Complete A.n) (Fin m)) =
              stampedRank (R.marked P.ν) (Hstamp : StampedSubgraph (Complete A.n) (Fin m)) + j
          then W X else 0) / W Hstamp := by
      intro X
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun X _ => hterm X, Finset.sum_div]
  rw [hdiv]
  exact div_le_div_of_nonneg_right hsum hpos.le

lemma pairStamp_weight_ge {a a' : Fin A.n} (ha : H.Adj a a')
    (hm : 0 < blockCount R.N)
    {l : Fin (blockCount R.N)} (hl : ∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l)
    (hM : 0 < R.N^P.ζ) :
    Real.exp (-penaltyS c B (Real.log R.N) (pairStamp (R := R) (H := H) ha l)) *
        (R.eventW s(a, a') / (blockCount R.N : ℝ)) ≤
      R.paperWeight P c B
        ⟨pairStamp (R := R) (H := H) ha l, pairStamp_connected (R := R) (H := H) ha l⟩ := by
  have hcap : capFactor (R.N^P.ζ) R.eventW (pairStamp (R := R) (H := H) ha l).sub = 1 :=
    capFactor_eq_one_of_isAcyclic hM R.eventW _ (pairSub_acyclic (H := H) ha)
      (fun e _ => (R.event_pos e).le)
  have hprod : edgeWeightProd R.partW (pairStamp (R := R) (H := H) ha l) =
      R.partW s(a, a') l := by
    unfold edgeWeightProd
    have hE : edgeFinset (pairStamp (R := R) (H := H) ha l) = {s(a, a')} := by
      ext e
      rw [CoulombR3.Section2.mem_edgeFinset, Finset.mem_singleton]
      change e ∈ (pairSub (H := H) ha).edgeSet ↔ e = s(a, a')
      rw [pairSub_edge (H := H) ha, Set.mem_singleton_iff]
    rw [hE, Finset.prod_singleton]
    simp [pairStamp, stampedOfFun, pairSub_edge (H := H) ha]
  have hpart := max_part_ge (R := R) hm hl
  have hmpos : (0 : ℝ) < blockCount R.N := Nat.cast_pos.2 hm
  have hdiv : R.eventW s(a, a') / (blockCount R.N : ℝ) ≤ R.partW s(a, a') l :=
    (div_le_iff₀ hmpos).2 (by rwa [mul_comm] at hpart)
  change _ ≤ weightP (R.N^P.ζ) c B (Real.log R.N) R.eventW R.partW _
  unfold weightP
  rw [hcap, hprod]
  have hexp : 0 ≤ Real.exp (-penaltyS c B (Real.log R.N)
      (pairStamp (R := R) (H := H) ha l)) := (Real.exp_pos _).le
  simpa [mul_assoc] using
    mul_le_mul_of_nonneg_left hdiv hexp

theorem deep_nil_bags_pos
    (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (hdeep : R.DeepSet H) (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζs : P.ζ < 1/3 - 5 * R.L.nu)
    (hr : R.rankControl P c B)
    {a : Fin A.n} (ha : a ∈ H.verts)
    {J : Family (Fin A.n)}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    (hc : 0 < c) (hB : 0 < B) (he : 0 < ε) (hN : 1 < R.N)
    (hm : 0 < blockCount R.N)
    (hbig : 200 * B * (48 * (1 + (P.r : ℝ))) + (48 * (1 + (P.r : ℝ)))^2 ≤ ε * B^2)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hsmall : (n : ℝ) ≤ 2 * c * Real.log R.N)
    (hsize : (1 : ℝ) ≤ 100 * c * Real.log R.N)
    (hvarB : (2 : ℝ) ≤ 100 * B)
    (hlim : 1 + n ≤ ⌊300 * c * Real.log R.N⌋₊)
    (hhigh : ∀ {a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
      (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
      Real.exp (penaltyS c B (Real.log R.N) (pairStamp (R := R) (H := H) hadj l)) *
        (blockCount R.N : ℝ) * R.N^(1 + P.δ - ε) ≤ R.eventW s(a, a')) :
    ∑ D ∈ bags (R.diagRules (P := P) (H := H) c) J n 0, ∏ e ∈ D, R.eventW e ≤
      Real.exp (203 * (n : ℝ) / c) *
        R.N ^ Exterior.rate (R.diagRules (P := P) (H := H) c) true ε α 0 := by
  obtain ⟨a', hadj⟩ := hdeep.covers a ha
  let l := Classical.choose (exists_max_part (R := R) hm s(a, a'))
  have hl : ∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l :=
    Classical.choose_spec (exists_max_part (R := R) hm s(a, a'))
  let Hstamp : ExteriorStamp (Complete A.n) (blockCount R.N) :=
    ⟨pairStamp (R := R) (H := H) hadj l, pairStamp_connected (R := R) (H := H) hadj l⟩
  have hM : 0 < R.N^P.ζ := Real.rpow_pos_of_pos (lt_trans zero_lt_one hN) _
  have hWge := pairStamp_weight_ge (R := R) (P := P) (c := c) (B := B) hadj hm hl hM
  have hpen : 0 ≤ penaltyS c B (Real.log R.N) (pairStamp (R := R) (H := H) hadj l) := by
    unfold penaltyS
    positivity [Real.log_pos hN]
  have hhigh' := hhigh hadj hl
  have hWlow : R.N^(1 + P.δ - ε) ≤ R.paperWeight P c B Hstamp := by
    refine le_trans ?_ hWge
    have hmpos : (0 : ℝ) < blockCount R.N := Nat.cast_pos.2 hm
    have hexp : 0 < Real.exp (penaltyS c B (Real.log R.N)
        (pairStamp (R := R) (H := H) hadj l)) := Real.exp_pos _
    have hdiv :
        R.N^(1 + P.δ - ε) ≤
          R.eventW s(a, a') /
            (Real.exp (penaltyS c B (Real.log R.N)
              (pairStamp (R := R) (H := H) hadj l)) * (blockCount R.N : ℝ)) := by
      refine (le_div_iff₀ (mul_pos hexp hmpos)).2 ?_
      simpa [mul_assoc, mul_left_comm, mul_comm] using hhigh'
    have hrew :
        Real.exp (-penaltyS c B (Real.log R.N) (pairStamp (R := R) (H := H) hadj l)) *
            (R.eventW s(a, a') / (blockCount R.N : ℝ)) =
          R.eventW s(a, a') /
            (Real.exp (penaltyS c B (Real.log R.N)
              (pairStamp (R := R) (H := H) hadj l)) * (blockCount R.N : ℝ)) := by
      rw [Real.exp_neg]
      field_simp
    exact hdiv.trans_eq hrew.symm
  have hpos : 0 < R.paperWeight P c B Hstamp :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (lt_trans zero_lt_one hN) _) hWlow
  have hrankH : stampedRank (R.marked P.ν) Hstamp.1 = 0 :=
    pairStamp_rank (R := R) (P := P) hadj hp l
  have hbudget :
      extensionWeight (R.marked P.ν) (R.paperWeight P c B)
        ⌊300 * c * Real.log R.N⌋₊ Hstamp 0 ≤ R.N^ε := by
    have hle := extension_le_rankSum (R := R) (P := P)
      (fun X => weightP_nonneg _ _ _ _ _ _ R.part_nn X) hpos
      ⌊300 * c * Real.log R.N⌋₊ 0
    have hsum := hr 0 (Nat.zero_le _)
    have ht0 := threshold_zero (P := P)
    have hrankSum :
        rankSum (R.marked P.ν) (R.paperWeight P c B)
          (stampedRank (R.marked P.ν) Hstamp.1 + 0) ≤ R.N^(1 + P.δ) := by
      simpa [hrankH, ht0] using hsum
    have hdiv :
        rankSum (R.marked P.ν) (R.paperWeight P c B)
            (stampedRank (R.marked P.ν) Hstamp.1 + 0) /
          R.paperWeight P c B Hstamp ≤
        R.N^(1 + P.δ) / R.N^(1 + P.δ - ε) := by
      refine div_le_div₀ (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hN)) _)
        hrankSum (Real.rpow_pos_of_pos (lt_trans zero_lt_one hN) _) hWlow
    have hpow : R.N^(1 + P.δ) / R.N^(1 + P.δ - ε) = R.N^ε := by
      rw [← Real.rpow_sub (lt_trans zero_lt_one hN)]
      ring_nf
    exact hle.trans (hdiv.trans_eq hpow)
  let S : Finset ((Complete A.n).Subgraph) :=
    (bags (R.diagRules (P := P) (H := H) c) J n 0).image pack
  have hDJ (D) (hD : D ∈ bags (R.diagRules (P := P) (H := H) c) J n 0) : D ⊆ J := by
    intro e he
    have hout : e ∈ (Diagonal.outer (R.diagRules (P := P) (H := H) c) J : Set _) :=
      Finset.mem_coe.2 ((mem_bags hD).1 he)
    have : e ∈ J ∧ e ∉ edges H := by
      simpa [Diagonal.outer, Finset.mem_coe, Finset.mem_sdiff, diagRules] using hout
    exact this.1
  have eqsum :
      (∑ D ∈ bags (R.diagRules (P := P) (H := H) c) J n 0, ∏ e ∈ D, R.eventW e) =
        ∑ X ∈ S, ∏ e ∈ edges X, R.eventW e := by
    have inv (D) (hD : D ∈ bags (R.diagRules (P := P) (H := H) c) J n 0) :=
      pack_inverse tr (hDJ D hD)
    have inj : Set.InjOn (pack (V := Fin A.n))
        (↑(bags (R.diagRules (P := P) (H := H) c) J n 0) :
          Set (Family (Fin A.n))) := by
      intro D hD E hE eq
      rw [← inv D hD, ← inv E hE, eq]
    unfold S
    rw [Finset.sum_image inj]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [inv D hD]
  rw [eqsum, rate_nil (R := R) hp hdeep ⟨a, ha⟩ he]
  have hinside :
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a).toSubgraph ≤
        Hstamp.1.sub := by
    constructor
    · intro v hv
      have : v = a := by
        simpa [Walk.support_nil] using (Walk.mem_verts_toSubgraph _).1 hv
      subst this
      simp [Hstamp, pairStamp, stampedOfFun, pairSub_verts (H := H) hadj]
    · intro x y hxy
      have : s(x, y) ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a).edges :=
        Walk.adj_toSubgraph_iff_mem_edges.1 hxy
      simp [Walk.edges_nil] at this
  have hvar : stampVariation Hstamp.1 ≤ 100 * B :=
    (pairStamp_var (R := R) (H := H) hadj l).trans hvarB
  have hsz : (edgeCount Hstamp.1 : ℝ) ≤ 100 * c * Real.log R.N := by
    simpa [Hstamp, pairStamp_count (R := R) (H := H) hadj l] using hsize
  have hlim' : edgeCount Hstamp.1 + n ≤ ⌊300 * c * Real.log R.N⌋₊ := by
    simpa [Hstamp, pairStamp_count (R := R) (H := H) hadj l] using hlim
  have hbound :=
    disconnected_relwords (G := Complete A.n) (m := blockCount R.N)
      hM hc hB hN P.r hbig R.eventW (fun e => (R.event_pos e).le) R.partW
      R.part_nn R.part_sum Hstamp (R.marked P.ν) n 0
      ⌊300 * c * Real.log R.N⌋₊ hpos hsz hvar hsmall hlim' (Nat.zero_le _)
      S Walk.nil Walk.IsPath.nil hinside ?_ hbudget
  · convert hbound using 2
    ring_nf
  · intro X hX
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨hsub, hcard, _⟩ := mem_bags hD
    have hne : D.Nonempty := Finset.card_pos.1 (hcard ▸ hn1)
    refine ⟨pack_cover (R := R) (P := P) tr (hDJ D hD), ?_, ?_, ?_, ?_⟩
    · rw [pack_edges tr (hDJ D hD), Set.ncard_coe_finset, hcard]
    · intro e he
      rw [pack_edges tr (hDJ D hD)] at he
      obtain ⟨j, hj, heq⟩ := nil_outer_star (R := R) (P := P) tr
        (Finset.mem_coe.2 (hsub (Finset.mem_coe.1 he)))
      subst heq
      refine hp.low hadj (Or.inl rfl) (fun h => hj (h ▸ ha)) ?_
      intro hpair
      have : a' = j := by
        rcases Sym2.eq_iff.1 hpair with h' | h'
        · exact h'.2.symm
        · exact ((H.adj_sub hadj).ne h'.1).elim
      exact hj (this ▸ hadj.snd_mem)
    · intro v u hadjD
      have he : s(v, u) ∈ (D : Set _) := by
        rw [← pack_edges tr (hDJ D hD)]
        exact hadjD
      obtain ⟨j, hj, heq⟩ := nil_outer_star (R := R) (P := P) tr
        (Finset.mem_coe.2 (hsub (Finset.mem_coe.1 he)))
      have hpair : ∀ x, x ∈ ({a, a'} : Set (Fin A.n)) → x ∈ H.verts := by
        intro x hx
        rcases hx with h | h
        · exact h ▸ ha
        · exact h ▸ hadj.snd_mem
      have hjP : j ∉ Hstamp.1.sub.verts := by
        intro hjv
        have : j ∈ ({a, a'} : Set _) := by
          simpa [Hstamp, pairStamp, stampedOfFun, pairSub_verts (H := H) hadj] using hjv
        exact hj (hpair j this)
      have : v = a ∨ u = a := by
        have hv : v ∈ s(a, j) := by
          have : v ∈ s(v, u) := Sym2.mem_mk_left _ _
          rwa [heq] at this
        have hu : u ∈ s(a, j) := by
          have : u ∈ s(v, u) := Sym2.mem_mk_right _ _
          rwa [heq] at this
        rcases Sym2.mem_iff.1 hv with h | h
        · exact Or.inl h
        · rcases Sym2.mem_iff.1 hu with h' | h'
          · exact Or.inr h'
          · exact (hadjD.ne (h.trans h'.symm)).elim
      rcases this with h | h
      · refine Or.inl ⟨by simp [Walk.support_nil, h], ?_⟩
        have : u = j := by
          have hu : u ∈ s(a, j) := by
            have : u ∈ s(v, u) := Sym2.mem_mk_right _ _
            rwa [heq] at this
          rcases Sym2.mem_iff.1 hu with h' | h'
          · exact (hadjD.ne (h.trans h'.symm)).elim
          · exact h'
        exact this ▸ hjP
      · refine Or.inr ⟨by simp [Walk.support_nil, h], ?_⟩
        have : v = j := by
          have hv : v ∈ s(a, j) := by
            have : v ∈ s(v, u) := Sym2.mem_mk_left _ _
            rwa [heq] at this
          rcases Sym2.mem_iff.1 hv with h' | h'
          · exact (hadjD.ne (h'.trans h.symm)).elim
          · exact h'
        exact this ▸ hjP
    · have hrk := nil_union_rank (R := R) (P := P) ha hadj hp hdeep s hν hζs
        tr hsub hcard hne
      change rk (R.marked P.ν) (Hstamp.1.sub ⊔ pack D) =
        stampedRank (R.marked P.ν) Hstamp.1 + 0
      rw [hrankH, add_zero]
      simpa [Hstamp, pairStamp, stampedOfFun] using hrk

/-- Nil-walk bag bound on a deep matching, the star case of `p:diag`. -/
theorem deep_nil_bagBound
    (hp : Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW)
    (hdeep : R.DeepSet H) (s : R.Stopped) (hν : P.ν = R.L.nu)
    (hζs : P.ζ < 1/3 - 5 * R.L.nu)
    (hr : R.rankControl P c B)
    {a : Fin A.n} (ha : a ∈ H.verts)
    {J : Family (Fin A.n)}
    (tr : Along (R.diagRules (P := P) (H := H) c) J
      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk a a))
    (hc : 0 < c) (hB : 0 < B) (he : 0 < ε) (hN : 1 < R.N)
    (hm : 0 < blockCount R.N)
    (hbig : 200 * B * (48 * (1 + (P.r : ℝ))) + (48 * (1 + (P.r : ℝ)))^2 ≤ ε * B^2)
    (hsmall : ∀ n ≤ ⌈c * Real.log R.N⌉₊, (n : ℝ) ≤ 2 * c * Real.log R.N)
    (hsize : (1 : ℝ) ≤ 100 * c * Real.log R.N)
    (hvarB : (2 : ℝ) ≤ 100 * B)
    (hlim : ∀ n ≤ ⌈c * Real.log R.N⌉₊, 1 + n ≤ ⌊300 * c * Real.log R.N⌋₊)
    (hhigh : ∀ {a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
      (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
      Real.exp (penaltyS c B (Real.log R.N) (pairStamp (R := R) (H := H) hadj l)) *
        (blockCount R.N : ℝ) * R.N^(1 + P.δ - ε) ≤ R.eventW s(a, a')) :
    BagBound (R.diagRules (P := P) (H := H) c) J P.r R.N c ε α R.eventW := by
  intro n hn j hj
  have hj' : j ≤ P.r := by
    have hrk : exteriorRank (R.marked P.ν) H = 0 :=
      matching_rank (R := R) (P := P) hp hdeep ⟨a, ha⟩
    simpa [diagRules, hrk] using hj
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hn0 : n = 0
    · subst hn0
      exact deep_nil_bags_zero (R := R) (P := P) hp hdeep s hν hζs ha tr hc he hN hj'
    · have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
      exact deep_nil_bags_pos (R := R) (P := P) hp hdeep s hν hζs hr ha tr
        hc hB he hN hm hbig hn1 (hsmall n hn) hsize hvarB (hlim n hn) hhigh
  · have hempty : bags (R.diagRules (P := P) (H := H) c) J n j = ∅ := by
      ext D
      constructor
      · intro hD
        exact (hj0 (nil_bag_rank (R := R) (P := P) hp hdeep s hν hζs ha tr hD)).elim
      · intro hD
        cases hD
    rw [hempty, Finset.sum_empty]
    positivity

end
end NewtonI.Physical.Trial
