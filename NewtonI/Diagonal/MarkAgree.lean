import NewtonI.Diagonal.DeepBags
import NewtonI.Outside.Marked
import NewtonI.Outside.RankMargin
import NewtonI.Diagonal.SplitFibre
import CoulombR3.Section3.DiagonalImpulse
import CoulombR3.Section2.DominantTrees

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Append NewtonI.Diagonal NewtonI.Outside
open scoped Classical
attribute [local instance] Classical.propDecidable
local instance {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {P : Ranks} {H : (Complete A.n).Subgraph}
variable {c B α ε : ℝ}

/-- Diagonal rules of one history. The marked set is the only field that
may differ between the two histories. -/
abbrev rulesOf (F : Finset (PairId A.n)) (c : ℝ) : Rules (Fin A.n) :=
  ⟨H, F, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩

lemma rulesOf_H (F : Finset (PairId A.n)) (c : ℝ) :
    (rulesOf (R := R) (H := H) (P := P) F c).H = H := rfl

lemma rulesOf_F (F : Finset (PairId A.n)) (c : ℝ) :
    (rulesOf (R := R) (H := H) (P := P) F c).F = F := rfl

lemma outer_congr {FR FS : Finset (PairId A.n)} (J : Family (Fin A.n))
    (hN : R.N = S.N) :
    Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J =
      Diagonal.outer (rulesOf (R := S) (H := H) (P := P) FS c) J := by
  simp [Diagonal.outer, rulesOf, hN]

/-- `Along` never reads the marked set. -/
lemma along_congr {FR FS : Finset (PairId A.n)} {J : Family (Fin A.n)}
    {a b : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (hN : R.N = S.N) :
    Along (rulesOf (R := R) (H := H) (P := P) FR c) J Q ↔
      Along (rulesOf (R := S) (H := H) (P := P) FS c) J Q := by
  have hout := outer_congr (R := R) (S := S) (H := H) (P := P) (c := c)
    (FR := FR) (FS := FS) J hN
  constructor
  · intro tr
    refine ⟨tr.simple, tr.inside, ?_, ?_⟩
    · intro v w hw
      have hw' : s(v, w) ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J := by
        rwa [hout]
      simpa [rulesOf] using tr.crossing v w hw'
    · simpa [rulesOf, edges, hN] using tr.oneInternal
  · intro tr
    refine ⟨tr.simple, tr.inside, ?_, ?_⟩
    · intro v w hw
      have hw' : s(v, w) ∈ Diagonal.outer (rulesOf (R := S) (H := H) (P := P) FS c) J := by
        rwa [← hout]
      simpa [rulesOf] using tr.crossing v w hw'
    · simpa [rulesOf, edges, hN] using tr.oneInternal

lemma outer_cross {F : Finset (PairId A.n)} {J : Family (Fin A.n)}
    {a b : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (tr : Along (rulesOf (R := R) (H := H) (P := P) F c) J Q)
    {e : PairId A.n}
    (he : e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) F c) J) :
    ∃ i j, i ∈ H.verts ∧ j ∉ H.verts ∧ e = s(i, j) := by
  induction e using Sym2.ind with
  | _ v w =>
    rcases tr.crossing v w he with h | h
    · exact ⟨v, w, tr.old v h.1, h.2, rfl⟩
    · exact ⟨w, v, tr.old w h.1, h.2, Sym2.eq_swap⟩

lemma inter_union_of_disjoint {F : Finset (PairId A.n)} {D : Family (Fin A.n)}
    (hd : Disjoint D (edges H)) :
    (edges H ∪ D) ∩ F = (edges H ∩ F) ∪ (D ∩ F) := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hf⟩
    · exact Or.inl ⟨h, hf⟩
    · exact Or.inr ⟨h, hf⟩
  · rintro (⟨h, hf⟩ | ⟨h, hf⟩)
    · exact ⟨Or.inl h, hf⟩
    · exact ⟨Or.inr h, hf⟩

/-- If every outer edge is unmarked on both sides, the grade of an outer
support does not depend on the internal marked set. -/
lemma grade_eq_of_outer_unmarked
    {FR FS : Finset (PairId A.n)} {J D : Family (Fin A.n)}
    {a b : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (hN : R.N = S.N)
    (tr : Along (rulesOf (R := R) (H := H) (P := P) FR c) J Q)
    (hc : H.Connected)
    (hD : D ⊆ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J)
    (hFR : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J, e ∉ FR)
    (hFS : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J, e ∉ FS) :
    Diagonal.grade (rulesOf (R := R) (H := H) (P := P) FR c) D =
      Diagonal.grade (rulesOf (R := S) (H := H) (P := P) FS c) D := by
  have hdis : Disjoint D (Diagonal.edges H) := by
    refine Finset.disjoint_left.2 ?_
    intro e heD heH
    have := hD heD
    exact (Finset.mem_sdiff.1 this).2 (by simpa [rulesOf] using heH)
  have hDFR : D ∩ FR = ∅ := by
    ext e
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    intro ⟨heD, heF⟩
    exact hFR e (hD heD) heF
  have hDFS : D ∩ FS = ∅ := by
    ext e
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    intro ⟨heD, heF⟩
    exact hFS e (hD heD) heF
  have hcard : (Diagonal.edges H ∪ D).card = (Diagonal.edges H).card + D.card :=
    Finset.card_union_of_disjoint hdis.symm
  have hinterR : ((Diagonal.edges H ∪ D) ∩ FR).card = (Diagonal.edges H ∩ FR).card := by
    rw [inter_union_of_disjoint hdis, hDFR, Finset.union_empty]
  have hinterS : ((Diagonal.edges H ∪ D) ∩ FS).card = (Diagonal.edges H ∩ FS).card := by
    rw [inter_union_of_disjoint hdis, hDFS, Finset.union_empty]
  have hER :
      edgeRank (rulesOf (R := R) (H := H) (P := P) FR c) D =
        (Diagonal.edges H).card + D.card + 1 + (Diagonal.edges H ∩ FR).card -
          (touchVerts H D).card := by
    simp [edgeRank, rulesOf, hcard, hinterR]
  have hES :
      edgeRank (rulesOf (R := S) (H := H) (P := P) FS c) D =
        (Diagonal.edges H).card + D.card + 1 + (Diagonal.edges H ∩ FS).card -
          (touchVerts H D).card := by
    simp [edgeRank, rulesOf, hcard, hinterS]
  have hXR : CoulombR3.Section3.exteriorRank FR H =
      edgeRank (rulesOf (R := R) (H := H) (P := P) FR c) ∅ := by
    simpa [rulesOf] using (rank_empty (rulesOf (R := R) (H := H) (P := P) FR c)).symm
  have hXS : CoulombR3.Section3.exteriorRank FS H =
      edgeRank (rulesOf (R := S) (H := H) (P := P) FS c) ∅ := by
    simpa [rulesOf] using (rank_empty (rulesOf (R := S) (H := H) (P := P) FS c)).symm
  have hE0R :
      edgeRank (rulesOf (R := R) (H := H) (P := P) FR c) ∅ =
        (Diagonal.edges H).card + 1 + (Diagonal.edges H ∩ FR).card -
          (vertices H).card := by
    simp [edgeRank, rulesOf, touchVerts]
  have hE0S :
      edgeRank (rulesOf (R := S) (H := H) (P := P) FS c) ∅ =
        (Diagonal.edges H).card + 1 + (Diagonal.edges H ∩ FS).card -
          (vertices H).card := by
    simp [edgeRank, rulesOf, touchVerts]
  let cardU : ℕ := (Diagonal.edges H).card + D.card + 1
  let cardB : ℕ := (Diagonal.edges H).card + 1
  let cardT : ℕ := (touchVerts H D).card
  let cardV : ℕ := (vertices H).card
  let mR : ℕ := (Diagonal.edges H ∩ FR).card
  let mS : ℕ := (Diagonal.edges H ∩ FS).card
  have htouch : cardT ≤ cardV + D.card := by
    simpa [cardT, cardV, rulesOf] using tr.vertices_le hD
  have hU : cardU = cardB + D.card := by
    simp [cardU, cardB]
    omega
  have hV : cardV ≤ cardB := by
    have hi := hc.coe.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, coe_edgeSet_ncard] at hi
    have hcardV : cardV = H.verts.ncard :=
      (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
    have hcardE : (Diagonal.edges H).card = H.edgeSet.ncard :=
      (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
    simp [cardB, cardV] at *
    omega
  have hsame :
      (cardU + mR - cardT) - (cardB + mR - cardV) =
        (cardU + mS - cardT) - (cardB + mS - cardV) := by
    have hVR : cardV ≤ cardB + mR := le_trans hV (Nat.le_add_right _ _)
    have hVS : cardV ≤ cardB + mS := le_trans hV (Nat.le_add_right _ _)
    have hTR : cardT ≤ cardU + mR := by omega
    have hTS : cardT ≤ cardU + mS := by omega
    have hordR : cardB + mR - cardV ≤ cardU + mR - cardT := by omega
    have hordS : cardB + mS - cardV ≤ cardU + mS - cardT := by omega
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sub hordR, Nat.cast_sub hTR, Nat.cast_sub hVR,
      Nat.cast_sub hordS, Nat.cast_sub hTS, Nat.cast_sub hVS]
    omega
  unfold Diagonal.grade
  rw [hXR, hXS, hER, hES, hE0R, hE0S]
  simpa [cardU, cardB, cardT, cardV, mR, mS] using hsame

lemma bags_eq_of_outer_unmarked
    {FR FS : Finset (PairId A.n)} {J : Family (Fin A.n)} {n j : ℕ}
    {a b : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (hN : R.N = S.N)
    (tr : Along (rulesOf (R := R) (H := H) (P := P) FR c) J Q)
    (hc : H.Connected)
    (hFR : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J, e ∉ FR)
    (hFS : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J, e ∉ FS) :
    bags (rulesOf (R := R) (H := H) (P := P) FR c) J n j =
      bags (rulesOf (R := S) (H := H) (P := P) FS c) J n j := by
  ext D
  simp only [bags, Finset.mem_filter, Finset.mem_powerset]
  have hout := outer_congr (R := R) (S := S) (H := H) (P := P) (c := c)
    (FR := FR) (FS := FS) J hN
  have trS : Along (rulesOf (R := S) (H := H) (P := P) FS c) J Q :=
    (along_congr (R := R) (S := S) (H := H) (P := P) (c := c)
      (FR := FR) (FS := FS) (J := J) (Q := Q) hN).1 tr
  constructor
  · rintro ⟨hsub, hcard, hrank⟩
    refine ⟨?_, hcard, ?_⟩
    · simpa [hout] using hsub
    · have hg := grade_eq_of_outer_unmarked (R := R) (S := S) (H := H) (P := P)
        (c := c) (FR := FR) (FS := FS) (J := J) (D := D) (Q := Q)
        hN tr hc hsub hFR hFS
      have hbase := tr.rank_base (hsub.trans Finset.sdiff_subset)
      have h2 : Diagonal.grade (rulesOf (R := R) (H := H) (P := P) FR c) D = j := by
        unfold Diagonal.grade
        rw [hrank, Nat.add_sub_cancel_left]
      have h3 : Diagonal.grade (rulesOf (R := S) (H := H) (P := P) FS c) D = j := by
        rw [← hg, h2]
      have hbaseS := trS.rank_base
        ((by simpa [hout] using hsub :
          D ⊆ Diagonal.outer (rulesOf (R := S) (H := H) (P := P) FS c) J).trans
            Finset.sdiff_subset)
      change edgeRank (rulesOf (R := S) (H := H) (P := P) FS c) D =
        CoulombR3.Section3.exteriorRank FS H + j
      unfold Diagonal.grade at h3
      simp [rulesOf] at h3 hbaseS ⊢
      rw [← Nat.sub_add_cancel hbaseS, h3, Nat.add_comm]
  · rintro ⟨hsub, hcard, hrank⟩
    have hsubR : D ⊆ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J := by
      simpa [hout] using hsub
    refine ⟨hsubR, hcard, ?_⟩
    have hg := grade_eq_of_outer_unmarked (R := R) (S := S) (H := H) (P := P)
      (c := c) (FR := FR) (FS := FS) (J := J) (D := D) (Q := Q)
      hN tr hc hsubR hFR hFS
    have hbaseS := trS.rank_base (hsub.trans Finset.sdiff_subset)
    have h3 : Diagonal.grade (rulesOf (R := S) (H := H) (P := P) FS c) D = j := by
      unfold Diagonal.grade
      rw [hrank, Nat.add_sub_cancel_left]
    have h2 : Diagonal.grade (rulesOf (R := R) (H := H) (P := P) FR c) D = j := by
      rw [hg, h3]
    have hbase := tr.rank_base (hsubR.trans Finset.sdiff_subset)
    change edgeRank (rulesOf (R := R) (H := H) (P := P) FR c) D =
      CoulombR3.Section3.exteriorRank FR H + j
    unfold Diagonal.grade at h2
    simp [rulesOf] at h2 hbase ⊢
    rw [← Nat.sub_add_cancel hbase, h2, Nat.add_comm]

lemma rate_eq_of_rank {FR FS : Finset (PairId A.n)}
    (hN : R.N = S.N)
    (hr : CoulombR3.Section3.exteriorRank FR H =
      CoulombR3.Section3.exteriorRank FS H) (j : ℕ) :
    Exterior.rate (rulesOf (R := R) (H := H) (P := P) FR c) true ε α j =
      Exterior.rate (rulesOf (R := S) (H := H) (P := P) FS c) true ε α j := by
  simp [Exterior.rate, Exterior.rankStop, Exterior.base, rulesOf, hN, hr]

lemma bagBound_congr
    {FR FS : Finset (PairId A.n)} {J : Family (Fin A.n)}
    {a b : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    {w : PairId A.n → ℝ}
    (hN : R.N = S.N)
    (tr : Along (rulesOf (R := R) (H := H) (P := P) FR c) J Q)
    (hc : H.Connected)
    (hr : CoulombR3.Section3.exteriorRank FR H =
      CoulombR3.Section3.exteriorRank FS H)
    (hFR : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J, e ∉ FR)
    (hFS : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J, e ∉ FS)
    (bag : BagBound (rulesOf (R := S) (H := H) (P := P) FS c) J P.r S.N c ε α w) :
    BagBound (rulesOf (R := R) (H := H) (P := P) FR c) J P.r R.N c ε α w := by
  intro n hn j hj
  have hb := bag n (by simpa [rulesOf, hN] using hn) j (by simpa [hr] using hj)
  have hbags := bags_eq_of_outer_unmarked (R := R) (S := S) (H := H) (P := P)
    (c := c) (J := J) (n := n) (j := j) (Q := Q) hN tr hc hFR hFS
  have hrate := rate_eq_of_rank (R := R) (S := S) (H := H) (P := P)
    (c := c) (ε := ε) (α := α) hN hr j
  simpa [hbags, hrate, hN] using hb

/-- Crossing edges of a light selected or deep graph are unmarked. -/
lemma internal_unmarked_card
    (hp : Pairs H (R.marked P.ν) (R.N ^ P.ζ) (R.N ^ (1 - ε)) R.eventW)
    (h : R.DeepSet H) :
    (Diagonal.edges H ∩ R.marked P.ν).card = 0 := by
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
  have : (Diagonal.edges H ∩ R.marked P.ν).card =
      (H.edgeSet ∩ (R.marked P.ν : Set _)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1
    ext e
    simp [Diagonal.edges]
  rw [this, hF]

lemma edgeRank_eq_of_deep
    {J D : Family (Fin A.n)}
    (hN : R.N = S.N)
    (hpR : Pairs H (R.marked P.ν) (R.N ^ P.ζ) (R.N ^ (1 - ε)) R.eventW)
    (hpS : Pairs H (S.marked P.ν) (S.N ^ P.ζ) (S.N ^ (1 - ε)) S.eventW)
    (hdR : R.DeepSet H) (hdS : S.DeepSet H)
    (hD : D ⊆ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J)
    (hFR : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J,
      e ∉ R.marked P.ν)
    (hFS : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J,
      e ∉ S.marked P.ν) :
    edgeRank (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) D =
      edgeRank (rulesOf (R := S) (H := H) (P := P) (S.marked P.ν) c) D := by
  have hdis : Disjoint D (Diagonal.edges H) := by
    refine Finset.disjoint_left.2 ?_
    intro e heD heH
    exact (Finset.mem_sdiff.1 (hD heD)).2 (by simpa [rulesOf] using heH)
  have hcard : (Diagonal.edges H ∪ D).card = (Diagonal.edges H).card + D.card :=
    Finset.card_union_of_disjoint hdis.symm
  have hR0 := internal_unmarked_card (R := R) (H := H) (P := P) hpR hdR
  have hS0 := internal_unmarked_card (R := S) (H := H) (P := P) hpS hdS
  have hDR : D ∩ R.marked P.ν = ∅ := by
    ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    intro ⟨he, hf⟩; exact hFR e (hD he) hf
  have hDS : D ∩ S.marked P.ν = ∅ := by
    ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    intro ⟨he, hf⟩; exact hFS e (hD he) hf
  have hinterR : ((Diagonal.edges H ∪ D) ∩ R.marked P.ν).card = 0 := by
    rw [inter_union_of_disjoint hdis, hDR, Finset.union_empty, hR0]
  have hinterS : ((Diagonal.edges H ∪ D) ∩ S.marked P.ν).card = 0 := by
    rw [inter_union_of_disjoint hdis, hDS, Finset.union_empty, hS0]
  simp [edgeRank, rulesOf, hcard, hinterR, hinterS, hN]

lemma bags_eq_of_deep
    {J : Family (Fin A.n)} {n j : ℕ}
    {a b : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (hN : R.N = S.N)
    (tr : Along (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J Q)
    (hpR : Pairs H (R.marked P.ν) (R.N ^ P.ζ) (R.N ^ (1 - ε)) R.eventW)
    (hpS : Pairs H (S.marked P.ν) (S.N ^ P.ζ) (S.N ^ (1 - ε)) S.eventW)
    (hdR : R.DeepSet H) (hdS : S.DeepSet H)
    (hne : H.verts.Nonempty)
    (hFR : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J,
      e ∉ R.marked P.ν)
    (hFS : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J,
      e ∉ S.marked P.ν) :
    bags (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J n j =
      bags (rulesOf (R := S) (H := H) (P := P) (S.marked P.ν) c) J n j := by
  ext D
  simp only [bags, Finset.mem_filter, Finset.mem_powerset]
  have hout := outer_congr (R := R) (S := S) (H := H) (P := P) (c := c)
    (FR := R.marked P.ν) (FS := S.marked P.ν) J hN
  have hrR := matching_rank (R := R) (P := P) hpR hdR hne
  have hrS := matching_rank (R := S) (P := P) hpS hdS hne
  constructor
  · rintro ⟨hsub, hcard, hrank⟩
    refine ⟨by simpa [hout] using hsub, hcard, ?_⟩
    have heq := edgeRank_eq_of_deep (R := R) (S := S) (H := H) (P := P) (c := c)
      hN hpR hpS hdR hdS hsub hFR hFS
    simpa [hrR, hrS, heq] using hrank
  · rintro ⟨hsub, hcard, hrank⟩
    have hsubR : D ⊆ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J := by
      simpa [hout] using hsub
    refine ⟨hsubR, hcard, ?_⟩
    have heq := edgeRank_eq_of_deep (R := R) (S := S) (H := H) (P := P) (c := c)
      hN hpR hpS hdR hdS hsubR hFR hFS
    simpa [hrR, hrS, heq] using hrank

lemma bagBound_congr_deep
    {J : Family (Fin A.n)}
    {a b : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (hN : R.N = S.N)
    (tr : Along (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J Q)
    (hpR : Pairs H (R.marked P.ν) (R.N ^ P.ζ) (R.N ^ (1 - ε)) R.eventW)
    (hpS : Pairs H (S.marked P.ν) (S.N ^ P.ζ) (S.N ^ (1 - ε)) S.eventW)
    (hdR : R.DeepSet H) (hdS : S.DeepSet H)
    (hne : H.verts.Nonempty)
    (hFR : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J,
      e ∉ R.marked P.ν)
    (hFS : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c) J,
      e ∉ S.marked P.ν)
    (bag : BagBound (rulesOf (R := S) (H := H) (P := P) (S.marked P.ν) c)
      J P.r S.N c ε α S.eventW) :
    BagBound (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c)
      J P.r R.N c ε α S.eventW := by
  intro n hn j hj
  have hrR := matching_rank (R := R) (P := P) hpR hdR hne
  have hrS := matching_rank (R := S) (P := P) hpS hdS hne
  have hb := bag n (by simpa [rulesOf, hN] using hn) j (by simpa [hrR, hrS] using hj)
  have hbags := bags_eq_of_deep (R := R) (S := S) (H := H) (P := P) (c := c)
    (J := J) (n := n) (j := j) (Q := Q) hN tr hpR hpS hdR hdS hne hFR hFS
  have hrate := rate_eq_of_rank (R := R) (S := S) (H := H) (P := P)
    (c := c) (ε := ε) (α := α) (FR := R.marked P.ν) (FS := S.marked P.ν) hN
    (by simp [hrR, hrS]) j
  simpa [hbags, hrate, hN] using hb

/-- Numeric bag bound allowing a one-sided rank gap. Extra grades past the
other history's cutoff are charged at `2ε-20`, which still absorbs. -/
def BagRho (r : Rules (Fin A.n)) (J : Family (Fin A.n)) (Rnk : ℕ)
    (N c ε α : ℝ) (w : PairId A.n → ℝ) (gap : ℕ) : Prop :=
  ∀ n ≤ r.n, ∀ j ≤ Rnk - CoulombR3.Section3.exteriorRank r.F r.H,
    ∑ D ∈ bags r J n j, ∏ e ∈ D, w e ≤
      Real.exp (203 * (n : ℝ) / c) *
        N ^ (if Rnk - CoulombR3.Section3.exteriorRank r.F r.H - gap < j then
          2 * ε - 20 else Exterior.rate r true ε α j)

lemma branch_rho (r : Rules (Fin A.n)) {B Y N ε α ρ : ℝ}
    (hb : 0 ≤ B) (hy : 0 ≤ Y) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (n j : ℕ)
    (hρ : lengthRate r.n n ε + ρ ≤ if limitHit r true n j then -17 else 3 * ε) :
    N ^ lengthRate r.n n ε * N ^ ρ * (if limitHit r true n j then Y else B) ≤
      tranche B Y N ε := by
  have np : 0 < N := by linarith
  rw [← Real.rpow_add np]
  unfold tranche
  split_ifs with t
  · rw [ite_eq_left t] at hρ
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le hρ) hy)
  · rw [ite_eq_right t] at hρ
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le hρ) hb) (by positivity)

lemma selected_connected
    (sel : Selected P.K P.g P.r P.δ α ε P.ζ c B R.N (R.marked P.ν) H
      R.eventW R.partW) :
    H.Connected := by
  obtain ⟨_, J, hJ, _⟩ := sel
  have hconn : J.1.sub.Connected := J.2
  simpa [hJ] using hconn

lemma cross_unmarked
    (sR : R.Stopped) (hν : P.ν = R.L.nu)
    (hbin : 2 * ε < 1 / 3 - 5 * R.L.nu)
    (hcl : R.CrossLight S H ε)
    {i j : Fin A.n} (hi : i ∈ H.verts) (hj : j ∉ H.verts) :
    s(i, j) ∉ R.marked P.ν :=
  R.not_marked_of_cross_weight sR hν hbin (hcl i j hi hj).2.2.1

lemma outer_unmarked_of_along
    (sR : R.Stopped) (sS : S.Stopped)
    (hνR : P.ν = R.L.nu) (hνS : P.ν = S.L.nu)
    (hbinR : 2 * ε < 1 / 3 - 5 * R.L.nu)
    (hbinS : 2 * ε < 1 / 3 - 5 * S.L.nu)
    (hcl : R.CrossLight S H ε)
    {FR : Finset (PairId A.n)} {J : Family (Fin A.n)}
    {a b : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk a b}
    (tr : Along (rulesOf (R := R) (H := H) (P := P) FR c) J Q) :
    (∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J,
      e ∉ R.marked P.ν) ∧
      (∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) FR c) J,
        e ∉ S.marked P.ν) := by
  constructor
  · intro e he
    obtain ⟨i, j, hi, hj, rfl⟩ :=
      outer_cross (R := R) (H := H) (P := P) (c := c) tr he
    exact R.cross_unmarked S sR hνR hbinR hcl hi hj
  · intro e he
    obtain ⟨i, j, hi, hj, rfl⟩ :=
      outer_cross (R := R) (H := H) (P := P) (c := c) tr he
    exact S.not_marked_of_cross_weight sS hνS hbinS (hcl i j hi hj).2.2.2

end
end NewtonI.Physical.Trial
