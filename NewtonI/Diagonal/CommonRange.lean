import NewtonI.Diagonal.MarkAgree
import NewtonI.Outside.RankMargin
import CoulombR3.Section3.DiagonalImpulse
import CoulombR3.Section3.DiagonalWords

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Diagonal
noncomputable section
set_option maxHeartbeats 4000000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open CoulombR3.Section3.Diagonal NewtonI.Outside
open scoped Classical
variable {V : Type} [Fintype V]
variable {r : Rules V} {J D : Family V} {R G : ℕ}

/-- Common permission: the reference expansion only keeps grades that both
histories can still afford. `G` is a strict upper bound on both base ranks. -/
def permittedCommon (r : Rules V) (J : Family V) (R G : ℕ) :=
  (permitted r J R).filter fun D => Diagonal.grade r D + G ≤ R

lemma permittedCommon_subset :
    permittedCommon r J R G ⊆ permitted r J R :=
  Finset.filter_subset _ _

lemma mem_permittedCommon {D : Family V} :
    D ∈ permittedCommon r J R G ↔
      D ∈ permitted r J R ∧ Diagonal.grade r D + G ≤ R :=
  Finset.mem_filter

/-- An active support has not yet reached the `-60` threshold. -/
lemma live_rank_lt_sixty (q : RangeData r R) (live : ¬ atLimit r D) :
    edgeRank r D < firstSixty (K := r.K) (by have := q.hk; omega) r.δ := by
  change ¬ (r.n ≤ (outer r D).card ∨
      rankThreshold r.K r.δ (edgeRank r D) ≤ -60) at live
  push Not at live
  let J60 := firstSixty (K := r.K) (by have := q.hk; omega) r.δ
  have hJ : rankThreshold r.K r.δ J60 ≤ -60 :=
    (first_spec (K := r.K) (by have := q.hk; omega) r.δ (-60)).1
  have anti := rankThreshold_strictAnti q.hk q.hd q.hu
  by_contra! hle
  have : rankThreshold r.K r.δ (edgeRank r D) ≤ rankThreshold r.K r.δ J60 :=
    anti.antitone hle
  linarith

lemma grade_le_edgeRank (h : exteriorRank r.F r.H ≤ edgeRank r D) :
    Diagonal.grade r D ≤ edgeRank r D := by
  unfold Diagonal.grade
  omega

lemma grade_add_lt (q : RangeData r R)
    (hg : r.g = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-30))
    (hG : G = r.g) (hbase : exteriorRank r.F r.H ≤ edgeRank r D)
    (hlive : edgeRank r D ≤ firstSixty (K := r.K) (by have := q.hk; omega) r.δ + 1) :
    Diagonal.grade r D + G ≤ R := by
  have hmargin := J60_add_G_add_four_le_R q.hk q.hd q.hu
  have hR : R = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-64) := q.rank
  have hgrade := grade_le_edgeRank hbase
  rw [hG, hR, hg]
  omega

lemma seed_common {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    (tr : Along r J P) (q : RangeData r R)
    (hg : r.g = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-30))
    (hG : G = r.g)
    (e : Sym2 V) (he : e ∈ J) :
    {e} ∈ permittedCommon r J R G := by
  have hperm := q.seed J e he
  refine Finset.mem_filter.2 ⟨hperm, ?_⟩
  have hlive : ¬ atLimit r ∅ := q.initial
  have hlt := live_rank_lt_sixty (D := ∅) q hlive
  have hrank : edgeRank r {e} ≤ edgeRank r ∅ + 2 := by
    simpa using rank_incr r ∅ e
  have hbase : exteriorRank r.F r.H ≤ edgeRank r {e} :=
    tr.rank_base (Finset.singleton_subset_iff.2 he)
  have hJ : edgeRank r {e} ≤
      firstSixty (K := r.K) (by have := q.hk; omega) r.δ + 1 := by omega
  exact grade_add_lt q hg hG hbase hJ

/-- Growth stays inside the common permission set once the current support
already lies above the base rank. -/
lemma grow_common_of_base (q : RangeData r R)
    (hg : r.g = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-30))
    (hG : G = r.g)
    (J : Family V) (D : Family V) (hd : D ∈ permittedCommon r J R G)
    (live : ¬ atLimit r D) (e : Sym2 V) (he : e ∈ J)
    (hbase : exteriorRank r.F r.H ≤ edgeRank r (insert e D)) :
    insert e D ∈ permittedCommon r J R G := by
  have hpermD := (Finset.mem_filter.1 hd).1
  have hperm := q.grow J D hpermD live e he
  refine Finset.mem_filter.2 ⟨hperm, ?_⟩
  have hlt := live_rank_lt_sixty q live
  have hrank : edgeRank r (insert e D) ≤ edgeRank r D + 2 := rank_incr r D e
  have hJ : edgeRank r (insert e D) ≤
      firstSixty (K := r.K) (by have := q.hk; omega) r.δ + 1 := by omega
  exact grade_add_lt q hg hG hbase hJ

lemma grow_common {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    (tr : Along r J P) (q : RangeData r R)
    (hg : r.g = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-30))
    (hG : G = r.g)
    (D : Family V) (hd : D ∈ permittedCommon r J R G)
    (live : ¬ atLimit r D) (e : Sym2 V) (he : e ∈ J) :
    insert e D ∈ permittedCommon r J R G := by
  have hsub : insert e D ⊆ J :=
    Finset.insert_subset he (allowed_subset (permittedCommon_subset hd))
  exact grow_common_of_base q hg hG J D hd live e he (tr.rank_base hsub)

end
end NewtonI.Diagonal
