import NewtonI.Slow.Paper
import NewtonI.Bulk.Proposition

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}


/-! We take the union of the two strong rows, before using the
bulk remainder theorem. Its strict cardinality bound leaves the
same omission set admissible in both prefixes. -/
def row (P Q : Trial A) (i : Fin A.n) := P.strongSet i ∪ Q.strongSet i

lemma degree (p : P.Stopped) (i : Fin A.n) : (P.strongSet i).card < P.q.K :=
  (Finset.card_le_card (P.strong_retained i)).trans_lt
    (Mask.degree _ p.stars (P.mask p).threshold P.ready.tree i)
lemma mem (h : j ∈ row P Q i) : i ≠ j :=
  (Finset.mem_union.mp h).elim (fun h => (P.strong_mem.mp h).1)
    (fun h => (Q.strong_mem.mp h).1)
lemma size (p : P.Stopped) (q : Q.Stopped) (w : P.q = Q.q) (i : Fin A.n) :
    (row P Q i).card < 2 * P.q.K := by
  have l := degree p i
  have a := degree q i
  rw [← w] at a
  exact (Finset.card_union_le _ _).trans_lt (by omega)
lemma admissible (p : P.Stopped) (q : Q.Stopped) (w : P.q = Q.q) (i : Fin A.n) :
    P.omitSet i (row P Q i) ∧ Q.omitSet i (row P Q i) := by
  have g := size p q w i
  have h : i ∉ row P Q i := fun m => mem m rfl
  refine ⟨⟨h,g,fun _ ij b => Finset.mem_union_left _ (P.strong_mem.mpr ⟨ij,b⟩)⟩,
    h,?_,fun _ ij b => Finset.mem_union_right _ (Q.strong_mem.mpr ⟨ij,b⟩)⟩
  rwa [← w]

def dev (P : Trial A) (i : Fin A.n) (t : ℝ) := P.P.V i t - (P.P.x i).2 - ∫ u in (0:ℝ)..t, P.P.E i u
def delta (P Q : Trial A) (i : Fin A.n) (t : ℝ) := dev P i t - dev Q i t
def impact (P Q : Trial A) (i j : Fin A.n) (t : ℝ) := P.P.push i j t - Q.P.push i j t
def phase (P Q : Trial A) (i : Fin A.n) (t : ℝ) :=
  ‖P.P.X i t-Q.P.X i t‖ + ‖P.P.V i t-Q.P.V i t‖

lemma decomposition (P : Trial A) {T : Finset (Fin A.n)} (hi : i ∉ T) (ht : t ∈ P.P.J) :
    dev P i t = P.remainder i T t + ∑ j ∈ T, P.P.push i j t := by
  have h := P.rem_inc i T ht (show 0 ∈ Icc (0:ℝ) t from ⟨le_rfl,ht.1⟩)
  rw [P.remainder_zero,sub_zero] at h
  simp_rw [← P.kick_inc _ _ ht (show 0 ∈ Icc (0:ℝ) t from ⟨le_rfl,ht.1⟩)] at h
  simp only [Prefix.push,intervalIntegral.integral_same,sub_zero] at h
  have e : (∑ j ∈ Trial.live i T, P.P.push i j t) =
      (∑ j, P.P.push i j t) - ∑ j ∈ T, P.P.push i j t := by
    rw [Trial.live,Finset.sum_sdiff_eq_sub (Finset.subset_univ _),excluded,Finset.sum_insert hi,
      P.P.push_self,zero_add]
  change P.remainder i T t = (∑ j ∈ Trial.live i T, P.P.push i j t) - _ at h
  rw [e] at h
  rw [dev,P.P.vel_eq i ht,h,intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  abel

lemma deviation (ht : t ∈ P.commonSet Q) :
    delta P Q i t = P.remainder i (row P Q i) t - Q.remainder i (row P Q i) t +
      ∑ j ∈ row P Q i, impact P Q i j t := by
  have w : i ∉ row P Q i := fun m => mem m rfl
  simp only [delta,decomposition P w (P.common_left Q ht),
    decomposition Q w (P.common_right Q ht), impact, Finset.sum_sub_distrib]
  abel

end
end NewtonI.Restore

