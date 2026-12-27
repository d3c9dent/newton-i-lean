import NewtonI.Focus.Crude
import NewtonI.Selection.Stamp

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Focus
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R S : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {k c d Z : ℝ} {l : PairId A.n}

open CoulombR3.Section3

abbrev wordBin := tag A.D.B.hT R.P.sample
lemma bin_meas : Measurable R.wordBin :=
  measurable_to_countable (fun _ => tag_meas A.D.B.hT R.P.sample _)
lemma bin_mono : MonotoneOn R.wordBin (R.commonSet S) := by
  intro t ht u hu h
  have hm := R.common_T S
  by_cases hp : 0 < t
  · rw [wordBin,tag,dite_eq_left (show t ∈ Ioc 0 A.T from ⟨hp,ht.2.trans hm⟩),
      tag,dite_eq_left (show u ∈ Ioc 0 A.T from ⟨hp.trans_le h,hu.2.trans hm⟩),Fin.mk_le_mk]
    exact Nat.sub_le_sub_right (Nat.ceil_mono
      (div_le_div_of_nonneg_right h (blockLen_pos A.D.B.hT R.P.sample).le)) _
  have he : t ∉ Ioc 0 A.T := fun hw => hp hw.1
  rw [wordBin,tag,dite_eq_right he]
  exact Nat.zero_le _

variable (j : Fin (blockCount R.N))
abbrev tagZone := Ioc 0 (R.commonTime S) ∩ R.wordBin ⁻¹' {j}
lemma zone_meas : MeasurableSet (R.tagZone S j) :=
  measurableSet_Ioc.inter (R.bin_meas (measurableSet_singleton _))
lemma zone_le :
    R.tagZone S j ⊆ blockTrunc A.T R.N (R.commonTime S) (j.val+1) := by
  intro t h
  have hu := (stamp_iff A.D.B.hT R.P.sample j
    (show t ∈ Ioc 0 A.T from ⟨h.1.1,h.1.2.trans (R.common_T S)⟩)).mp h.2
  rw [blockTrunc,blockSet,Nat.add_sub_cancel]
  exact ⟨⟨hu.1.le,hu.2⟩,h.1.1.le,h.1.2⟩

lemma tag_eq (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in R.commonSet S ∩ R.wordBin ⁻¹' {j}, f t) = ∫⁻ t in R.tagZone S j, f t := by
  rw [Measure.restrict_congr_set ((Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=R.commonTime S)
    (μ:=volume)).symm.inter (show (R.wordBin ⁻¹' {j}) =ᵐ[volume] R.wordBin ⁻¹' {j} from .rfl))]

lemma both_part (l : PairId A.n) :
    (R.G.extra (R.label l)).both (j.val+1) =
      R.partW l j + prevWeight R.partW l j := by
  rw [Extra.both,Nat.add_sub_cancel,add_comm,prevWeight]
  split
  next hj =>
    unfold partW
    dsimp only
    rw [Nat.sub_add_cancel hj]
  next hj =>
    rw [partW,show j.val = 0 by omega,Extra.stamp_zero]

end
end NewtonI.Physical.Trial
