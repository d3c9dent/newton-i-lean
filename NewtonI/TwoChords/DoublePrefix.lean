-- Adapted from CoulombR3/Section3/DoublePrefix.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleTwoMarks
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {i j k n l : ℕ}
    {x y z u v : V} {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' x₁ x₂ y₁ y₂ : ℝ} {L₀ : ℝ≥0∞}

variable {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

lemma peak_mono {J₁ : Set ℝ} (s : J ⊆ J₁) : peak J b δ X Z ≤ peak J₁ b δ X Z :=
  mul_le_mul' le_rfl (lintegral_mono_set s)

def untilTime (B : Coarse.Kit) (t : ℝ) := B.interval ∩ Iic t

lemma until_meas (B : Coarse.Kit) (t : ℝ) : MeasurableSet (untilTime B t) :=
  measurableSet_Icc.inter measurableSet_Iic

def accepted (B : Coarse.Kit) (X Z : ℝ → PhasePoint) (b δ : ℝ) (L₀ : ℝ≥0∞) :=
  B.interval ∩ {t | peak (untilTime B t) b δ X Z ≤ L₀}

lemma accepted_m (B : Coarse.Kit) (X Z : ℝ → PhasePoint) (b δ : ℝ) (L₀ : ℝ≥0∞) :
    MeasurableSet (accepted B X Z b δ L₀) := by
  have m : Monotone (fun t => peak (untilTime B t) b δ X Z) :=
    fun _ _ a => peak_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr a))
  exact measurableSet_Icc.inter (measurableSet_le m.measurable measurable_const)

lemma prefix_cover (sub : J ⊆ B.interval) (ex : J.Nonempty) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ n, u n ∈ J) ∧ J ⊆ ⋃ n, untilTime B (u n) := by
  have hi : BddAbove J := ⟨B.T,fun t h => (sub h).2⟩
  by_cases yes : sSup J ∈ J
  · exact ⟨fun _ => sSup J,monotone_const,fun _ => yes,fun x h =>
      mem_iUnion.mpr ⟨0,sub h,le_csSup hi h⟩⟩
  obtain ⟨u,m,v,d⟩ := exists_seq_tendsto_sSup ex hi
  refine ⟨u,m,d,?_⟩
  intro x h
  have low : x < sSup J := (le_csSup hi h).lt_of_ne (fun e => yes (e ▸ h))
  obtain ⟨n,k⟩ := (v.eventually (lt_mem_nhds low)).exists
  exact mem_iUnion.mpr ⟨n,sub h,k.le⟩

lemma peak_cap (sub : J ⊆ B.interval)
    (ok : ∀ t ∈ J, peak (untilTime B t) b δ X Z ≤ L₀) :
    peak J b δ X Z ≤ L₀ := by
  rcases J.eq_empty_or_nonempty with h|h
  · simp [peak,BTest,h]
  obtain ⟨u,m,c,s⟩ := prefix_cover sub h
  have d : Directed (· ⊆ ·) (fun n => untilTime B (u n)) :=
    (show Monotone (fun n => untilTime B (u n)) from fun i j h =>
      inter_subset_inter_right _ (Iic_subset_Iic.mpr (m h))).directed_le
  refine (peak_mono s).trans ?_
  unfold peak BTest
  rw [setLIntegral_iUnion_of_directed _ d,ENNReal.mul_iSup]
  exact iSup_le fun i => ok _ (c i)

end
end NewtonI.TwoChords
