import NewtonI.Dress.Profile
import NewtonI.Transfer.Robust

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

open Linear Linear.System Transfer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T σ : ℝ} {k : ℕ}
    {P : Profile T σ M k} {S : Linear.System 0 T E} {J : Linear.System 0 b E}

theorem extend (h : Stable P S B) (hb : b ≤ T)
    (hd : ∀ v ∈ Icc 0 b, ‖J.L v-S.L v‖ ≤ B) :
    ∃ G : Linear.System 0 T E, Controls P G ∧ EqOn G.L J.L (Icc 0 b) := by
  let F (v : ℝ) := J.L (min v b) - S.L (min v b)
  have he : MapsTo (fun v => min v b) (Icc 0 T) (Icc 0 b) :=
    fun v hv => ⟨le_min hv.1 J.span,min_le_right _ _⟩
  have hc : ContinuousOn F (Icc 0 T) :=
    (J.cont.sub (S.cont.mono (Icc_subset_Icc_right hb))).comp
      ((continuous_id.min continuous_const).continuousOn) he
  refine ⟨_,h.added F hc (fun v hv => hd _ (he hv)),?_⟩
  intro v hv
  change S.L v + (J.L (min v b) - S.L (min v b)) = J.L v
  rw [min_eq_left hv.2,add_sub_cancel]

lemma centre_sub {S : Linear.System 0 T R3} {J : Linear.System 0 b R3} (v : ℝ) :
    ‖J.withCentre.L v-S.withCentre.L v‖ ≤ ‖J.L v-S.L v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖injX (J.L v (outX z))-injX (S.L v (outX z))‖ ≤ _
  rw [← map_sub,injX_norm]
  exact ((J.L v-S.L v).le_opNorm (outX z)).trans
    (mul_le_mul_of_nonneg_left (outX_norm z) (norm_nonneg _))

end
end NewtonI.Dress
