import NewtonI.Dress.Phase

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

open Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T s : ℝ} {D : ι → Charge 0 b}
    {S : Linear.System 0 T E} {J : Linear.System 0 b E} {w : ℝ → ℝ → ℝ}

def Uniform (J : Linear.System 0 b E) (C : ℝ) :=
  ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b,
    ‖J.transfer t s‖ ≤ C ∧ ‖J.response t s‖ ≤ C*|t-s|

theorem uniform (hc : 0 ≤ M) (h : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, ‖J.transfer t s‖ ≤ M) :
    Uniform J M := by
  intro s hs t ht
  refine ⟨h s hs t ht,ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro z
  have hm (u : ℝ) (hu : u ∈ Icc 0 b) : ‖J.V s (0,z) u‖ ≤ M*‖z‖ :=
    (norm_snd_le (J.transfer u s (0,z))).trans
      (by simpa [Prod.norm_def] using (J.transfer u s).le_of_opNorm_le (h s hs u hu) (0,z))
  have e := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => J.DX s (0,z) hu) hm hs ht
  rw [J.pos_start hs,sub_zero,Real.norm_eq_abs,mul_right_comm] at e
  exact e

lemma Comparison.uniform_of_price (h : Comparison D S J w B) (hr : 0 < r)
    (hc : 0 ≤ M) (hcost : bound D r B ≤ M) : Uniform J M :=
  uniform hc (fun _ hs _ ht => (h.transfer hr hs ht).trans hcost)

end
end NewtonI.Dress
