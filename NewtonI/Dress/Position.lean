import NewtonI.Dress.Propagation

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

namespace Comparison
variable (h : Comparison D S J w B)
include h
lemma positive : 0 ≤ B := zero_le_one.trans h.large

lemma driven (hs : s ∈ Icc 0 b) (z : E × E) :
    From D s (w s) (fun u => ‖J.X s z u‖) (B * ‖z‖) := by
  intro t ht
  have ht' := uIcc_subset_Icc hs ht
  let f (u : ℝ) := S.response t u (correction S J s z u)
  have hc : ContinuousOn f (Icc 0 b) :=
    ((S.response_ct t).mono h.sub).clm_apply (h.ct _ _)
  refine ⟨fun u => ‖f u‖,hc.norm.mono ht',?_,?_⟩
  · dsimp only
    rw [h.position hs ht]
    refine (norm_add_le ..).trans (add_le_add ?_ (norm_on f))
    refine (norm_fst_le (S.transfer t s z)).trans (((S.transfer t s).le_of_opNorm_le
      (h.phase _ hs _ ht) z).trans ?_)
    exact le_mul_of_one_le_right (mul_nonneg h.positive (norm_nonneg _)) (h.lower _ hs _ ht)
  intro u hu
  have hw := zero_le_one.trans (h.lower _ hs _ (ht' hu))
  have hn : ‖f u‖ ≤ ‖S.response t u‖ * (‖J.L u - S.L u‖ * ‖J.X s z u‖) := by
    apply ((S.response t u).le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left ((J.L u - S.L u).le_opNorm _) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * w s u)).trans ?_
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.step s hs t ht u hu) (norm_nonneg _)

lemma pos_bound (hr : 0 < r) (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (z : E × E) :
    ‖J.X s z t‖ ≤ (2*B^3*Real.exp (r*b)*price D r)*‖z‖ := by
  have hm := h.positive
  have hh := both D hr (h.lower s hs) (mul_nonneg hm (norm_nonneg z))
    (h.driven hs z) (J.cx s z).norm (fun _ _ => norm_nonneg _) hs ht
  have he : |t-s| ≤ b := abs_sub_le_iff.mpr ⟨by linarith [ht.2,hs.1],by linarith [hs.2,ht.1]⟩
  have hp := zero_le_one.trans (price_ge D hr)
  calc
    _ ≤ _ := hh
    _ ≤ 2*(B*‖z‖)*(B^2*Real.exp (r*b)*price D r) := by
      gcongr
      exact h.upper s hs t ht
    _ = _ := by ring

end Comparison

end
end NewtonI.Dress
