import NewtonI.Dress.Position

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

def sumMass (D : ι → Charge a b) := ∑ i, (D i).m
def bound (D : ι → Charge 0 b) (r B : ℝ) :=
  B + B * (2*B^3*Real.exp (r*b)*price D r) * sumMass D

lemma mass_nn : 0 ≤ sumMass D := Finset.sum_nonneg (fun i _ => (D i).mn)

lemma segment (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) :
    (∫ u in min s t..max s t, total D u) ≤ sumMass D := by
  have sp := uIcc_subset_Icc hs ht
  unfold total
  rw [intervalIntegral.integral_finsetSum (f:=fun i => (D i).f)
    (fun i _ => ((D i).cont.mono sp).intervalIntegrable_of_Icc (min_le_max ..))]
  exact Finset.sum_le_sum fun i _ =>
    (D i).cost_sub (sp (left_mem_Icc.mpr min_le_max)) (sp (right_mem_Icc.mpr min_le_max)) (min_le_max ..)

namespace Comparison
variable (h : Comparison D S J w B)
include h
lemma transfer (hr : 0 < r) (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) :
    ‖J.transfer t s‖ ≤ bound D r B := by
  let L := 2*B^3*Real.exp (r*b)*price D r
  have hm := h.positive
  have hp := zero_le_one.trans (price_ge D hr)
  have hc := mass_nn (D:=D)
  have hL : 0 ≤ L := by unfold L;positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold bound;positivity)
  intro z
  let f (u : ℝ) := S.transfer t u (0,correction S J s z u)
  let δ := B*L*‖z‖
  have dn : 0 ≤ δ := by unfold δ;positivity
  have hf : ContinuousOn f (Icc 0 b) :=
    ((S.transfer_ct t).mono h.sub).clm_apply (continuousOn_const.prodMk (h.ct _ _))
  have hu := uIcc_subset_Icc hs ht
  have hi : IntervalIntegrable (fun u => ‖f u‖) volume (min s t) (max s t) :=
    (hf.norm.mono hu).intervalIntegrable_of_Icc (min_le_max ..)
  have hδ : IntervalIntegrable (total D) volume (min s t) (max s t) :=
    ((total_cont D).mono hu).intervalIntegrable_of_Icc (min_le_max ..)
  have step (u) (hv : u ∈ uIcc s t) : ‖f u‖ ≤ δ * total D u := by
    have ha := hu hv
    have hn : ‖correction S J s z u‖ ≤ total D u * (L*‖z‖) :=
      ((J.L u - S.L u).le_opNorm _).trans (mul_le_mul (h.change _ ha) (h.pos_bound hr hs ha z)
        (norm_nonneg _) (total_nn _ ha))
    apply ((S.transfer t u).le_of_opNorm_le (h.phase _ ha _ ht) _).trans
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hn hm).trans_eq (by unfold δ;ring)
  rw [h.propagate hs ht]
  apply (norm_add_le ..).trans
  unfold bound
  rw [add_mul]
  apply add_le_add ((S.transfer t s).le_of_opNorm_le (h.phase _ hs _ ht) z)
  apply (norm_on f).trans
  apply (intervalIntegral.integral_mono_on min_le_max hi (hδ.const_mul δ) step).trans
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (segment hs ht) dn).trans_eq (by unfold δ L;ring)
end Comparison

end
end NewtonI.Dress
