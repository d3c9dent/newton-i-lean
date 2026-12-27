import NewtonI.Probe.Thresholds
import NewtonI.Probe.Trimming

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

namespace Trace
variable {R : ℝ} {P Q : Trace R} {J G : Set ℝ} {t u : ℝ}

variable {H : Set ℝ} {e : ℝ}
lemma power (h : t ∈ P.keep J) (ν : ℕ) : P.B ν t ≤ (R^ν)⁻¹ :=
  inv_anti₀ (pow_pos P.pos _) (pow_le_pow_left₀ P.pos.le (P.rr h) ν)
lemma K_bound (h : t ∈ P.keep J) : ‖P.K t‖ ≤ (R^2)⁻¹ := by
  rw [K,norm_gravity]
  exact power h _

theorem absolute (a : J ⊆ P.dom) (b : G ⊆ Q.dom)
    (w : Trimming J G H e) (h : ∀ t ∈ H, Compared P Q t t)
    {ν : ℕ} (hn : ν ≤ 3) :
    P.A J ν ≤ 8*Q.H G ν+(R^ν)⁻¹*e := by
  have ht := (measure_mono a).trans_lt P.dom_finite
  let Z := P.keep J ∩ H
  have hs : Z ⊆ Q.wide G :=
    fun _ hz => ⟨w.hg hz.2,(h _ hz.2).widen hz.1.2⟩
  have hi := P.int_keep a ν
  have hq := Q.int_wide b ν
  have he : ‖P.A J ν-(∫ t in Z,P.B ν t)‖ ≤ (R^ν)⁻¹*e :=
    trim ((P.meas_keep a w.jm).inter w.hm) inter_subset_left
      ((measure_mono inter_subset_left).trans_lt ht) hi (inv_nonneg.mpr (pow_nonneg P.pos.le _))
      (fun t h' => (Real.norm_of_nonneg (P.nn ν t)).le.trans (power h' ν))
      (w.outside inter_subset_left ht)
  rw [Real.norm_eq_abs] at he
  have hZ : (∫ t in Z,P.B ν t) ≤ 8*Q.H G ν := by
    calc
      _ ≤ (∫ t in Z,(8:ℝ)*Q.B ν t) :=
        setIntegral_mono_on (hi.mono_set inter_subset_left) ((hq.mono_set hs).const_mul _)
          ((P.meas_keep a w.jm).inter w.hm) (fun t hz => (h t hz.2).inverse hz.1.2 ν hn)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hq
          (Eventually.of_forall (Q.nn ν)) (Eventually.of_forall fun _ hx => hs hx)) (by norm_num)
  linarith only [hZ,(abs_le.mp he).2]

lemma avoid (a : J ⊆ P.dom) (b : G ⊆ Q.dom)
    (w : Trimming J G H e) (h : ∀ t ∈ H, Compared P Q t t)
    (hn : ¬ Q.hit G 20) :
    ‖P.F J-Q.F G‖ ≤ 32*R*Q.H G 3 + 2*(R^2)⁻¹*e := by
  have hh := fun t (ht : t ∈ H) => (h _ ht).far (lt_of_not_ge
    (fun h₀ => hn ⟨t,w.hg ht,h₀⟩))
  have hp : H ⊆ P.keep J := fun _ ht => ⟨w.hj ht,(hh _ ht).1⟩
  have hq : H ⊆ Q.keep G := fun _ ht => ⟨w.hg ht,(hh _ ht).2.1⟩
  have hf := (measure_mono a).trans_lt P.dom_finite
  have hg := (measure_mono b).trans_lt Q.dom_finite
  refine trim_both w.hm hp hq ((measure_mono inter_subset_left).trans_lt hf)
    ((measure_mono inter_subset_left).trans_lt hg) (P.int_K a) (Q.int_K b)
    (by positivity) (fun _ => K_bound) (fun _ => K_bound)
    ((measureReal_mono (sdiff_subset_sdiff_left inter_subset_left)
      ((measure_mono sdiff_subset).trans_lt hf).ne).trans w.lost)
    ((measureReal_mono (sdiff_subset_sdiff_left inter_subset_left)
      ((measure_mono sdiff_subset).trans_lt hg).ne).trans w.extra) ?_
  have hw := hq.trans Q.widen
  have hf' := Q.int_wide b 3
  have h₀ := P.pos
  apply le_trans (norm_integral_le_of_norm_le ((hf'.mono_set hw).const_mul (32*R))
    ((ae_restrict_mem w.hm).mono (fun t ht => (hh t ht).2.2)))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hf' (Eventually.of_forall (Q.nn _))
      (Eventually.of_forall fun _ ht => hw ht)) (by positivity)

/-- Only the enlarged hit list costs a full one-characteristic bound. -/
theorem signed (a : J ⊆ P.dom) (b : G ⊆ Q.dom)
    (w : Trimming J G H e) (h : ∀ t ∈ H, Compared P Q t t)
    (he : 0 ≤ e) {D : ℝ} (hp : P.H P.dom 2 ≤ D) (hq : Q.H Q.dom 2 ≤ D) :
    ‖P.F J-Q.F G‖ ≤ (32*R*Q.H G 3+2*(R^2)⁻¹*e) + (if Q.hit G 20 then 2*D else 0) := by
  by_cases hh : Q.hit G 20
  · rw [ite_eq_left hh]
    apply (norm_sub_le _ _).trans
    have h₀ := P.pos
    have h₁ := Q.H_nn G 3
    have h₂ : 0 ≤ 32*R*Q.H G 3+2*(R^2)⁻¹*e := by positivity
    linarith only [h₂,(P.F_le a).trans hp,(Q.F_le b).trans hq]
  · rw [ite_eq_right hh,add_zero]
    exact avoid a b w h hh

end Trace

end
end NewtonI.Probe
