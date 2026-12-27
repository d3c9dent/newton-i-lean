import NewtonI.Moment.Load

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Moment
noncomputable section
set_option maxHeartbeats 950000

open scoped Interval
variable {a b c t u E m : ℝ}

variable {X F : ℝ → ℝ}

lemma restrict {f : ℝ → ℝ} (h : IntervalIntegrable f volume a b) (ho : a ≤ b) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume a t :=
  h.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le ho]; exact Icc_subset_Icc_right ht.2)
lemma budget {f : ℝ → ℝ} (h : IntervalIntegrable f volume a b)
    (hn : ∀ u ∈ Icc a b, 0 ≤ f u) (ht : t ∈ Icc a b) :
    (∫ u in a..t, f u) ≤ ∫ u in a..b, f u :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall
      (fun _ hu => hn _ (Ioc_subset_Icc_self hu)))) h

structure Control (L H : Load a b) (E : ℝ) (X F : ℝ → ℝ) : Prop where
  seed : 0 ≤ E
  meas : AEStronglyMeasurable X (volume.restrict (Icc a b))
  int : IntervalIntegrable F volume a b
  pos : ∀ t ∈ Icc a b, 0 ≤ X t
  nn : ∀ t ∈ Icc a b, 0 ≤ F t
  forcing : ∀ t ∈ Icc a b, F t ≤ (L.f t + H.f t)*X t
  duhamel : ∀ t ∈ Icc a b, X t ≤ (t-a)*E + ∫ u in a..t, (t-u)*F u

namespace Load
variable (L H : Load a b) (d : Control L H E X F)

def Y (X : ℝ → ℝ) (t : ℝ) := X t / L.G H t

include d
lemma zero : X a = 0 := by
  have ht : a ∈ Icc a b := ⟨le_rfl,L.order⟩
  exact le_antisymm (by simpa using d.duhamel a ht) (d.pos _ ht)
lemma Y_nn (ht : t ∈ Icc a b) : 0 ≤ L.Y H X t :=
  div_nonneg (d.pos t ht) (L.G_nn H ht.1)
lemma recover (ht : t ∈ Icc a b) : X t = L.G H t*L.Y H X t := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simp [Y,L.zero H d]
  · exact (mul_div_cancel₀ _ ((sub_pos.mpr h).trans_le (L.G_min H ht.1)).ne').symm

lemma Y_bdd (ht : t ∈ Icc a b) : L.Y H X t ≤ E + ∫ x in a..b, F x := by
  have hn := add_nonneg d.seed (intervalIntegral.integral_nonneg (μ:=volume) L.order d.nn)
  rcases ht.1.eq_or_lt with he|he
  · subst t
    simpa [Y,L.zero H d]
  have hi := restrict d.int L.order ht
  have h₁ : (∫ x in a..t, (t-x)*F x) ≤ ∫ x in a..t, (t-a)*F x :=
    intervalIntegral.integral_mono_on ht.1 (hi.continuousOn_mul (by fun_prop))
      (hi.const_mul _) (fun x hx => mul_le_mul_of_nonneg_right (sub_le_sub_left hx.1 t)
        (d.nn x (Icc_subset_Icc_right ht.2 hx)))
  rw [intervalIntegral.integral_const_mul] at h₁
  rw [Y,div_le_iff₀ ((sub_pos.mpr he).trans_le (L.G_min H ht.1))]
  apply (d.duhamel _ ht).trans
  apply (add_le_add le_rfl h₁).trans
  rw [← mul_add,mul_comm _ (L.G H t)]
  exact mul_le_mul (L.G_min H ht.1) (add_le_add le_rfl (budget d.int d.nn ht))
    (add_nonneg d.seed (intervalIntegral.integral_nonneg ht.1 (fun _ hx =>
      d.nn _ (Icc_subset_Icc_right ht.2 hx)))) (L.G_nn H ht.1)

lemma Y_int : IntervalIntegrable (fun t => L.W₂ H t * L.Y H X t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le L.order]
  have hm : AEStronglyMeasurable (L.Y H X) (volume.restrict (Icc a b)) :=
    (d.meas.aemeasurable.div (L.G_meas H).aemeasurable).aestronglyMeasurable
  apply ((intervalIntegrable_iff_integrableOn_Icc_of_le L.order).mp
    (L.W₂_int H)).mul_bdd (c:=E+∫ x in a..b, F x) hm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (L.Y_nn H d hx)]
  exact L.Y_bdd H d hx

lemma paid (hu : u ∈ Icc a b) (ht : u ≤ t) :
    (t-u)*F u ≤ L.G H t * (L.W₂ H u * L.Y H X u) := by
  apply (mul_le_mul_of_nonneg_left (d.forcing u hu) (sub_nonneg.mpr ht)).trans
  rw [L.recover H d hu]
  have h := H.gap_bound L hu.1 ht
  rw [H.G_flip L,H.G_flip L] at h
  unfold W₂ W
  have h₁ := mul_le_mul_of_nonneg_right (L.gap_bound H hu.1 ht)
    (mul_nonneg (L.nn _ hu) (L.Y_nn H d hu))
  have h₂ := mul_le_mul_of_nonneg_right h (mul_nonneg (H.nn _ hu) (L.Y_nn H d hu))
  linarith only [h₁,h₂]
end Load

end
end NewtonI.Moment
