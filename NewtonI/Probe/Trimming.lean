import NewtonI.Probe.Pairing

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600


variable {J G H : Set ℝ} {e : ℝ}
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}

lemma trim (hm : MeasurableSet H) (hs : H ⊆ J) (ht : volume J < ⊤)
    (hi : IntegrableOn f J) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ t ∈ J, ‖f t‖ ≤ C)
    (he : volume.real (J \ H) ≤ e) :
    ‖(∫ t in J, f t)-(∫ t in H,f t)‖ ≤ C*e := by
  have hd := integral_inter_add_sdiff (μ:=volume) hm hi
  rw [inter_eq_self_of_subset_right hs] at hd
  rw [← hd,add_sub_cancel_left]
  exact (norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt ht)
    (fun _ h => hf _ h.1)).trans (mul_le_mul_of_nonneg_left he hc)

lemma trim_both (hm : MeasurableSet H) (hj : H ⊆ J) (hg : H ⊆ G)
    (ht : volume J < ⊤) (ht' : volume G < ⊤)
    (hi : IntegrableOn f J) (hi' : IntegrableOn g G) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ t ∈ J, ‖f t‖ ≤ C) (hg' : ∀ t ∈ G, ‖g t‖ ≤ C)
    (he : volume.real (J \ H) ≤ e) (he' : volume.real (G \ H) ≤ e)
    {b : ℝ} (h : ‖∫ t in H, f t-g t‖ ≤ b) :
    ‖(∫ t in J, f t)-(∫ t in G,g t)‖ ≤ b+2*C*e := by
  rw [integral_sub (hi.mono_set hj) (hi'.mono_set hg)] at h
  have h₁ := trim hm hj ht hi hc hf he
  have h₂ := trim hm hg ht' hi' hc hg' he'
  rw [norm_sub_rev] at h₂
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (∫ t in J,f t) (∫ t in H,f t) (∫ t in G,g t)
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (∫ t in H,f t) (∫ t in H,g t) (∫ t in G,g t)
  linarith only [h,h₁,h₂,h₃,h₄]
end

/-- Bounds on the two errors after rounding a short window. -/
structure Trimming (J G H : Set ℝ) (e : ℝ) : Prop where
  jm : MeasurableSet J
  gm : MeasurableSet G
  hm : MeasurableSet H
  hj : H ⊆ J
  hg : H ⊆ G
  lost : volume.real (J \ H) ≤ e
  extra : volume.real (G \ H) ≤ e

lemma Trimming.outside {J' : Set ℝ} (w : Trimming J G H e) (h : J' ⊆ J)
    (ht : volume J < ⊤) : volume.real (J' \ (J' ∩ H)) ≤ e :=
  (measureReal_mono (show J' \ (J' ∩ H) ⊆ J \ H from
    fun _ x => ⟨h x.1,fun hh => x.2 ⟨x.1,hh⟩⟩)
    ((measure_mono sdiff_subset).trans_lt ht).ne).trans w.lost


end
end NewtonI.Probe
