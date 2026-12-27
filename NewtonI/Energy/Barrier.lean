import NewtonI.Energy.Fubini
import NewtonI.Energy.Characteristics
import NewtonI.Tube.Exit

/-! A finite absolute work integral precludes a zero of the separation.
The derivative of 1/r is used only on a strictly separated prefix. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
namespace Energy
variable {r g : ℝ → ℝ} {t : ℝ}

theorem finite_work (ht : 0 ≤ t) (hc : ContinuousOn r (Icc 0 t)) (hr : 0 < r 0)
    (hd : ∀ u ∈ Ioo 0 t, 0 < r u → HasDerivAt (fun s => (r s)⁻¹) (g u) u)
    (hi : IntegrableOn g (Icc 0 t)) :
    (∀ u ∈ Icc 0 t, 0 < r u) ∧ (r t)⁻¹ - (r 0)⁻¹ = ∫ u in Icc 0 t, g u := by
  have h (v : ℝ) (hv : v ∈ Icc 0 t) (hp : ∀ u ∈ Icc 0 v, 0 < r u) :
      (r v)⁻¹ - (r 0)⁻¹ = ∫ u in Icc 0 v, g u := by
    have h₀ : Icc 0 v ⊆ Icc 0 t := Icc_subset_Icc_right hv.2
    exact ftc (f:=fun u => (r u)⁻¹) hv.1 ((hc.mono h₀).inv₀ (fun u hu => (hp u hu).ne'))
      (fun u hu => hd u ⟨hu.1,hu.2.trans_le hv.2⟩ (hp u (Ioo_subset_Icc_self hu))) (hi.mono_set h₀)
  suffices hh : ∀ u ∈ Icc 0 t, 0 < r u from ⟨hh,h t ⟨ht,le_rfl⟩ hh⟩
  let G := ∫ u in Icc 0 t, |g u|
  have hg : 0 ≤ G := integral_nonneg (fun _ => abs_nonneg _)
  let δ := ((r 0)⁻¹ + G + 1)⁻¹
  have hp : 0 < δ := by unfold δ; positivity
  have h₀ : δ ≤ r 0 := (inv_anti₀ (inv_pos.mpr hr)
    (by linarith : (r 0)⁻¹ ≤ (r 0)⁻¹+G+1)).trans_eq (inv_inv _)
  intro u hu
  by_contra! hz
  have hh : ContinuousOn (fun s => -r s) (uIcc 0 u) :=
    hc.neg.mono (uIcc_subset_Icc ⟨le_rfl,ht⟩ hu)
  obtain ⟨v,hv,he,hv'⟩ := Tube.first_exit hh (neg_le_neg h₀) (neg_le_neg (hz.trans hp.le))
  rw [uIcc_of_le hu.1] at hv
  rw [uIcc_of_le hv.1] at hv'
  have ht' : v ∈ Icc 0 t := ⟨hv.1,hv.2.trans hu.2⟩
  have hw := h v ht' (fun s hs => hp.trans_le (neg_le_neg_iff.mp (hv' s hs)))
  have h₁ := abs_integral_le_integral_abs (μ:=volume.restrict (Icc 0 v)) (f:=g)
  have h₂ : (∫ s in Icc 0 v, |g s|) ≤ G := setIntegral_mono_set hi.abs
    (ae_of_all _ (fun _ => abs_nonneg _)) (ae_of_all _ (fun _ hs => Icc_subset_Icc_right ht'.2 hs))
  have he' : r v = δ := neg_injective he
  rw [he',show δ⁻¹ = (r 0)⁻¹+G+1 from inv_inv _] at hw
  linarith only [hw,(abs_le.mp (h₁.trans h₂)).2]

end Energy

namespace NewtonBackground
open Energy
variable (B : NewtonBackground) {t : ℝ}

theorem pair_work (ht : t ∈ Icc 0 B.T) {z : PairPoint} (hz : z.1.1 ≠ z.2.1)
    (hi : IntegrableOn (fun u => rate (B.both u z)) (Icc 0 t)) :
    (∀ u ∈ Icc 0 t, (B.Φ u z.1).1 ≠ (B.Φ u z.2).1) ∧
    invDist (B.both t z) - invDist z = ∫ u in Icc 0 t, rate (B.both u z) := by
  let r (s) := ‖(B.Φ s z.1).1 - (B.Φ s z.2).1‖
  have hc : ContinuousOn r (Icc 0 t) :=
    ((B.hΦ_cont_pos z.1).sub (B.hΦ_cont_pos z.2)).norm.mono (Icc_subset_Icc_right ht.2)
  have hr : 0 < r 0 := by unfold r; rw [B.Phi_zero,B.Phi_zero]; exact norm_sub_pos_iff.mpr hz
  have hd (u) (hu : u ∈ Ioo 0 t) (hp : 0 < r u) :
      HasDerivAt (fun s => (r s)⁻¹) (rate (B.both u z)) u :=
    B.pairD ⟨hu.1,hu.2.trans_le ht.2⟩ _ hp
  obtain ⟨h₁,h₂⟩ := finite_work ht.1 hc hr hd hi
  have he : r 0 = ‖z.1.1-z.2.1‖ := by unfold r; rw [B.Phi_zero,B.Phi_zero]
  rw [he] at h₂
  exact ⟨fun u hu => norm_sub_pos_iff.mp (h₁ u hu),h₂⟩

end NewtonBackground
end
end NewtonI
