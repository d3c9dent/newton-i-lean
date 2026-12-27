import NewtonI.Occupation.Comparison

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Occupation
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500

namespace Curve
variable {A : Cover.Family} {U₀ U t u p : ℝ} {K : ℕ} {X Y : Curve A U₀ K}

theorem bound_set {J : Set ℝ} (hU : U₀ ≤ U) (ht : t ∈ X.dom Y)
    (hs : J ⊆ X.dom Y) (ha : ∀ u ∈ J, ∀ v ∈ uIcc t u, X.away Y U v)
    (h₁ : ‖X.y Y t‖ ≤ p) (h₂ : ∀ u ∈ J, ‖X.y Y u‖ ≤ p) (hv : U/6 ≤ ‖X.w Y t‖) :
    volume J ≤ ENNReal.ofReal (48*p/U) := by
  have hsub : J ⊆ Icc (t-24*p/U) (t+24*p/U) := by
    intro u hu
    have h := abs_le.mp (hits hU ht (hs hu) (ha _ hu) h₁ (h₂ _ hu) hv)
    exact ⟨by linarith,by linarith⟩
  apply (measure_mono hsub).trans_eq
  rw [Real.volume_Icc]
  congr 1
  ring

/-- Newton-I p:occupation. J can be any interval in the complement
of the open deleted windows. Both comparison directions are allowed. -/
theorem proposition_occupation (X Y : Curve A U₀ K) (hU : U₀ ≤ U) :
    (X.cuts Y).card ≤ 2*K ∧
    ∀ J : Set ℝ, J.OrdConnected → J ⊆ X.dom Y → (∀ v ∈ J, X.away Y U v) →
    ∀ p : ℝ, (∃ t ∈ J, ‖X.y Y t‖ ≤ p ∧ U/6 ≤ ‖X.w Y t‖) →
      volume (J ∩ {u | ‖X.y Y u‖ ≤ p}) ≤ ENNReal.ofReal (48*p/U) := by
  refine ⟨X.card Y,?_⟩
  rintro J hj hs ha p ⟨t,ht,hp,hv⟩
  exact bound_set hU (hs ht) (inter_subset_left.trans hs)
    (fun _ hu _ hm => ha _ (hj.uIcc_subset ht hu.1 hm)) hp (fun _ hu => hu.2) hv

def signature (X Y : Curve A U₀ K) (t : ℝ) := (X.cuts Y).filter (fun r => r ≤ t)
lemma same (ht : X.away Y U t) (hu : X.away Y U u)
    (he : X.signature Y t = X.signature Y u) :
    ∀ v ∈ uIcc t u, X.away Y U v := by
  intro v hv r hr
  have h : r ≤ t ↔ r ≤ u := by
    have hg : r ∈ X.signature Y t ↔ r ∈ X.signature Y u := by rw [he]
    simpa [signature,hr] using hg
  have h₁ := ht r hr
  have h₂ := hu r hr
  by_cases hrt : r ≤ t
  · have hru := h.mp hrt
    rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hru)] at h₂
    have h₃ : window A.n U K + r ≤ v := (le_min (by linarith) (by linarith)).trans hv.1
    exact (le_sub_iff_add_le.mpr h₃).trans (le_abs_self _)
  · have hit := (lt_of_not_ge hrt).le
    have hiu := (lt_of_not_ge (mt h.mpr hrt)).le
    rw [abs_of_nonpos (sub_nonpos.mpr hit)] at h₁
    rw [abs_of_nonpos (sub_nonpos.mpr hiu)] at h₂
    have h₃ : v ≤ r - window A.n U K := hv.2.trans (max_le (by linarith) (by linarith))
    exact (show window A.n U K ≤ -(v-r) by linarith).trans (neg_le_abs _)

end Curve

end
end NewtonI.Occupation
