import CoulombR3.Section2.BackgroundTransport
open MeasureTheory Set Filter Function
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section

/-- The time window and field norm of eq:fieldnorm. -/
structure Window (B : VlasovBackground) where
  a : ℝ
  ha : 0 < a
  ht : a ≤ B.T
  D : ℝ → ℝ
  nn : ∀ t ∈ Icc 0 B.T, 0 ≤ D t
  int : IntegrableOn D (Icc 0 B.T)
  lip : ∀ t ∈ Icc 0 B.T, ∀ x y, ‖B.E t x - B.E t y‖ ≤ D t * ‖x-y‖
  budget : ∫ t in Icc 0 B.T, (t+a)*D t ≤ 1/16

variable {B : VlasovBackground}
def extend (W : Window B) : ExtendedBackground where
  toVlasovBackground := B
  Tbar := W.a
  hTbar := W.ha
  hTbar_le := W.ht
  D0 := (Icc 0 B.T).indicator W.D
  hD0_nn t := by
    by_cases h : t ∈ Icc 0 B.T
    · simpa [h] using W.nn t h
    · simp [h]
  hD0_zero t h := indicator_of_notMem (fun ht : t ∈ Icc 0 B.T => not_lt.mpr ht.1 h) _
  hD0_int := W.int.congr_fun (fun t ht => (indicator_of_mem ht W.D).symm) measurableSet_Icc
  hE_lip_D0 t ht x y := by rw [indicator_of_mem ht]; exact W.lip t ht x y
  hfield := by
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc ?_)) W.budget
    intro t ht
    simp [ht]
  Ψ := psi B W.ha.le
  hΨ_meas := psi_meas B W.ha.le
  hΨ0_joint_meas := joint B W.ha.le
  hΨ_self t z := by
    by_cases h : t ∈ Icc (-W.a) B.T
    · rw [psi_eq B W.ha.le h h]; exact (flow B W.ha.le h).initial h z
    · simp [psi,h]
  hΨ_zero _ ht := forward B W.ha.le ht
  hΨ_comp _ ht _ hu := restart B W.ha.le ht hu
  hΨ_cont_pos _ ht z := ((flow B W.ha.le ht).continuousOn z).fst.congr
    (fun _ hu => congrArg Prod.fst (psi_eq B W.ha.le ht hu z))
  hΨ_cont_vel _ ht z := ((flow B W.ha.le ht).continuousOn z).snd.congr
    (fun _ hu => congrArg Prod.snd (psi_eq B W.ha.le ht hu z))
  hΨ_ode_pos _ ht _ hu z := (ode B W.ha.le ht hu z).1
  hΨ_ode_vel _ ht _ hu z := (ode B W.ha.le ht hu z).2
  fExt := density B
  hfExt_meas t := by
    by_cases h : t < 0
    · exact (show density B t = (B.f 0 ∘ shear (-t)) by funext z; simp [density,h]) ▸
        ((B.hf_meas 0).comp (shear_cont (-t)).measurable)
    · rw [show density B t = B.f t by funext z; simp [density,h] ]; exact B.hf_meas t
  hfExt_nn t ht z := by
    unfold density
    split
    · exact B.hf_nonneg 0 ⟨le_rfl,B.hT.le⟩ _
    · rename_i h; exact B.hf_nonneg t ⟨le_of_not_gt h,ht.2⟩ _
  hfExt_bound t ht z := by
    unfold density
    split
    · exact B.hf_bound 0 ⟨le_rfl,B.hT.le⟩ _
    · rename_i h; exact B.hf_bound t ⟨le_of_not_gt h,ht.2⟩ _
  hfExt_support _ ht := density_support B W.ht ht
  hΨ_transport _ ht := transport B W.ha.le ht
end
end CoulombR3.Section2.Background
