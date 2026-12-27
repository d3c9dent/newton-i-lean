import CoulombR3.Section3.KickRotation
import CoulombR3.Section3.KickContinuous
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


namespace Kick
open Rotation
variable {N T ρ s t a : ℝ} {K J : KeplerSolution} {p z : RoughPin}


def force (N T : ℝ) (p : RoughPin) : ℝ → R3 :=
  (Ioc 0 T).indicator (fun t => if p ∈ domain N T then
    N⁻¹ • coulombK (state N T (p,t)) else 0)

lemma force_m (N T : ℝ) : Measurable (uncurry (force N T)) := by
  let S := domain N T ×ˢ Ioc 0 T
  have c : ContinuousOn (state N T) S :=
    (state_c N T).mono (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have h := c.measurable_piecewise (g:=fun _ => (0:R3)) continuousOn_const
    ((md N T).prod measurableSet_Ioc)
  have e : uncurry (force N T) = fun x =>
      N⁻¹ • coulombK (S.piecewise (state N T) (fun _ => 0) x) := by
    funext ⟨p,t⟩
    by_cases ht : t ∈ Ioc (0:ℝ) T <;> by_cases hp : p ∈ domain N T <;>
      simp [uncurry,force,ht,hp,S,piecewise,coulombK]
  rw [e]
  exact (measurable_const (a:=N⁻¹)).smul (measurable_coulombK.comp h)

lemma Launch.force_eq (l : Launch N T p K) :
    force N T p = (Ioc 0 T).indicator (fun t => N⁻¹ • coulombK (K.z t)) := by
  apply indicator_congr
  intro r h
  simp only [l.fit,ite_true,l.eval (Ioc_subset_Icc_self h)]

lemma force_int (N T : ℝ) (p : RoughPin) :
    Integrable (force N T p) := by
  by_cases h : p ∈ domain N T
  · obtain ⟨K,l⟩ := exists_launch h
    rw [l.force_eq,integrable_indicator_iff measurableSet_Ioc]
    have c : ContinuousOn (fun t => N⁻¹ • coulombK (K.z t)) (Icc 0 T) :=
      l.time ▸ ContinuousOn.smul (M:=ℝ) continuousOn_const K.coulombK_z_cont
    exact (c.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp [force,h]

theorem equiv (g : SO) (N T : ℝ) (p : RoughPin) (t : ℝ) :
    force N T (Rotation.act (g,p)) t = matrix g (force N T p t) := by
  by_cases h : p ∈ domain N T
  · obtain ⟨K,l⟩ := exists_launch h
    rw [(l.rot g).force_eq,l.force_eq]
    by_cases ht : t ∈ Ioc (0:ℝ) T
    · simp only [indicator_of_mem ht,turn,rotateK,map_smul]
    simp [ht]
  simp [force,rotateDomain,h]

lemma Launch.fnorm (l : Launch N T p K) (ht : t ∈ Ioc 0 T) :
    ‖force N T p t‖ = (N * ‖K.z t‖ ^ 2)⁻¹ := by
  rw [l.force_eq,indicator_of_mem ht,norm_smul,norm_coulombK,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr l.fit.1),mul_inv]

lemma Launch.side (l : Launch N T p K) (h : 0 ≤ p.1) {d : ℝ}
    (ht : p.1+d ∈ Icc 0 T) : roughKick (force N T) d p = K.v (p.1+d) := by
  have m : anchor p = p.1 := max_eq_left h
  have ha := at_pin l.fit
  rw [m] at ha
  have a := K.hv_int _ (l.time.symm ▸ ha) _ (l.time.symm ▸ ht)
  have b : (2:ℝ) • (∫ t in p.1..p.1+d, force N T p t) =
      ∫ t in p.1..p.1+d, (2/K.N) • coulombK (K.z t) := by
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with r hr
    have h₁ : r ∈ Ioc 0 T := ⟨lt_of_le_of_lt (le_min h ht.1) hr.1,
      hr.2.trans (max_le ha.2 ht.2)⟩
    simp only [l.force_eq,indicator_of_mem h₁,smul_smul,l.size,div_eq_mul_inv]
  rw [roughKick,b,←a,←l.vel,m,add_sub_cancel]

end Kick

end
end CoulombR3.Section3.TreeVolume
