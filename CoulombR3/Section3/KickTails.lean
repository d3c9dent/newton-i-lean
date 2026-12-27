import CoulombR3.Section3.KickForce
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


def far (a T h : ℝ) (p : RoughPin) := {r ∈ Icc (-a) T | h ≤ |r-p.1|}
def mass (N a T : ℝ) (p : RoughPin) :=
  ∫ r in Icc (-a) T, ‖force N T p r‖
def tail (N a T h : ℝ) (p : RoughPin) :=
  ∫ r in far a T h p, ‖force N T p r‖

lemma Launch.slice (l : Launch N T p K)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (h : s ≤ t) :
    (∫ r in Ioc s t, ‖force N T p r‖) = ∫ r in s..t, (N*‖K.z r‖^2)⁻¹ := by
  rw [intervalIntegral.integral_of_le h]
  exact setIntegral_congr_fun measurableSet_Ioc
    (fun _ hr => l.fnorm (Ioc_subset_Ioc hs.1 ht.2 hr))

lemma squash (N T : ℝ) (p : RoughPin) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ r in s, ‖force N T p r‖) = ∫ r in s ∩ Ioc 0 T, ‖force N T p r‖ := by
  rw [←integral_indicator hs,←integral_indicator (hs.inter measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards with r
  by_cases h : r ∈ Ioc (0:ℝ) T
  · by_cases v : r ∈ s <;> simp [v,h]
  simp [force,h]

theorem Launch.total (l : Launch N T p K) (a : ℝ) :
    mass N a T p ≤ ∫ r in (0:ℝ)..T, (N*‖K.z r‖^2)⁻¹ := by
  have y : 0 ≤ T := l.time ▸ K.hT
  rw [mass,squash _ _ _ _ measurableSet_Icc,←l.slice ⟨le_rfl,y⟩ ⟨y,le_rfl⟩ y]
  exact setIntegral_mono_set (force_int N T p).norm.integrableOn
    (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall (fun _ h => h.2))

theorem Launch.tails (l : Launch N T p K) (a : ℝ) {h : ℝ}
    (b : 0 < h) (w : h ≤ p.1) (y : p.1+h ≤ T) :
    tail N a T h p ≤ (∫ r in (0:ℝ)..(p.1-h), (N*‖K.z r‖^2)⁻¹) +
      (∫ r in (p.1+h)..T, (N*‖K.z r‖^2)⁻¹) := by
  have lo := sub_nonneg.mpr w
  have hi : 0 ≤ p.1+h := by linarith
  have z : 0 ≤ T := hi.trans y
  have ms : MeasurableSet (far a T h p) :=
    measurableSet_Icc.inter (measurableSet_le (measurable_const (a:=h))
      (show Measurable (fun r : ℝ => |r-p.1|) by fun_prop))
  have f := (force_int N T p).norm
  rw [tail,squash _ _ _ _ ms,←l.slice ⟨le_rfl,z⟩ ⟨lo,by linarith⟩ lo,
    ←l.slice ⟨hi,y⟩ ⟨z,le_rfl⟩ y,←integral_Icc_eq_integral_Ioc (x:=p.1+h),
    ←setIntegral_union (show Disjoint (Ioc 0 (p.1-h)) (Icc (p.1+h) T) from
      disjoint_left.mpr fun _ u v => by linarith [u.2,v.1]) measurableSet_Icc f.integrableOn f.integrableOn]
  apply setIntegral_mono_set f.integrableOn (Eventually.of_forall (fun _ => norm_nonneg _))
  refine Eventually.of_forall fun r hr => ?_
  rcases le_abs.mp hr.1.2 with u|u
  · exact .inr ⟨by linarith,hr.2.2⟩
  exact .inl ⟨hr.2.1,by linarith⟩

end Kick

end
end CoulombR3.Section3.TreeVolume
