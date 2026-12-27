import NewtonI.Predict.Side

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

namespace Flight
variable (L : Flight m R T)

lemma kick_le (t : ℝ) (h : d ≤ max R ‖L.x t‖) (hd : 0 < d) : ‖L.kick t‖ ≤ m/d^2 := by
  have a := hd.trans_le h
  have b := le_max_right R ‖L.x t‖
  have n := L.mass
  rw [kick,core,norm_smul,norm_neg,norm_smul,Real.norm_of_nonneg n.le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (max R ‖L.x t‖ ^ 3)⁻¹)]
  apply le_trans _ (div_le_div_of_nonneg_left n.le (by positivity) (pow_le_pow_left₀ hd.le h 2))
  field_simp
  exact b

lemma kick_fall (hq : 0 < q) (ht : q*|t-u| ≤ ‖L.x t‖) (hd : 0 < |t-u|) :
    ‖L.kick t‖ ≤ m/q^2 * (|t-u|^2)⁻¹ := by
  refine (L.kick_le t (ht.trans (le_max_right _ _)) (mul_pos hq hd)).trans_eq ?_
  rw [mul_pow,div_mul_eq_div_div,div_eq_mul_inv (m/q^2)]

theorem total (ha : a ∈ Icc 0 T) (hq : 0 < q) (e : q^2 ≤ L.E a) :
    (∫ t in Icc (0:ℝ) T, ‖L.kick t‖) ≤ 4*m/(R*q) := by
  obtain ⟨u,hu,g⟩ := L.escape ha e
  let P : Pivot := ⟨T,u,hu⟩
  have p := L.mass
  have r := L.radius
  have z := P.entire (f:=fun t => ‖L.kick t‖) L.ck.norm
    (div_pos r hq) (by positivity : 0 ≤ m/R^2) (by positivity : 0 ≤ m/q^2)
    (fun t _ => L.kick_le t (le_max_left _ _) r)
    (fun t ht => L.kick_fall hq (g t ht))
  exact z.trans_eq (by field_simp;ring)

def outer (T a d : ℝ) := Icc 0 T ∩ {t | d ≤ |t-a|}

theorem tails (ha : a ∈ Icc 0 T) (hq : 0 < q) (e : q^2 ≤ L.E a)
    (hd : 0 < d) (near : ‖L.x a‖ ≤ q*(d/2)) :
    (∫ t in outer T a d, ‖L.kick t‖) ≤ 4*m/(q^2*d) := by
  obtain ⟨u,hu,g⟩ := L.escape ha e
  let P : Pivot := ⟨T,u,hu⟩
  have p := L.mass
  have z := P.far (f:=fun t => ‖L.kick t‖) L.ck.norm
    (half_pos hd) (by positivity : 0 ≤ m/q^2)
    (fun t ht => L.kick_fall hq (g t ht))
  have step := (mul_le_mul_iff_right₀ hq).mp ((g a ha).trans near)
  have sub : outer T a d ⊆ P.tail (d/2) := by
    intro t ht
    refine ⟨ht.1,show d/2 ≤ |t-u| from ?_⟩
    linarith only [step,(show d ≤ |t-a| from ht.2),abs_sub_le t u a,abs_sub_comm a u]
  apply le_trans _ (z.trans_eq (by field_simp;ring : 2*(m/q^2/(d/2)) = 4*m/(q^2*d)))
  exact setIntegral_mono_set (L.ck.norm.integrableOn_Icc.mono_set inter_subset_left)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) sub.eventuallySubset

end Flight

end
end NewtonI.Predict
