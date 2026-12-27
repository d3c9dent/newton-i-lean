import NewtonI.Predict.Window
import NewtonI.Predict.Tail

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

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}
namespace Hard
variable (L : Hard P bg e t)
include L

lemma compare_total :
    (∫ r in P.P.J, ‖P.P.force e.l e.r r - guess P e t r‖) ≤ 4*width P.N := by
  let S := P.P.J ∩ {r | |r-max t 0| ≤ width P.N}
  let T := P.P.J \ S
  have ms : MeasurableSet S := measurableSet_Icc.inter
    (measurableSet_le (by fun_prop) measurable_const)
  have f := (P.P.cforce e.l e.r).integrableOn_Icc (μ:=volume)
  have g : Integrable (guess P e t) := (model P).force_int _
  have s : T ⊆ P.P.J := sdiff_subset
  have st : T ⊆ {r | width P.N ≤ |r-max t 0|} :=
    fun r h => (lt_of_not_ge (show ¬ |r-max t 0| ≤ width P.N from fun a => h.2 ⟨h.1,a⟩)).le
  have sr : T ⊆ P.P.J ∩ {r | width P.N / 2 ≤ |r-P.G.τ e|} := by
    intro r h
    refine ⟨h.1,?_⟩
    have hh : width P.N ≤ |r-max t 0| := st h
    have he := L.small_centre
    rw [abs_sub_comm] at he
    change width P.N/2 ≤ |r-P.G.τ e|
    linarith only [hh,he,abs_sub_le r (P.G.τ e) (max t 0)]
  have i : IntegrableOn (fun r => ‖P.P.force e.l e.r r-guess P e t r‖) P.P.J :=
    (f.sub g.integrableOn).norm
  have q : (∫ r in T, ‖P.P.force e.l e.r r‖) ≤ width P.N :=
    (setIntegral_mono_set (f.mono_set inter_subset_left).norm
      (Eventually.of_forall (fun _ => norm_nonneg _)) sr.eventuallySubset).trans
        L.tail_true
  have p : (∫ r in T, ‖guess P e t r‖) ≤ width P.N :=
    (setIntegral_mono_set g.norm.integrableOn (Eventually.of_forall (fun _ => norm_nonneg _))
      st.eventuallySubset).trans L.tail_guess
  have v : (∫ r in T, ‖P.P.force e.l e.r r-guess P e t r‖) ≤ width P.N + width P.N := by
    have af := (f.mono_set s).norm
    have ag : IntegrableOn (fun r => ‖guess P e t r‖) T := g.norm.integrableOn
    refine (integral_mono (i.mono_set s) (af.add ag)
      (fun _ => norm_sub_le ..)).trans ?_
    simp only [Pi.add_apply, integral_add af ag]
    exact add_le_add q p
  unfold T at v
  rw [setIntegral_sdiff ms i inter_subset_left] at v
  unfold S at v
  linarith only [v,L.window]

lemma hardimp :
    (∫ r in P.P.J, ‖P.P.force e.l e.r r - guess P e t r‖) ≤ P.N^(-(1:ℝ)/8) := by
  have b : (4:ℝ) ≤ slack bg A^1 := by rw [pow_one];linarith only [L.big]
  exact L.compare_total.trans ((mul_le_mul_of_nonneg_right b L.toBudget.width_pos.le).trans
    (L.toBudget.absorb (by decide) (by norm_num)))

end Hard

end
end NewtonI.Predict



