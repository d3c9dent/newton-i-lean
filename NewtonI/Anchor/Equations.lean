import NewtonI.Anchor.Approx

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {f : R3 → R3} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}

lemma drift_cont (h : ContinuousOn Z₁ (Icc 0 S)) (fit : S ≤ B.T)
    (nz : ∀ u ∈ Icc 0 S, 0 < ‖sep (Z₁ u)‖) (N : ℝ) :
    ContinuousOn (fun t => drift B N t (Z₁ t)) (Icc 0 S) := by
  have k := h.fst.fst.sub h.snd.fst
  have f : ContinuousOn (fun t => pairForce N (sep (Z₁ t))) (Icc 0 S) :=
    (((k.norm.pow 3).inv₀ (fun t m => (pow_pos (nz _ m) 3).ne')).smul k).neg.const_smul N⁻¹
  have e {z : ℝ → R3} (c : ContinuousOn z (Icc 0 S)) :
      ContinuousOn (fun t => B.E t (z t)) (Icc 0 S) :=
    B.hE_cont.comp (continuousOn_id.prodMk c) (fun t m => ⟨⟨m.1,m.2.trans fit⟩,trivial⟩)
  exact ((e h.fst.fst).prodMk (e h.snd.fst)).add (f.prodMk f.neg)

lemma speed_cont (h : ContinuousOn Z₁ (Icc 0 S)) :
    ContinuousOn (fun t => speed (Z₁ t)) (Icc 0 S) := h.fst.snd.prodMk h.snd.snd

namespace Approx
variable (h₁ : Approx B N S Y₀ Z₁)
include h₁
lemma translated (l : R3) : Approx B N S (Y₀+B.L0*‖l‖) (fun t => slide l (Z₁ t)) := by
  have c : ContinuousOn (fun t => slide l (Z₁ t)) (Icc 0 S) :=
    ((h₁.c.fst.fst.add continuousOn_const).prodMk h₁.c.fst.snd).prodMk
      ((h₁.c.snd.fst.add continuousOn_const).prodMk h₁.c.snd.snd)
  have nz : ∀ t ∈ Icc 0 S, 0 < ‖sep (slide l (Z₁ t))‖ := by simp only [translate]; exact h₁.nz
  refine ⟨c,h₁.fit,nz,?_,?_⟩
  · intro u hu v hv
    simp only [slide,pos,speed,Prod.mk_sub_mk,add_sub_add_right_eq_sub]
    exact h₁.dx u hu v hv
  intro u hu v hv
  have sub := uIcc_subset_Icc hu hv
  have a := ((drift_cont c h₁.fit nz N).mono sub).intervalIntegrable (μ:=volume)
  have b := ((drift_cont h₁.c h₁.fit h₁.nz N).mono sub).intervalIntegrable (μ:=volume)
  have h : ‖∫ w in u..v, (drift B N w (Z₁ w)-drift B N w (slide l (Z₁ w)))‖ ≤ B.L0*‖l‖ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B.L0*‖l‖) ?_).trans
      (mul_le_of_le_one_right (mul_nonneg B.hL0 (norm_nonneg _))
        (duration (Icc_subset_Icc_right h₁.fit hu) (Icc_subset_Icc_right h₁.fit hv)))
    intro t _
    rw [drift,drift,translate,add_sub_add_right_eq_sub,norm_sub_rev]
    exact (external_lip ..).trans (mul_le_mul_of_nonneg_left
      ((pos_dist ..).trans (slide_dist _ _)) B.hL0)
  rw [intervalIntegral.integral_sub b a] at h
  have g := (norm_add_le ..).trans (add_le_add (h₁.dv u hu v hv) h)
  rw [sub_add_sub_cancel] at g
  exact g
end Approx

end
end NewtonI.Anchor
