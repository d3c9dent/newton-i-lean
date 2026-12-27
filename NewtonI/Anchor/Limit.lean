import NewtonI.Anchor.Bound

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
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}

structure Encounter (B : NewtonBackground) (N ρ D E : ℝ) (U : Arc) (Z : ℝ → Pair) : Prop where
  pn : 0 < N
  pr : 0 < ρ
  pe : 0 ≤ E
  safe : 2*ρ ≤ U.p
  high : 144 ≤ D
  theta : U.θ ≤ D
  mass : U.m = N⁻¹
  rad : ∀ u ∈ U.J₀, U.r u = ‖sep (Z u)‖
  true : Approx B N U.s E Z

lemma Encounter.shift (h : Encounter B N ρ D E U Z₀) (z : R3) :
    Encounter B N ρ D (E+B.L0*‖z‖) U (fun t => slide z (Z₀ t)) where
  pn := h.pn
  pr := h.pr
  pe := add_nonneg h.pe (mul_nonneg B.hL0 (norm_nonneg _))
  safe := h.safe
  high := h.high
  theta := h.theta
  mass := h.mass
  rad u m := by rw [translate,h.rad u m]
  true := h.true.translated z

lemma Encounter.limit (h : Encounter B N ρ D E U Z₀)
    (a : s ∈ U.J₀) (start : 4*‖pos x - pos (Z₀ s)‖ < U.r s)
    (step : ∀ t ∈ U.J₀, Held B N E s t (run B N ρ s x) Z₀ →
      4 * ‖gap (run B N ρ s x) Z₀ t‖ < U.r t ∧ ‖run B N ρ s x t-Z₀ t‖ ≤ Y) :
    ∀ t ∈ U.J₀, ‖run B N ρ s x t-Z₀ t‖ ≤ Y ∧ ρ ≤ ‖sep (run B N ρ s x t)‖ := by
  let V := run B N ρ s x
  let g := fun t => ‖sep (V t)-sep (Z₀ t)‖ - ‖sep (Z₀ t)‖/2
  have f := h.true.fit
  have c := run_c h.pn h.pr f s x
  have l : ContinuousOn g U.J₀ :=
    ((c.fst.fst.sub c.snd.fst).sub
      (h.true.c.fst.fst.sub h.true.c.snd.fst)).norm.sub
        ((h.true.c.fst.fst.sub h.true.c.snd.fst).norm.div_const _)
  have k (t) (b : t ∈ U.J₀) (v : ∀ u ∈ uIcc s t, g u ≤ 0) :
      g t < 0 ∧ ‖V t-Z₀ t‖ ≤ Y ∧ ρ ≤ ‖sep (V t)‖ := by
    have j := holding h.pn h.pr h.true a b
      (fun u m => (h.safe.trans (U.minimal u m)).trans_eq (h.rad u m))
      (fun u m => sub_nonpos.mp (v _ m))
    obtain ⟨w,e⟩ := step t b j
    rw [h.rad _ b] at w
    change 4 * ‖pos (V t) - pos (Z₀ t)‖ < _ at w
    have small : ‖sep (V t) - sep (Z₀ t)‖ < ‖sep (Z₀ t)‖/2 :=
      (sep_dist ..).trans_lt (by linarith only [w])
    refine ⟨sub_neg.mpr small,e,?_⟩
    rw [norm_sub_rev] at small
    have r : 2*ρ ≤ U.r t := h.safe.trans (U.minimal _ b)
    rw [h.rad _ b] at r
    linarith only [norm_le_norm_sub_add (sep (Z₀ t)) (sep (V t)),small,r]
  have i : g s < 0 := by
    unfold g V
    rw [begin_at (Icc_subset_Icc_right f a)]
    rw [h.rad _ a] at start
    exact sub_neg.mpr ((sep_dist ..).trans_lt (by linarith only [start]))
  have b := bootstrap a l i fun t m r => (k t m r).1
  exact fun t m => (k t m fun u j => (b _ (uIcc_subset_Icc a m j)).le).2

lemma same_slide (h : sep x = sep y) :
    pos x = pos (slide (x.1.1-y.1.1) y) := by
  apply Prod.ext
  · simp [pos,slide]
  change x.2.1 = y.2.1+(x.1.1-y.1.1)
  have g : x.1.1-y.1.1 = x.2.1-y.2.1 := by
    rw [←sub_eq_zero,sub_sub_sub_comm]
    exact sub_eq_zero.mpr h
  rw [g,add_sub_cancel]

end
end NewtonI.Anchor

