import NewtonI.Anchor.Truth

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
  {B : NewtonBackground} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}
open Physical Physical.Trial
variable {A : Cover.Family} {P : Trial A} {i j k : Fin A.n} {e : Edge A.n}
def total : PhasePoint →L[ℝ] R3 :=
  ContinuousLinearMap.fst ℝ R3 R3 + ContinuousLinearMap.snd ℝ R3 R3

lemma total_norm (p : PhasePoint) : ‖total p‖ ≤ 2*‖p‖ := by
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_fst_le p) (norm_snd_le p))

lemma both (p : PhasePoint) : ‖p‖ ≤ ‖total p‖ + ‖p.1-p.2‖ := by
  change max ‖p.1‖ ‖p.2‖ ≤ ‖p.1+p.2‖ + ‖p.1-p.2‖
  have a := norm_add_le (p.1+p.2) (p.1-p.2)
  have b := norm_sub_le (p.1+p.2) (p.1-p.2)
  rw [show p.1+p.2+(p.1-p.2) = (2:ℝ) • p.1 by module,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at a
  rw [show p.1+p.2-(p.1-p.2) = (2:ℝ) • p.2 by module,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at b
  exact max_le (by linarith [norm_nonneg p.1]) (by linarith [norm_nonneg p.2])

lemma cancellation (B : NewtonBackground) (x : Pair) (t N : ℝ) :
    total (drift B N t x) = total (external B t (pos x)) := by
  rw [drift,map_add]
  change _ + (pairForce N (sep x) + -pairForce N (sep x)) = _
  rw [add_neg_cancel,add_zero]

lemma Approx.mass (h : Approx B N S 0 Z₁) (k : Approx B N S Y Z₂)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) :
    ‖total (delta Z₁ Z₂ t)-total (delta Z₁ Z₂ s)‖ ≤
    2*Y + ∫ u in Set.uIoc s t, 2*B.L0*‖gap Z₁ Z₂ u‖ := by
  let f := fun u => drift B N u (Z₁ u)
  let g := fun u => drift B N u (Z₂ u)
  have sub := uIcc_subset_Icc hs ht
  have cf : ContinuousOn f (uIcc s t) := (drift_cont h.c h.fit h.nz _).mono sub
  have cg : ContinuousOn g (uIcc s t) := (drift_cont k.c k.fit k.nz _).mono sub
  have a : ContinuousOn (fun u => total (f u-g u)) (uIcc s t) :=
    total.continuous.comp_continuousOn (cf.sub cg)
  have c : ContinuousOn (gap Z₁ Z₂) (uIcc s t) :=
    (((h.c.fst.fst.prodMk h.c.snd.fst).sub (k.c.fst.fst.prodMk k.c.snd.fst)).mono sub)
  have d : ‖∫ u in s..t, total (f u-g u)‖ ≤
      ∫ u in Set.uIoc s t, 2*B.L0*‖gap Z₁ Z₂ u‖ := by
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    apply setIntegral_mono_on (a.norm.integrableOn_Icc.mono_set uIoc_subset_uIcc)
      ((c.norm.integrableOn_Icc.mono_set uIoc_subset_uIcc).const_mul _) measurableSet_uIoc
    intro u _
    dsimp only [f,g]
    rw [map_sub,cancellation,cancellation,←map_sub,mul_assoc]
    exact (total_norm _).trans (mul_le_mul_of_nonneg_left (external_lip ..) (by norm_num))
  let z := speed (Z₂ t)-speed (Z₂ s)-∫ u in s..t,g u
  have b := (total_norm z).trans (mul_le_mul_of_nonneg_left (k.dv _ hs _ ht) (by norm_num))
  have f₀ := sub_eq_zero.mp (norm_le_zero_iff.mp (h.dv _ hs _ ht))
  have e : total (delta Z₁ Z₂ t)-total (delta Z₁ Z₂ s) =
      (∫ u in s..t, total (f u-g u)) - total z := by
    rw [total.intervalIntegral_comp_comm
      (show IntervalIntegrable (fun u => f u-g u) volume s t from (cf.sub cg).intervalIntegrable),
      intervalIntegral.integral_sub cf.intervalIntegrable cg.intervalIntegrable]
    unfold delta z f
    rw [← f₀]
    simp only [map_sub]
    abel
  rw [e,add_comm]
  exact (norm_sub_le ..).trans (add_le_add d b)

end
end NewtonI.Anchor

