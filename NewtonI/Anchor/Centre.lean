import NewtonI.Anchor.Balance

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
def magnitude (Z₁ Z₂ : ℝ → Pair) (u : ℝ) := ‖gap Z₁ Z₂ u‖ + ‖delta Z₁ Z₂ u‖
def velocity (z : Pair) := z.1.2-z.2.2

lemma Approx.centre (h : Approx B N S 0 Z₁) (k : Approx B N S Y Z₂)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (start : ‖Z₁ s-Z₂ s‖ ≤ E)
    (y : 0 ≤ Y) (m : 0 ≤ M)
    (rel : ∀ u ∈ Icc 0 S, ‖velocity (Z₁ u) - velocity (Z₂ u)‖ ≤ M) :
    ‖Z₁ t-Z₂ t‖ ≤ (3*E+2*Y+M)*Real.exp (1+2*B.L0) := by
  have a := (norm_nonneg _).trans start
  have l := B.hL0
  have p : ContinuousOn (gap Z₁ Z₂) (Icc 0 S) :=
    (h.c.fst.fst.prodMk h.c.snd.fst).sub (k.c.fst.fst.prodMk k.c.snd.fst)
  have v : ContinuousOn (delta Z₁ Z₂) (Icc 0 S) := (speed_cont h.c).sub (speed_cont k.c)
  have c : ContinuousOn (magnitude Z₁ Z₂) (Icc 0 S) := p.norm.add v.norm
  have i : 0 ≤ 3*E+2*Y+M := by positivity
  have j : 0 ≤ 1+2*B.L0 := by positivity
  refine (dist_bound (show ‖gap Z₁ Z₂ t‖ ≤ magnitude Z₁ Z₂ t from
    le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))).trans
    ((rough_gronwall_unordered hs j i c ?_ t ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right j
        (duration (Icc_subset_Icc_right h.fit hs) (Icc_subset_Icc_right h.fit ht)))) i))
  intro u hu
  have sub := uIcc_subset_Icc hs hu
  have q := (uIoc_subset_uIcc (a:=s) (b:=u)).trans sub
  have f : ‖gap Z₁ Z₂ u-gap Z₁ Z₂ s‖ ≤ ∫ r in Set.uIoc s u, ‖delta Z₁ Z₂ r‖ := by
    unfold gap delta
    rw [sub_sub_sub_comm,h.dx _ hs _ hu,k.dx _ hs _ hu,
      ←intervalIntegral.integral_sub (((speed_cont h.c).mono sub).intervalIntegrable)
        (((speed_cont k.c).mono sub).intervalIntegrable)]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have b := h.mass k hs hu
  have d : ‖delta Z₁ Z₂ u‖ ≤ ‖total (delta Z₁ Z₂ u)‖ + M := by
    refine (both _).trans (add_le_add le_rfl ?_)
    change ‖(Z₁ u).1.2-(Z₂ u).1.2-((Z₁ u).2.2-(Z₂ u).2.2)‖ ≤ M
    rw [sub_sub_sub_comm]
    exact rel _ hu
  have r : (∫ r in Set.uIoc s u, ‖delta Z₁ Z₂ r‖) +
      (∫ r in Set.uIoc s u, 2*B.L0*‖gap Z₁ Z₂ r‖) ≤
      ∫ r in Set.uIoc s u, (1+2*B.L0)*magnitude Z₁ Z₂ r := by
    have m₁ := (v.norm.integrableOn_Icc (μ:=volume)).mono_set q
    have m₂ := ((p.norm.integrableOn_Icc (μ:=volume)).mono_set q).const_mul (2*B.L0)
    rw [←integral_add m₁ m₂]
    apply setIntegral_mono_on (m₁.add m₂)
      (((c.integrableOn_Icc (μ:=volume)).mono_set q).const_mul _) measurableSet_uIoc
    intro w _
    change ‖delta Z₁ Z₂ w‖ + 2*B.L0*‖gap Z₁ Z₂ w‖ ≤ (1+2*B.L0)*(‖gap Z₁ Z₂ w‖+‖delta Z₁ Z₂ w‖)
    linarith only [norm_nonneg (gap Z₁ Z₂ w),mul_nonneg l (norm_nonneg (delta Z₁ Z₂ w))]
  have s₁ : ‖gap Z₁ Z₂ s‖ ≤ E := (pos_dist ..).trans start
  have s₂ := (total_norm (delta Z₁ Z₂ s)).trans (mul_le_mul_of_nonneg_left
    (show ‖delta Z₁ Z₂ s‖ ≤ E from (speed_dist ..).trans start) (by norm_num))
  change ‖gap Z₁ Z₂ u‖ + ‖delta Z₁ Z₂ u‖ ≤ _
  linarith only [f,b,d,r,s₁,s₂,norm_le_norm_sub_add (gap Z₁ Z₂ u) (gap Z₁ Z₂ s),
    norm_le_norm_sub_add (total (delta Z₁ Z₂ u)) (total (delta Z₁ Z₂ s))]

end
end NewtonI.Anchor
