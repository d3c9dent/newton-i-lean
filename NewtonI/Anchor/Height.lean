import NewtonI.Anchor.Energy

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

def height (N ρ : ℝ) (x : Pair) := Real.sqrt (1 + hamiltonian N ρ x)
lemma hpos (p : 0 < N) (r : 0 < ρ) (x : Pair) : 0 < 1 + hamiltonian N ρ x := by
  unfold hamiltonian; positivity [sub_nonneg.mpr (bound_soft r (sep x))]
lemma hsq (p : 0 < N) (r : 0 < ρ) (x : Pair) : height N ρ x ^2 = 1+hamiltonian N ρ x :=
  Real.sq_sqrt (hpos p r x).le
lemma speeds (p : 0 < N) (r : 0 < ρ) (x : Pair) :
    ‖x.1.2‖ ≤ 2*height N ρ x ∧ ‖x.2.2‖ ≤ 2*height N ρ x := by
  have h := hsq p r x
  unfold hamiltonian at h
  have q : 0 ≤ N⁻¹ * (2/ρ - potential ρ (sep x)) := mul_nonneg (by positivity) (sub_nonneg.mpr (bound_soft r _))
  have u : 0 ≤ height N ρ x := Real.sqrt_nonneg _
  constructor
  · nlinarith [sq_nonneg (2 * height N ρ x + ‖x.1.2‖),sq_nonneg ‖x.2.2‖,norm_nonneg x.1.2]
  · nlinarith [sq_nonneg (2 * height N ρ x + ‖x.2.2‖),sq_nonneg ‖x.1.2‖,norm_nonneg x.2.2]

lemma slope (p : 0 < N) (r : 0 < ρ) (B : NewtonBackground) (t : ℝ) (x : Pair) :
    ‖work B t x / (2 * height N ρ x)‖ ≤ 2*B.Emax := by
  have u : 0 < height N ρ x := Real.sqrt_pos.mpr (hpos p r x)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2 * height N ρ x)]
  apply (div_le_iff₀ (by positivity)).mpr
  obtain ⟨m,l⟩ := speeds p r x
  apply (abs_add_le ..).trans
  have w (z : PhasePoint) (h : ‖z.2‖ ≤ 2 * height N ρ x) :
      |inner ℝ z.2 (B.E t z.1)| ≤ 2 * height N ρ x * B.Emax :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul h (B.hE_bound_global ..)
      (norm_nonneg _) (by positivity))
  linarith only [w x.1 m,w x.2 l]

lemma height_change (p : 0 < N) (r : 0 < ρ) (d : ∀ u ∈ uIcc s t, Differential B (fun z => N⁻¹ • core ρ z) X u) :
    ‖height N ρ (X t) - height N ρ (X s)‖ ≤ 2*B.Emax * |t-s| :=
  (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => height N ρ (X u)) (f':=fun u => work B u (X u) / (2*height N ρ (X u)))
    (fun u h => (((energy_deriv r (d u h)).const_add 1).sqrt
      (hpos p r (X u)).ne').hasDerivWithinAt)
    (fun u _ => slope p r _ u _) left_mem_uIcc right_mem_uIcc

def run (B : NewtonBackground) (N R s : ℝ) (x : Pair) : ℝ → Pair :=
  if p : 0 < N ∧ 0 < R then (truncate p.1 p.2).solve B s x else fun _ => x

lemma run_cont (B : NewtonBackground) (N R : ℝ) :
    Continuous (fun p : (ℝ × Pair) × ℝ => run B N R p.1.1 p.1.2 (clock B p.2)) := by
  by_cases h : 0 < N ∧ 0 < R
  · simp only [run,dite_eq_left h]
    exact Cut.joint _ _
  simp only [run,dite_eq_right h]
  exact continuous_fst.snd

lemma begin_at (h : s ∈ Icc 0 B.T) (N R : ℝ) (x : Pair) : run B N R s x s = x := by
  unfold run
  split
  next p =>
    have e := (truncate p.1 p.2).initial B s x
    rwa [clock_eq h] at e
  rfl

lemma duration (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) : |t-s| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ht.1,hs.2,B.hT_le_one],by linarith [ht.2,hs.1,B.hT_le_one]⟩

lemma run_deriv (p : 0 < N) (r : 0 < ρ) (s : ℝ) (x : Pair) (h : t ∈ Icc 0 B.T) :
    Differential B (fun z => N⁻¹ • core ρ z) (run B N ρ s x) t := by
  rw [run,dif_pos (And.intro p r)]
  exact exact_at (F:=truncate p r) s x h

lemma exact_run (p : 0 < N) (r : 0 < ρ) (h : t ∈ Icc 0 B.T)
    (e : ρ ≤ ‖sep (run B N ρ s x t)‖) :
    Differential B (pairForce N) (run B N ρ s x) t := by
  have d := run_deriv p r s x h
  refine ⟨d.x₁,d.x₂,?_,?_⟩
  · rw [pairForce,← Predict.exterior e]
    exact d.v₁
  rw [pairForce,← Predict.exterior e]
  exact d.v₂

end
end NewtonI.Anchor
