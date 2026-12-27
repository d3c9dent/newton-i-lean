import NewtonI.Anchor.Motion
import CoulombR3.Section3.MomentBase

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

def pos (x : Pair) : PhasePoint := (x.1.1,x.2.1)
def speed (x : Pair) : PhasePoint := (x.1.2,x.2.2)
def external (B : NewtonBackground) (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (B.E t z.1,B.E t z.2)
def drift (B : NewtonBackground) (N t : ℝ) (x : Pair) : PhasePoint :=
  external B t (pos x) + (pairForce N (sep x), -pairForce N (sep x))
def slide (z : R3) (x : Pair) : Pair := ((x.1.1+z,x.1.2),(x.2.1+z,x.2.2))
def strength (B : NewtonBackground) (N : ℝ) (x : Pair) := B.L0 + 36*(N*‖sep x‖^3)⁻¹

lemma translate (x : Pair) (z : R3) : sep (slide z x) = sep x := by simp [sep,slide]
lemma pos_dist (x y : Pair) : ‖pos x - pos y‖ ≤ ‖x-y‖ :=
  max_le ((norm_fst_le ((x-y).1)).trans (norm_fst_le (x-y))) ((norm_fst_le ((x-y).2)).trans (norm_snd_le (x-y)))
lemma speed_dist (x y : Pair) : ‖speed x - speed y‖ ≤ ‖x-y‖ :=
  max_le ((norm_snd_le ((x-y).1)).trans (norm_fst_le (x-y))) ((norm_snd_le ((x-y).2)).trans (norm_snd_le (x-y)))
lemma dist_bound (h : ‖pos x-pos y‖ ≤ M) (g : ‖speed x-speed y‖ ≤ M) : ‖x-y‖ ≤ M :=
  max_le (max_le ((norm_fst_le (pos x - pos y)).trans h) ((norm_fst_le (speed x - speed y)).trans g))
    (max_le ((norm_snd_le (pos x - pos y)).trans h) ((norm_snd_le (speed x - speed y)).trans g))
lemma slide_dist (x : Pair) (z : R3) : ‖slide z x - x‖ ≤ ‖z‖ := by
  apply dist_bound <;> simp [pos,slide,speed,Prod.norm_def]
lemma sep_dist (x y : Pair) : ‖sep x-sep y‖ ≤ 2*‖pos x-pos y‖ := by
  rw [sep,sep,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (norm_fst_le (pos x-pos y)) (norm_snd_le (pos x-pos y)))

lemma external_lip (B : NewtonBackground) (t : ℝ) (x y : PhasePoint) :
    ‖external B t x - external B t y‖ ≤ B.L0*‖x-y‖ :=
  max_le ((B.hE_lip_global ..).trans (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) B.hL0))
    ((B.hE_lip_global ..).trans (mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) B.hL0))

lemma drift_lip (p : 0 < N) (nz : 0 < ‖sep y‖)
    (l : ‖sep x-sep y‖ ≤ ‖sep y‖/2) (B : NewtonBackground) (t : ℝ) :
    ‖drift B N t x - drift B N t y‖ ≤ strength B N y * ‖pos x-pos y‖ := by
  have b : ‖sep y‖/2 ≤ ‖sep x‖ := by
    rw [norm_sub_rev] at l
    linarith [norm_le_norm_sub_add (sep y) (sep x)]
  have a : 0 < ‖sep x‖ := (by positivity : 0 < ‖sep y‖/2).trans_le b
  have q : (N*‖sep x‖^3)⁻¹ ≤ 8*(N*‖sep y‖^3)⁻¹ := by
    refine (inv_anti₀ (by positivity : 0 < N*(‖sep y‖/2)^3) (by gcongr)).trans_eq ?_
    field_simp; norm_num
  have m : secantKernel 2 N ‖sep x‖ ‖sep y‖ ≤ 18*(N*‖sep y‖^3)⁻¹ :=
    (amgm p a nz).trans (by linarith only [q])
  rw [drift,drift,add_sub_add_comm,strength,add_mul]
  refine (norm_add_le ..).trans (add_le_add (external_lip ..) ?_)
  simp only [Prod.mk_sub_mk,neg_sub_neg,Prod.norm_def,norm_sub_rev (pairForce N (sep y)),max_self]
  rw [pairForce,pairForce,← smul_sub, gravity,gravity,neg_sub_neg,← neg_sub,smul_neg,norm_neg]
  refine (norm_coulombK_sub_le p (norm_pos_iff.mp a) (norm_pos_iff.mp nz)).trans ?_
  exact (mul_le_mul m (sep_dist x y) (norm_nonneg _) (by positivity)).trans_eq (by rw [Prod.norm_def];ring)

structure Approx (B : NewtonBackground) (N T Y : ℝ) (Z : ℝ → Pair) : Prop where
  c : ContinuousOn Z (Icc 0 T)
  fit : T ≤ B.T
  nz : ∀ u ∈ Icc 0 T, 0 < ‖sep (Z u)‖
  dx : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, pos (Z v)-pos (Z u) = ∫ w in u..v, speed (Z w)
  dv : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
    ‖speed (Z v)-speed (Z u) - ∫ w in u..v, drift B N w (Z w)‖ ≤ Y

end
end NewtonI.Anchor
