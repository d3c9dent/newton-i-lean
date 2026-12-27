import CoulombR3.Section3.SpeedAdvance
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

variable {D₁ : ℝ} (Y₀ Y₁ : RoughLeg (Kick.span B) L.value 0)
lemma along (a : Kick.Field B L)
    (hs : s ∈ span B) (d : ‖(path Y₁ s-path Y₀ s) - segment P j₀ i₀ s‖ ≤ D₁) :
    Kick.delta P j₀ Y₁ (pin s) ≤ Kick.delta P i₀ Y₀ (pin s) + 4*D₁ := by
  have h : -1 ≤ s := (neg_le_neg (B.hTbar_le.trans B.hT_le_one)).trans hs.1
  rw [free_leg Y₀ a hs,free_leg Y₁ a hs,←cast_sub,Restoration.segment] at d
  have e := (shear_gap s _ _ h).trans (mul_le_mul_of_nonneg_left d (by norm_num))
  rw [Prod.norm_def] at e
  let t := pin s
  have x : ‖(P.x j₀ t - Y₁.x t) - (P.x i₀ t - Y₀.x t)‖ ≤ 2*D₁ := by
    rw [show (P.x j₀ t-Y₁.x t)-(P.x i₀ t-Y₀.x t) =
      (P.x j₀ t-P.x i₀ t)-(Y₁.x t-Y₀.x t) by abel,norm_sub_rev]
    exact (max_le_iff.mp e).1
  have y : ‖(P.v j₀ t - Y₁.v t) - (P.v i₀ t - Y₀.v t)‖ ≤ 2*D₁ := by
    rw [show (P.v j₀ t-Y₁.v t)-(P.v i₀ t-Y₀.v t) =
      (P.v j₀ t-P.v i₀ t)-(Y₁.v t-Y₀.v t) by abel,norm_sub_rev]
    exact (max_le_iff.mp e).2
  change Kick.delta P j₀ Y₁ t ≤ Kick.delta P i₀ Y₀ t + 4*D₁
  unfold Kick.delta
  linarith only [x,y,norm_le_norm_sub_add (P.x j₀ t-Y₁.x t) (P.x i₀ t-Y₀.x t),
    norm_le_norm_sub_add (P.v j₀ t-Y₁.v t) (P.v i₀ t-Y₀.v t)]

def ray (B : ExtendedBackground) (L : RoughSpatialField) (p : V → RoughPin)
    (tree : G.IsTree) (o : V) (s : ℝ) (z : PhasePoint) (y : V) : RoughLeg (Kick.span B) L.value 0 :=
  RoughLeg.ofSpatialFlow L (Kick.zero B) integrableOn_zero (smooth B L tree o p s z y)

lemma ray_eq (t : ℝ) :
    Kick.path (ray B L p tree o s z y) t = atTime B L tree o p s z y t := rfl

def AccuratePins (B : ExtendedBackground) (P : GroupSystem n) (f : V → Fin n) (tree : G.IsTree)
    (o : V) (p : V → RoughPin) (D₁ : ℝ) :=
  ∀ y (h : 0 < G.dist o y), (p y).1 ∈ Icc (-B.Tbar) P.t₁ ∧
    ‖(p y).2 - segment P (f y) (f (treeParent G tree o y h)) (p y).1‖ ≤ D₁

def amp (B : ExtendedBackground) := Real.exp (Restoration.rate B)
lemma amp_one (B : ExtendedBackground) : 1 ≤ amp B := Real.one_le_exp (rate_nn B)
lemma amp_pos (B : ExtendedBackground) : 0 < amp B := Real.exp_pos _

lemma move (a : Kick.Field B L) (u : Bound B P i₀ W) (x : w.Prefixes B A P)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    Kick.delta P i₀ Y₀ t ≤ amp B * (Kick.delta P i₀ Y₀ s + 2*W) := by
  have h := ((prefix_info x.first).2.2.2).trans B.hT_le_one
  have l : |t-s| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ht.2,hs.1],by linarith [hs.2,ht.1]⟩
  refine (advance Y₀ a u x hs ht).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (rate_nn B) l)) ?_)
  exact add_nonneg (delta_nn ..) (by have := u.nonneg (physical x.first); positivity)

lemma arithmetic (hW : 0 ≤ W) (hD : 0 ≤ D₁) (j : ℕ) :
    amp B * ((8*amp B)^(j+1)*(W+D₁)+4*D₁+2*W) ≤ (8*amp B)^(j+1+1)*(W+D₁) := by
  have h : 1 ≤ (8*amp B)^(j+1) := one_le_pow₀ (by linarith [amp_one B])
  rw [pow_succ (8*amp B) (j+1),mul_assoc,mul_comm ((8*amp B)^(j+1))]
  have := amp_pos B
  have m := le_mul_of_one_le_left (add_nonneg hW hD) h
  nlinarith only [mul_le_mul_of_nonneg_left m this.le,mul_nonneg hW this.le,mul_nonneg hD this.le]

end
end CoulombR3.Section3.VelocityTest
