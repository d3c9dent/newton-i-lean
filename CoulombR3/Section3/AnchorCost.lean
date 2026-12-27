import CoulombR3.Section3.AnchorUniform
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}

namespace Frame
variable (h : Frame D I)

variable {φ : V → Fin n} {m₁ : Bool} {D₁ : ℝ}

def cost (B : ExtendedBackground) (U : Pins.Calibration) (bM : ℝ) (l : ℕ) :=
  (16*amp B)^l * (margin B U bM+3)

lemma cost_one (B : ExtendedBackground) (U : Pins.Calibration) (bm : 0 ≤ bM) (l : ℕ) :
    1 ≤ cost B U bM l :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [amp_one B]))
    (by linarith [margin_nn B U bm])

def budget (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (l : ℕ) (mode : Bool) (N : ℝ) :=
  cost B U bM l * weightExtra r N mode * primary N

lemma budget_pos (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bm : 0 ≤ bM) (l : ℕ) (mode : Bool) (pn : 1 ≤ N) : 0 < budget r B U bM l mode N :=
  mul_pos (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le
    (cost_one B U bm l) (weight_one r pn mode))) (Rp _ (zero_lt_one.trans_le pn))

structure Funds (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (l n : ℕ) : Prop extends Calm r B U bM n where
  branch : FeeM r mu₁ n ≤ primary n
  upper : secondary n ≤ 1
  tiny : ∀ mode, budget r B U bM l mode n < secondary n

lemma funds (num : Numbers r θ η) (B : ExtendedBackground) (U : Pins.Calibration)
    (bm : 0 ≤ bM) (l : ℕ) : ∀ᶠ n : ℕ in atTop, Funds r B U bM l n := by
  filter_upwards [calm num B U bM,
    pay_constant (show -(1/2:ℝ)+(2*r.γ+mu₁/2) < -(1/2)+2*mu₁ from by
      linarith [num.gam,num.funds.2.2,mu₁_pos]) (1+2*bulkK0 r.β),
    pay (show 3*r.p.nu+(-(1/2:ℝ)+2*mu₁) < -(1/2)+4*mu₁ from
      by linarith [nu num,mu₁_pos]) (cost B U bM l)] with n h a b
  have p := zero_lt_one.trans_le h.pn
  refine ⟨h,a,Real.rpow_le_one_of_one_le_of_nonpos h.pn (by linarith [mu₁_small]),?_⟩
  intro mode
  rw [Real.rpow_add p,←mul_assoc] at b
  have m : weightExtra r n mode ≤ penalty r n := by
    unfold weightExtra;split; exact le_rfl;exact penalty_one r h.pn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m
    (zero_le_one.trans (cost_one B U bm l))) (Rp _ p).le) b

lemma shift_le (num : Numbers r θ η) (pn : 1 ≤ (n:ℝ)) (a : Route r H) :
    shift a ≤ 2*primary n := by
  unfold VelocityTest.shift
  split
  · exact mul_nonneg (by norm_num) (Rp _ (zero_lt_one.trans_le pn)).le
  rw [TreeVolume.radius,boxScaleP0_eq_rpow (zero_lt_one.trans_le pn)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.rpow_le_rpow_of_exponent_le pn (by linarith [num.high a,num.room a r.ha.le,num.pos,mu₁_pos])

lemma affordable (g : Funds r B U bM l n) (bm : 0 ≤ bM)
    (card : Fintype.card V ≤ l) (mode : Bool) (y : V) :
    cascade B (D.dist h.left y) (margin B U bM * weightExtra r n mode * primary n)
      (2*primary n) (primary n) ≤ budget r B U bM l mode n := by
  have p : 0 < primary n := Rp _ (zero_lt_one.trans_le g.pn)
  have w := weight_one r g.pn mode
  have x₀ := zero_le_one.trans (margin_nn B U bm)
  have w₀ := zero_le_one.trans w
  unfold cascade budget cost
  rw [mul_assoc ((16*amp B)^l),mul_assoc ((16*amp B)^l)]
  exact mul_le_mul (pow_le_pow_right₀ (by linarith [amp_one B])
    ((path_short h.layout.tree h.left y).le.trans card))
    (by linarith only [le_mul_of_one_le_left p.le w]) (by positivity)
    (by positivity [amp_pos B])
end Frame

end
end CoulombR3.Section3.Anchor
