import CoulombR3.Section3.SpeedTrips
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
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Specification.Diagram
variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
    {v₀ : Ed q → RoughPin} {σ : Finset (Ed q)} {turn : Orientation q}
    {tree₀ : q.tree.IsTree} {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}
    {μ : H.verts → Measure RoughPin}

def againSet (p₁ : Seat a) (B : ExtendedBackground) (C : ℝ) (L : RoughSpatialField) :=
  returns (root:=a.entry) a.held a.away a.twigs r B C L p₁.clock
lemma again_set_m : MeasurableSet (againSet p₁ B C L) :=
  returns_m _ _ p₁.clock_meas

def returnFee (r : Coordinates.Range) (B : ExtendedBackground) (C A : ℝ) (l : ℕ) :=
  (menuBound l:ℝ≥0∞)*(fixed r B A (budget r B C) l *
    ENNReal.ofReal (hitUnit (budget r B C)*4))

lemma return_fin (r : Coordinates.Range) (B : ExtendedBackground) (C A : ℝ) (l : ℕ) :
    returnFee r B C A l ≠ ⊤ := by
  have := fixed_fin r B A (budget r B C) l
  unfold returnFee;finiteness

lemma hit_eq (pn : 0 < (n:ℝ)) :
    hitFee W n = ENNReal.ofReal (hitUnit W*4) * power n (-7/100) := by
  rw [hitFee,step,TreeVolume.allowance,lag,mul_div_assoc,←Real.rpow_sub pn,
    ←mul_assoc,show -(1/10:ℝ) - -(3/100:ℝ) = -7/100 by ring]
  exact ENNReal.ofReal_mul' (Real.rpow_nonneg pn.le _)

lemma step_eventually : ∀ᶠ n : ℕ in atTop, step n ≤ lag n := by
  filter_upwards [tendsto_rpow_atTop (show (0:ℝ) < 7/100 by norm_num) |>.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)) |>.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 1] with n h p
  have pn : 0 < (n:ℝ) := by exact_mod_cast p
  have u : (4:ℝ) ≤ (n:ℝ)^(7/100:ℝ) := h
  refine (mul_le_mul_of_nonneg_right u (allowance_pos pn).le).trans ?_
  unfold lag TreeVolume.allowance
  rw [←Real.rpow_add pn]
  norm_num

theorem repeat_charge (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (st : step n ≤ lag n) (small : Fintype.card a.J.verts ≤ l) :
    p₁.pins B U A (againSet p₁ B C data.field) ≤
      returnFee r B C A l * ENNReal.ofReal (Real.log n)^3 * power n (13*r.p.nu*r.g-7/100) := by
  let v := net r B U A a.q a.mode a.F p₁.use
  let := net_fin panel.law a.q a.mode a.F p₁.use
  have h := returns_cost (root:=a.entry) (sub:=a.twigs) a.held a.away p₁.clock_meas data
    panel.nn panel.positive st small v (assign_ok _ _ panel.law _ _ _)
  have p : 1 ≤ (n:ℝ) := by linarith [panel.size]
  refine (p₁.tax panel.law p _).trans ?_
  rw [smul_apply,smul_eq_mul]
  refine (mul_le_mul' le_rfl h).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.mpr (trip_count small)) le_rfl)).trans ?_
  rw [returnFee,sub_eq_add_neg,power_plus panel.positive,factor_eq p,hit_eq panel.positive,
    neg_div]
  exact le_of_eq (by ring)

end
end CoulombR3.Section3.VelocityTest
