import NewtonI.Coarse.Pay
import NewtonI.Coarse.Blend

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {τ : ℝ} {tag : Set (Ed q)} {I : Type} [Fintype I]
  {data : RoughFieldData B.Tbar B.T} {r : ℕ}
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin}
  {E : Set (Config (Ed q))}
  {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}
  {s₁ : ℝ} {fixed : {v // ¬outside J v} → RoughPin} {pins : Subtype (outside J) → RoughPin}
  {z₄ : PhasePoint}

def price (M τ : ℝ) (n card r tax : ℕ) :=
  (8 * roughEdgeCost M) ^ card * ENNReal.ofReal ((n:ℝ) ^ (13*τ*tax-roughD0*r))

lemma room_cost (ok : Rough.Fits data n) (u : Room B n) (hr : 1 ≤ r) :
    max 1 (ballCost B) ≤ ENNReal.ofReal ((n:ℝ) ^ (roughD0*r)) := by
  have a := ok.1.toLarge.ge
  have p : 0 < roughD0 := by norm_num [roughD0]
  have b : roughD0 ≤ roughD0*r :=
    le_mul_of_one_le_right p.le (by exact_mod_cast hr)
  refine max_le (ENNReal.one_le_ofReal.mpr
    (Real.one_le_rpow a (p.le.trans b))) ?_
  rw [← ENNReal.ofReal_toReal (ballCost_lt B).ne]
  apply ENNReal.ofReal_le_ofReal
  refine (Rough.phase_box data ok B.pos u.budget).trans ?_
  unfold Rough.cap
  rw [← Real.rpow_mul_natCast (zero_le_one.trans a)]
  exact Real.rpow_le_rpow_of_exponent_le a (le_trans (by norm_num [roughD0]) b)

lemma cheap (B : Kit) : 1 ≤ roughEdgeCost B.M := by
  have z := ENNReal.one_le_ofReal.mpr B.mass
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ z)

theorem total (ok : Rough.Fits data n) (u : Room B n)
    (q : Branch H) (τ : ℝ) (tax r L : ℕ) (hr : 1 ≤ r)
    (sub : q.tree ≤ H.coe) (count : L ≤ 8^H.edgeSet.ncard) :
    ENNReal.ofReal ((n:ℝ)^(13*τ*tax)) *
      (L*(max 1 (ballCost B) * cost B q r)) ≤
      price B.M τ n H.edgeSet.ncard r tax := by
  have v : (L:ℝ≥0∞) ≤ 8 ^ H.edgeSet.ncard := by exact_mod_cast count
  have m := room_cost ok u hr
  have t := pow_le_pow_right₀ (cheap B) (tr_count sub).1
  have hn := ok.1.toLarge.ge
  have p : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  unfold price cost
  refine (mul_le_mul' le_rfl (mul_le_mul' v (mul_le_mul' m (mul_le_mul' t le_rfl)))).trans_eq ?_
  rw [show 13*τ*↑tax-roughD0*↑r = 13*τ*↑tax + (roughD0*↑r + -Rough.double*↑r) by
    unfold Rough.double; ring, Real.rpow_add p,Real.rpow_add p,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),mul_pow]
  ring

end
end NewtonI.Coarse
