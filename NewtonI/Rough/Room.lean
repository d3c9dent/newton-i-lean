import NewtonI.Rough.ShortPrice

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

variable {N x a b c d y z w p q k T R K P C D : ℝ} {i j l : ℕ}
/-- Numerical room for the pin and velocity cutoffs. No bound depends on the tree size. -/
structure Room (N X : ℝ) (B : RoughSpatialField) (a b : ℝ) : Prop extends Large N X where
  span : b-a ≤ X
  ball : unitBallVolumeR3 ≤ X
  field : B.bound ≤ X
  flow : Real.exp ((b-a) * (1+B.lip)) ≤ X
  step : Real.exp (max 1 B.lip * (b-a)) ≤ X
  curvature : B.remainder * (b-a) * Real.exp (3 * max 1 B.lip * (b-a)) *
    ((Real.exp (max 1 B.lip * (b-a)))^2+Real.exp (max 1 B.lip * (b-a))) ≤ X

lemma room_eventual (B : RoughSpatialField) (a b : ℝ) :
    ∀ᶠ N : ℝ in atTop, Room N (cap N) B a b := by
  have grows (c : ℝ) := cap_grows.eventually (eventually_ge_atTop c)
  filter_upwards [budget,grows (b-a),grows unitBallVolumeR3,grows B.bound,
    grows (Real.exp ((b-a)*(1+B.lip))),grows (Real.exp (max 1 B.lip*(b-a))),
    grows (B.remainder * (b-a) * Real.exp (3 * max 1 B.lip * (b-a)) *
    ((Real.exp (max 1 B.lip * (b-a)))^2+Real.exp (max 1 B.lip * (b-a))))]
    with N n h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨n,h₁,h₂,h₃,h₄,h₅,h₆⟩

lemma Room.speed {B : RoughSpatialField} (h : Room N x B a b)
    (h0 : 0 ∈ Icc a b) (nc : 0 ≤ C) (nk : 0 < K) (nr : 0 < R)
    (c : C ≤ x) (k : K ≤ x) (r : R ≤ x) :
    C+3*(B.bound*(b-a))+2*K+R+K ≤ x^15 := by
  have g := h.toLarge
  have t := (g.fixed (a:=3) (by norm_num) (by norm_num)).mul
    ((g.unit B.bound_nonneg h.field).mul (g.unit (sub_nonneg.mpr (h0.1.trans h0.2)) h.span))
  have w := g.unit nk.le k
  have u := (g.unit nc c).add t
  have s := ((u.add ((g.fixed (a:=2) (by norm_num) (by norm_num)).mul w)).add
    (g.unit nr.le r)).add w
  exact (s.up (by decide : 1+3+1+2+1+1+1+1+1 ≤ 15)).bound

end
end NewtonI.Rough
