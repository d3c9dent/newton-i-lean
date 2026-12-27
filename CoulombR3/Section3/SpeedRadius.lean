import CoulombR3.Section3.SpeedStart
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
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

variable (num : LocalNumbers r θ η) (row : Row r.p ρ h)

def radExp (M ρ : ℝ) := (-1+M+ρ)/2

def sizeVelocity (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : ℕ) := gain B L * (width r B + 4*(8*amp B)^l*(3+2*bulkK0 r.β))

def rad (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField) (l : ℕ)
    (M ρ N : ℝ) := sizeVelocity r B L l * N^(radExp M ρ)

lemma rad_pos (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : ℕ) (M ρ : ℝ) (p : 0 < N) : 0 < rad r B L l M ρ N := by
  have := zero_lt_one.trans_le (width_one r B)
  have := amp_pos B
  have := gain_pos B L
  unfold rad sizeVelocity; positivity

lemma sqrt_scale (p : 0 < N) (e : N^(1-ρ)*Q^2 ≤ N^M) : Q ≤ N^radExp M ρ := by
  have h : Q^2 ≤ (N^radExp M ρ)^2 := by
    rw [←Real.rpow_mul_natCast p.le]
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p (1-ρ))
    rw [←Real.rpow_add p,show 1-ρ+radExp M ρ*(↑(2:ℕ):ℝ)=M by unfold radExp;push_cast;ring]
    exact e
  exact le_of_sq_le_sq h (by positivity)

include row num
lemma gamma_bound (p : 1 ≤ N) (rB : ExtendedBackground) (M : ℝ) :
    traceCap r rB M N ≤ (1+2*bulkK0 r.β)*N^radExp M ρ := by
  refine (min_le_left ..).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le p ?_) (by positivity))
  unfold radExp
  linarith [num.slow,row.floor,r.p.a_pos,r.p.hnu_lt,r.p.a_eq]

omit num in
lemma shift_bound (cut : a.cut = none) (p : 1 ≤ (n:ℝ)) (lo : 1/3-ρ ≤ M) :
    shift a ≤ 2*(n:ℝ)^radExp M ρ := by
  rw [shift]
  split
  · positivity
  rw [TreeVolume.radius,top_coarse cut,boxScaleP0_eq_rpow (zero_lt_one.trans_le p)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le p ?_) (by norm_num)
  unfold Restoration.top radExp
  linarith [r.p.hnu_lt,r.hz,r.hu']

lemma fits (cut : a.cut = none) (p : 1 ≤ (n:ℝ)) (lo : 1/3-ρ ≤ M)
    (qm : (n:ℝ)^(1-ρ)*Q^2 ≤ (n:ℝ)^M) :
    gain B L * (width r B * Q + 2*totalError B l (traceCap r B M n) (shift a)) ≤
      rad r B L l M ρ n := by
  have p₁ := sqrt_scale (zero_lt_one.trans_le p) qm
  have p₂ := add_le_add (gamma_bound num row p B M) (shift_bound row cut p lo)
  unfold rad sizeVelocity totalError
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left p₁
    (zero_le_one.trans (width_one ..))) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left p₂ (by have := amp_pos B;positivity)) (by norm_num)))
      (gain_pos B L).le).trans ?_
  exact le_of_eq (by ring)

end
end CoulombR3.Section3.VelocityTest
