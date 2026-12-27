import CoulombR3.Section3.SeedFront
import CoulombR3.Section3.SeedTail
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

open Counting
theorem fee_le (h : Constants D₁ r B Z A k (b+1) K) (a : Route r H) (room : Room r ε θ)
    (p : 3 ≤ (n:ℝ)) (e : Soft r B A θ n)
    (s : (m:ℝ≥0∞) ≤ D₁^Fintype.card H.verts * power n θ)
    (l : Fintype.card H.verts ≤ 101*blockCount n) :
    m * a.tariff B Z A ε θ k b K ≤ ENNReal.ofReal
      (entryFee (scaleC r D₁) (fixedPower ε θ) (blockPower r ε θ) (massCap r Z k b)
        (blockCount n) (encode ⟨H,a⟩)) := by
  have np : 0 < (n:ℝ) := by linarith
  have nn : 1 ≤ (n:ℝ) := by linarith
  have cp := scaleC_pos h
  rw [Route.tariff,entryFee,ite_eq_left (show
    Fintype.card (encode ⟨H,a⟩).1 ≤ 101*blockCount n from l)]
  let v := Counting.prob a.q.tree (blockCount n) (massCap r Z k b)
  change _ ≤ ENNReal.ofReal ((scaleC r D₁/n)^Fintype.card H.verts * min ((n:ℝ)^fixedPower ε θ) ((n:ℝ)^blockPower r ε θ*v))
  rcases le_total ((n:ℝ)^fixedPower ε θ) ((n:ℝ)^blockPower r ε θ*v) with j|j
  · rw [min_eq_left j]
    refine (mul_le_mul' le_rfl (min_le_left ..)).trans ?_
    rw [Route.fixedFee,←mul_assoc,←mul_assoc]
    refine (mul_le_mul' (front_bound h a p e s ε _ _) (exterior_cost h a θ np)).trans ?_
    rw [normalize h np _ _ _ zero_le_one,mul_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le nn (fixed_exponent room a)) (by positivity))
  rw [min_eq_right j]
  refine (mul_le_mul' le_rfl (min_le_right ..)).trans ?_
  rw [Route.blockFee,←mul_assoc,←mul_assoc]
  refine (mul_le_mul' (front_bound h a p e s ε _ _) (box_cost h a p _)).trans ?_
  rw [normalize h np _ _ _ (prob_nonneg ..)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le nn (block_exponent a)) (prob_nonneg ..)) (by positivity))

end
end CoulombR3.Section3.Specification
