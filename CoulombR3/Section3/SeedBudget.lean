import CoulombR3.Section3.SeedSoft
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

theorem fixed_exponent (room : Room r ε θ) (a : Route r H) :
    tally a ε θ (delta a.q a.J a.F) 0 + (-save (delta a.q a.J a.F) + a.targetPower θ)
      ≤ fixedPower ε θ := by
  unfold tally save Route.targetPower fixedPower
  split
  next h => rw [h,a.balanced h]; push_cast; linarith
  have z : 0 ≤ r.ζ := by linarith [r.hz,r.p.hlam_pos]
  have v := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr a.scant.le) (add_nonneg r.ha.le z)
  have u := (FirstEquality.top_pos r).trans_le (coarse_bounds r H a.mode).1
  have w : 0 ≤ 12*coarse r H a.mode*insideCost a.q a.J := by positivity
  linarith [room.small,charged_bridges a]

theorem block_exponent (a : Route r H) :
    tally a ε θ r.g 2 + (3*r.g:ℕ) ≤ blockPower r ε θ := by
  unfold tally blockPower
  linarith [charged_bridges a]

def lead (r : Coordinates.Range) := advance r + 2

def scaleC (r : Coordinates.Range) (D : ℝ≥0∞) :=
  D.toReal^(lead r+extraCount r)

lemma scaleC_pos (h : Constants D₁ r B Z A k b K) : 0 < scaleC r D₁ :=
  pow_pos (ENNReal.toReal_pos (zero_lt_one.trans_le h.one).ne' h.fin) _

lemma normalize (h : Constants D₁ r B Z A k b K) (p : 0 < (n:ℝ)) (l : ℕ) (Y M : ℝ)
    {u : ℝ} (_up : 0 ≤ u) :
    ((D₁^lead r * ENNReal.ofReal (n:ℝ)⁻¹)^l * power n Y) *
      (D₁^(extraCount r * l) * (power n M * ENNReal.ofReal u)) =
      ENNReal.ofReal ((scaleC r D₁/n)^l * ((n:ℝ)^(Y+M) * u)) := by
  rw [ENNReal.ofReal_mul (by positivity [scaleC_pos h]),ENNReal.ofReal_pow (by positivity [scaleC_pos h]),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)^(Y+M)),div_eq_mul_inv,
    ENNReal.ofReal_mul (scaleC_pos h).le,scaleC,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h.fin,pow_add,pow_mul D₁ (extraCount r)]
  change _ = _ * (power n (Y+M)*_)
  rw [power_plus p,mul_pow,mul_pow,mul_pow]
  ring


end
end CoulombR3.Section3.Specification
