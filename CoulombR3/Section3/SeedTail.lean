import CoulombR3.Section3.SeedBudget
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
lemma box_cost (h : Constants D₁ r B Z A k b K) (a : Route r H) (p : 3 ≤ (n:ℝ))
    (L : ℝ) :
    boxes r B A L a.q (3*r.g) ≤ D₁^(extraCount r * Fintype.card H.verts) *
      (power n (3*r.g:ℕ) * ENNReal.ofReal (prob a.q.tree (blockCount n) L)) := by
  rw [boxes_eq]
  refine mul_le_mul' ?_ (mul_le_mul' ?_ le_rfl)
  · have l := (size_tree a.tree).1
    rw [← Set.fintypeCard_eq_ncard] at l
    have le : 1+(Fintype.card (Ed a.q)+3*r.g) ≤ extraCount r * Fintype.card H.verts := by
      unfold extraCount
      rw [add_mul]
      have y := Nat.le_mul_of_pos_right (3*r.g) a.order_pos
      omega
    refine le_trans ?_ (pow_le_pow_right' h.one le)
    rw [pow_add,pow_one,pow_add]
    exact mul_le_mul' h.ball (mul_le_mul' (pow_le_pow_left' h.free _) (pow_le_pow_left' h.base _))
  have l : blockCount n ≤ n := Nat.ceil_le.mpr
    ((Real.log_le_sub_one_of_pos (by linarith : 0 < (n:ℝ))).trans (by linarith))
  rw [FirstEquality.power,Real.rpow_natCast,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  exact pow_le_pow_left' (Nat.cast_le.mpr l) _


lemma exterior_cost (h : Constants D₁ r B Z A k b K) (a : Route r H) (θ : ℝ) (p : 0 < (n:ℝ)) :
    exteriorRate r B A K H (delta a.q a.J a.F) * a.target θ ≤
      D₁^(extraCount r * Fintype.card H.verts) *
        (power n (-save (delta a.q a.J a.F)+a.targetPower θ) * ENNReal.ofReal 1) := by
  rw [exteriorRate,Route.target,mul_assoc,ENNReal.ofReal_one,mul_one,power_plus p]
  exact mul_le_mul' (h.up h.unit (a.sparsity.trans
    (Nat.mul_le_mul_right _ (by unfold extraCount;omega)))) le_rfl

end
end CoulombR3.Section3.Specification
