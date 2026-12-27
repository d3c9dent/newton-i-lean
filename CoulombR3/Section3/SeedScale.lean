import CoulombR3.Section3.SeedBook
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

variable {sizes : Full n → ℕ} {z : O.S} {C : ℝ}

theorem Grown.scaled (w : Grown r B A b₀ η k (labels hn hc) I₀ D)
    (lb : (n:ℝ)^(-ε) * base r D (Section3.total B A (labels hn hc)) ≤ volumeZ r B A D₀ Z (labels hn hc) D)
    (T : Full n → Set (Pins.Times n)) (b₂ : ℝ≥0∞)
    (l : volumeZ r B A D₀ Z (labels hn hc) D / 2 ≤
      ∑ H ∈ Pins.underlying (select r B A ε D₀ Z (labels hn hc) D),
        seedBill r B A (labels hn hc) D H * (Pins.timeProduct (clocks B A hn hc) H).real (T H)) :
    min b₂ 1 ≤ ∑ H ∈ Pins.underlying (select r B A ε D₀ Z (labels hn hc) D),
      contribution r B A ε hn hc D H (T H) b₂ := by
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have pos := lt_of_lt_of_le (by positivity : (0:ℝ) < (n:ℝ)^(-2:ℝ)) w.heavy
  have pm := mul_nonneg_seed (r:=r) (ε:=ε) pos.le
  have y : 1 ≤ multiplier r ε D (Section3.total B A (labels hn hc)) *
      (∑ H ∈ Pins.underlying (select r B A ε D₀ Z (labels hn hc) D),
        seedBill r B A (labels hn hc) D H * (Pins.timeProduct (clocks B A hn hc) H).real (T H)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right lb (by norm_num)).trans l) pm)
    rw [multiplier,Real.rpow_neg pn.le]
    have ps := Real.rpow_pos_of_pos pn ε
    field_simp
    exact le_rfl
  rw [Finset.mul_sum] at y
  have j := ENNReal.ofReal_le_ofReal y
  rw [ENNReal.ofReal_one,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg pm (mul_nonneg bill_nonneg measureReal_nonneg))] at j
  refine (show min b₂ 1 ≤ _ from le_trans (one_mul _).symm.le (mul_le_mul' j le_rfl)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [← mul_assoc,ENNReal.ofReal_mul (mul_nonneg pm bill_nonneg),measureReal_def,contribution,
    mul_right_comm]
  exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

end
end CoulombR3.Section3.Specification
