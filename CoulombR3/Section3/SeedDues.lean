import CoulombR3.Section3.SeedFee
import CoulombR3.Section3.SeedSummation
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

variable {C : ℝ}
def Modest (C θ : ℝ) (sizes : Full n → ℕ) :=
  ∀ H, (sizes H:ℝ) ≤ C^Fintype.card H.verts * (n:ℝ)^θ

theorem dues (B : ExtendedBackground) (Z A : ℝ)
    (k b : ℕ) (fk : K ≠ ⊤) (room : Room r ε θ) (cp : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ sizes : Full n → ℕ, Modest C θ sizes →
      (∑ j : Cases r n sizes, offer r B Z A ε θ k b K j.1) ≤
      ENNReal.ofReal (D * (n:ℝ)^(fixedPower ε θ+θ)) := by
  obtain ⟨D,u⟩ := constants r B Z A k (b+1) fk
  let D₁ := max D (ENNReal.ofReal C)
  have h : Constants D₁ r B Z A k (b+1) K :=
    ⟨u.one.trans (le_max_left ..),u.mult.trans (le_max_left ..),u.init.trans (le_max_left ..),
     u.chart.trans (le_max_left ..),u.unit.trans (le_max_left ..),u.ball.trans (le_max_left ..),
     (max_lt u.fin.lt_top ENNReal.ofReal_lt_top).ne⟩
  obtain ⟨J,hJ,v⟩ := route_sum r (scaleC_pos h) (fixedPower ε θ)
    (blockPower r ε θ) (massCap r Z k b) room.pos
  refine ⟨J,hJ,?_⟩
  filter_upwards [soft r B A room.pos,eventually_ge_atTop 3] with n e u₀ sizes hs
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast u₀
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply v n (blockCount n) (by omega) (one_le_blockCount p)
  rintro ⟨H,a⟩
  simp only [offer]
  split
  next l =>
    refine fee_le h a room p e ?_ l
    have t := ENNReal.ofReal_le_ofReal (hs H)
    rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow cp] at t
    exact t.trans (mul_le_mul' (pow_le_pow_left' (le_max_right ..) _) le_rfl)
  rw [mul_zero]
  exact bot_le

end
end CoulombR3.Section3.Specification
