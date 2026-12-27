import CoulombR3.Section3.PlainDecay
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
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

variable {a : Ticket r g H}

variable {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {S : Set (State n)}

variable {a₁ T : ℝ}

/-- All ranks tested on a common Borel prefix, including simultaneous hits.
The coefficient and exponent are independent of the stopping rule. -/
def PlainBound (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ) (M₀ : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ w : Observation r B A D Z M₀ n,
    samples B (Fin n) w.crossing ≤ ENNReal.ofReal (C * (n:ℝ)^(-margin r))

lemma PlainBound.limit (h : PlainBound r B A D₀ Z M₀)
    (E : ∀ n, Set (State n))
    (v : ∀ᶠ n : ℕ in atTop, ∃ w : Observation r B A D₀ Z M₀ n, E n ⊆ w.crossing) :
    Tendsto (fun n => samples B (Fin n) (E n)) atTop (𝓝 0) := by
  obtain ⟨C,_,u⟩ := h
  have g := ((tendsto_rpow_neg_atTop (margin_pos r)).const_mul C).comp
    tendsto_natCast_atTop_atTop
  rw [mul_zero] at g
  have b := ENNReal.continuous_ofReal.continuousAt.tendsto.comp g
  rw [ENNReal.ofReal_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [u,v] with n bill q
  obtain ⟨w,d⟩ := q
  exact (measure_mono d).trans (bill w)

theorem proposition_3_14_plain (S : Background.Solution a₁ T)
    (cl : r.Clocks S.extended U bM) (e : r.Tiny ε) (s : Pins.Slots r.g r.ν d)
    (hγ : r.γ < Restoration.top r) (ts : r.Tests b₀ k) (gp : Gaps r)
    (par : Parameters r r₀ M₀) :
    ∀ᶠ Z : ℝ in atTop, ∃ D' : ℝ, 0 < D' ∧ selectionCut29 ε ≤ D' ∧ ∀ D₀ : ℝ, 0 < D₀ → D₀ < D' →
      ∀ᶠ A : ℝ in 𝓝[>] 0, PlainBound r S.extended A D₀ Z M₀ := by
  filter_upwards [install S cl e s hγ ts gp] with Z a
  obtain ⟨D,p,floor,t⟩ := a
  refine ⟨D,p,floor,?_⟩
  intro D₀ dp du
  filter_upwards [t D₀ dp du 0] with A z
  obtain ⟨K,fk,l⟩ := z
  obtain ⟨C,q,u⟩ := crossings par S.extended U bM ε d Z D₀ A b₀ k 0 fk
  refine ⟨C,q,?_⟩
  filter_upwards [l,u] with n v m
  exact m v.1 v.2

end
end CoulombR3.Section3.FirstEquality
