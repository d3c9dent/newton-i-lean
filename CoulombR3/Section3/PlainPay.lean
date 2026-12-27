import CoulombR3.Section3.PlainRelation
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

namespace Ticket
def tariff (a : Ticket r g H) (B : ExtendedBackground) (Z A : ℝ)
    (k b : ℕ) (K : ℝ≥0∞) (r₀ M₀ : ℕ) :=
  ENNReal.ofReal (coefficient r H g) * (factor r B Z A k b a.q .plain *
    min (rateBill r B A K r₀ M₀ g H) (boxes r B A (massCap r Z k b) a.q (3*r.g)))

theorem tariff_bound (a : Ticket r g H) (p : 3 ≤ (n:ℝ))
    (sur : Survey r B U bM ε d Z D₀ A k b n)
    (h : Prices r B U A n) (co : Charges r B U bM ε d Z D₀ A k b n K)
    (nr : 0 < r₀) (rp : 40 ≤ roughD0*r₀)
    {R : Set (State n × TreeVolume.Times a.q)}
    (m : Measurable τ) (e : MeasurableSet R)
    (c : Admits r B U bM ε d Z D₀ A b₀ k b a.i a.q .plain a.turn ∅
      (fun _ _ => 0) a.F a.S τ R (a.need B A d Z k b M₀ p)) :
    ENNReal.ofReal (coefficient r H g) * payment B A τ a.turn R (fun _ => 1) ≤
      a.tariff B Z A k b K r₀ M₀ := by
  have l : Measurable (fun _ : TreeVolume.Times a.q => fun _ : H.verts => (0:ℝ)) :=
    measurable_const
  apply mul_le_mul_right
  rcases le_total (rateBill r B A K r₀ M₀ g H) (boxes r B A (massCap r Z k b) a.q (3*r.g)) with u|u
  · rw [min_eq_left u]
    have bound := at_size sur h.toStable co nr rp a.away a.root m l e
      (c.weaken (ask':=sufficient B A d M₀ a.q) fun _ _ w => w.1)
    rw [a.fixed] at bound
    exact bound
  rw [min_eq_right u]
  refine (c.weaken (ask':=fun _ => TimedAt B p (massCap r Z k b) a.q)
    (fun _ _ w => w.2)).volume sur a.root m l e ?_
  exact fun _ _ t => h.by_all_tags p sur.bound t a.exempt

def PaysAt (a : Ticket r g H) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM ε d Z D₀ A b₀ : ℝ) (k b : ℕ) (τ : State n → ℝ) (E : Set (State n × Pins.Times n))
    (y : State n) (u : ℝ≥0∞) :=
  ∀ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    history P 0 = y → τ y = P.t₁ → a.Compatible B U A ε D₀ Z b₀ k hn hc →
    a.times B U A d bM Z k b hn hc ⊆ Prod.mk y ⁻¹' E →
    ENNReal.ofReal (billed r B A H hn hc g *
      (Pins.timeProduct (clocks B A hn hc) H).real (a.times B U A d bM Z k b hn hc)) ≤ u

theorem pay (a : Ticket r g H)
    (sur : Survey r B U bM ε d Z D₀ A k b n)
    (h : Prices r B U A n) (co : Charges r B U bM ε d Z D₀ A k b n K)
    (nr : 0 < r₀) (rp : 40 ≤ roughD0*r₀)
    (m : Measurable τ) (e : MeasurableSet E)
    (w : ∀ y t, (y,t) ∈ E → a.accepts B U bM ε d Z D₀ A b₀ k b M₀ τ y t) :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻ y, f y ∂samples B (Fin n)) ≤ a.tariff B Z A k b K r₀ M₀ ∧
      ∀ᵐ y ∂samples B (Fin n), a.PaysAt B U bM ε d Z D₀ A b₀ k b τ E y (f y) := by
  obtain ⟨R,mr,sub,ae⟩ := select_core B a.q e
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast h.large
  refine ⟨fun y => ENNReal.ofReal (coefficient r H g) * sectionMass B A τ a.turn R y,
    measurable_const.mul (section_meas (by linarith) B A m a.turn mr),?_,?_⟩
  · rw [lintegral_const_mul _ (section_meas (by linarith) B A m a.turn mr),section_total B A τ a.turn mr]
    exact a.tariff_bound p sur h co nr rp m mr (a.carries p w sub)
  filter_upwards [ae] with y c
  rintro P hn hc rfl v g s
  have fin := clocks_finite g.1
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (measureReal_mono s)
    billed_nonneg)).trans (section_charge h.pos g.1 g.2.1 v c a.turn mr _)
end Ticket

end
end CoulombR3.Section3.FirstEquality
