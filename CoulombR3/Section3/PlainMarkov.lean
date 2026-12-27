import CoulombR3.Section3.PlainSample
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

structure Setup (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM ε d Z D₀ A b₀ : ℝ) (k b n : ℕ) (K : ℝ≥0∞) : Prop where
  sur : Survey r B U bM ε d Z D₀ A k b n
  prices : Prices r B U A n
  co : Charges r B U bM ε d Z D₀ A k b n K
  dp : 0 < D₀
  du : D₀ ≤ 1
  sel : Selects r B U A bM d ε D₀ Z k n
  cmp : Nonempty (Compiler r B A ε D₀ Z b₀ k n)
  win : Window r B U bM A d k n

namespace Observation
variable (w : Observation r B A D₀ Z M₀ n)

def covers (U : Pins.Calibration) (bM ε d b₀ : ℝ) (k b : ℕ) (a : Ticket r g H)
    (y : State n) (v : ℝ≥0∞) :=
  ∀ z : w.S, z.val = y → w.picked ε H z → a.Compatible B U A ε D₀ Z b₀ k w.hn (w.hc z) →
    ENNReal.ofReal (amount r B U A d bM Z k b g w.hn (w.hc z) H a.request) ≤ v

theorem one (sur : Survey r B U bM ε d Z D₀ A k b n)
    (h : Prices r B U A n) (co : Charges r B U bM ε d Z D₀ A k b n K)
    (par : Parameters r r₀ M₀) (dp : 0 < D₀) (du : D₀ ≤ 1)
    (rec₀ : w.Recorded U bM d ε k b) (b₀ : ℝ) (t : Tickets r g n) :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻ y, f y ∂samples B (Fin n)) ≤ due r B Z A k b K r₀ M₀ t ∧
      ∀ᵐ y ∂samples B (Fin n), w.covers U bM ε d b₀ k b t.2 y (f y) := by
  obtain ⟨H,a⟩ := t
  unfold due
  split
  · obtain ⟨f,m,v,l⟩ := a.pay sur h co par.nr par.star w.clock (w.source_meas rec₀ a)
      (w.accepts a par.visible b₀)
    refine ⟨f,m,v,?_⟩
    filter_upwards [l] with y q
    rintro z rfl u g
    exact q _ _ _ (w.start z) (w.stop z) g (w.full u g d bM b)
  next l =>
    refine ⟨fun _ => 0,measurable_const,by simp,Eventually.of_forall ?_⟩
    intro y z _ _ q
    exact (l (Ticket.limit q dp du)).elim

theorem markov (par : Parameters r r₀ M₀)
    (h : Setup r B U bM ε d Z D₀ A b₀ k b n K)
    (rec₀ : w.Recorded U bM d ε k b) (v : g < 5*r.K) :
    samples B (Fin n) (w.occurs g) ≤
      (∑ t : Tickets r g n, due r B Z A k b K r₀ M₀ t) / ENNReal.ofReal (boundAt r n g / 2) := by
  choose f m l e using (fun t : Tickets r g n =>
    w.one h.sur h.prices h.co par h.dp h.du rec₀ b₀ t)
  let F := fun y => ∑ t, f t y
  have mf : Measurable F := Finset.measurable_sum _ (fun _ _ => m _)
  have nn : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) w.hn)
  have p : 0 < boundAt r n g/2 := by unfold boundAt; positivity
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div mf.aemeasurable
    (ENNReal.ofReal_pos.mpr p).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right ?_ _))
  · filter_upwards [ae_all_iff.mpr e] with y hy
    rintro ⟨z,rfl,eq⟩
    exact (w.good z).compare h.sel h.cmp.some h.win v eq b (fun t => f t z.val)
      (fun H m a c => hy ⟨H,a⟩ z rfl m c)
  unfold F
  rw [lintegral_finsetSum _ (fun _ _ => m _)]
  exact Finset.sum_le_sum fun _ _ => l _
end Observation

end
end CoulombR3.Section3.FirstEquality
