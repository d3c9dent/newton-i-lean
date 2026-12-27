import CoulombR3.Section3.PlainMargin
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

open Counting
variable {C Y Z₁ z c W : ℝ} {l : ℕ}
attribute [local irreducible] choices Ticket.overhead sizeConst

variable {D₁ : ℝ≥0∞}
attribute [local irreducible] Coordinates.Range.g

def expect (r : Coordinates.Range) (r₀ M₀ g : ℕ) :=
  if g = 0 then 1 + r.δ/2 else if g < largeRank r₀ M₀ then 1 - roughD0/2 else -35

theorem Parameters.expected (h : Parameters r r₀ M₀) (s : g < r.g) :
    exponent r r₀ M₀ g + margin r ≤ expect r r₀ M₀ g := by
  have l : (g:ℝ) ≤ r.g := by exact_mod_cast s.le
  have p := mul_le_mul_of_nonneg_left l (show 0 ≤ r.ζ by linarith [r.hz,r.p.hlam_pos])
  have t := h.cost
  have m : margin r ≤ roughD0/4 := min_le_right .. 
  unfold exponent front extra loss saved expect
  by_cases a : g = 0
  · simp only [a,↓reduceIte,Nat.cast_zero,mul_zero,add_zero,sub_zero]
    linarith [show margin r ≤ r.δ/2 from min_le_left ..]
  simp only [a,↓reduceIte]
  split
  · linarith [rough_pos]
  linarith [show roughD0 ≤ 1 by norm_num [roughD0]]

def gain (r : Coordinates.Range) (r₀ M₀ g : ℕ) :=
  if g = 0 then r.δ/2 else if g < largeRank r₀ M₀ then roughD0/4 else 34

theorem Parameters.separation (h : Parameters r r₀ M₀) (s : g < 5*r.K) :
    expect r r₀ M₀ g + gain r r₀ M₀ g ≤ rankThreshold r.K r.δ g := by
  unfold expect gain
  split
  next a =>
    rw [a,rankThreshold,ite_eq_left (Nat.zero_le _)]
    simp only [Nat.cast_zero,mul_zero,zero_div,sub_zero]
    linarith
  split
  next a => linarith [h.small a]
  linarith [above_five r s]
lemma gain_le (r : Coordinates.Range) (r₀ M₀ g : ℕ) :
    margin r ≤ gain r r₀ M₀ g := by
  unfold gain margin
  split_ifs
  · exact min_le_left ..
  · exact min_le_right ..
  exact min_le_of_right_le (by norm_num [roughD0])

theorem Parameters.total (h : Parameters r r₀ M₀)
    (B : ExtendedBackground) (Z A : ℝ) (k b : ℕ) (fk : K ≠ ⊤) (v : g < 5*r.K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      (∑ t : Tickets r g n, due r B Z A k b K r₀ M₀ t) ≤
        ENNReal.ofReal (D * (n:ℝ)^expect r r₀ M₀ g) := by
  obtain ⟨D,p,t⟩ := dues r B Z A k b fk r₀ M₀ g (margin_pos r)
  refine ⟨D,p,?_⟩
  filter_upwards [t,eventually_ge_atTop 1] with n a l
  exact a.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast l : (1:ℝ) ≤ n)
      (h.expected (first_limit r v).1)) p.le))

end
end CoulombR3.Section3.FirstEquality
