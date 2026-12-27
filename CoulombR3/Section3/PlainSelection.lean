import CoulombR3.Section3.PlainExponents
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

def Gaps (r : Coordinates.Range) :=
  ∀ j < r.R, r.α < rankThreshold r.K r.δ j - rankThreshold r.K r.δ (j+1)

def graphWeight (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) : Pins.Graphs n → ℝ :=
  weightP ((n:ℝ)^r.ζ) D Z (Real.log n) (Section3.total B A f) (stamps B A f)

def mass (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  rankSum (Pins.actualF f r.ν) (graphWeight r B A D Z f)

def boundAt (r : Coordinates.Range) (n g : ℕ) := (n:ℝ)^rankThreshold r.K r.δ g

def control (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  ∀ j ≤ r.R, mass r B A D Z f j ≤ boundAt r n j

def chosenAt (r : Coordinates.Range) (B : ExtendedBackground) (A ε D Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (I : Full n) (s : ℕ → ℝ) :=
  Pins.Witness r.K r.g r.R n r.δ r.α ε D Z (Pins.actualF f r.ν)
    (Section3.total B A f) (graphWeight r B A D Z f) I s

def Selects (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A bM d ε D Z : ℝ) (k n : ℕ) :=
  ∀ (p : 3 ≤ (n:ℝ)) (P : GroupSystem n) (f : Sym2 (Fin n) → LocalEdge P),
    r.Prefixes B A P → control r B A D Z f →
    ∀ (I : Full n) (a s : ℕ → ℝ),
    Pins.Mode r.K k r.R n r.δ r.α ((n:ℝ)^r.ζ) (Pins.actualF f r.ν)
      (Section3.total B A f) (graphWeight r B A D Z f) I a s →
    let Y := chosenAt r B A ε D Z f I s
    (∀ H ∈ Pins.underlying Y, r.Selected B A ε D Z H f) ∧
    Pins.GoodTimes B U r.base A d bM f p Z r.ζ
      (selectionZ (Pins.actualF f r.ν) I r.R a (graphWeight r B A D Z f)) r.g r.ν a Y

theorem select_graphs (cl : r.Clocks B U bM) (e : r.Tiny ε)
    (s : Pins.Slots r.g r.ν d) (gaps : Gaps r) (k : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∃ D' : ℝ, 0 < D' ∧ selectionCut29 ε ≤ D' ∧ ∀ D₀ : ℝ, 0 < D₀ → D₀ < D' →
      ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, Selects r B U A bM d ε D₀ Z k n := by
  have u : ε < r.α/10 := by linarith [e.2.2,min_le_left r.α r.σ,r.ha]
  filter_upwards [Pins.selection_exact r.hk r.hd (r.hd'.trans r.hu) r.ha e.1 u k s.1
    r.ar gaps] with Z choose
  obtain ⟨c₀,hc,floor,sel⟩ := choose
  refine ⟨c₀,hc,floor,?_⟩
  intro D cp small A ha
  filter_upwards [cl.table ha s.1 (s.d_lt le_rfl),
    tendsto_natCast_atTop_atTop.eventually (sel D cp small)] with n data pick
  intro hn P f pref sums J a v mode Y
  have t := data P pref
  constructor
  · intro H hH
    obtain ⟨X,⟨_,rk,sz,extn,_,pos⟩,eq⟩ := (Pins.underlying_iff Y _).mp hH
    exact ⟨sums,X,eq,pos,rk,sz,extn⟩
  let μ := Pins.lawOf B A ∘ f
  let _ : ∀ j, IsFiniteMeasure (μ j) := fun j => (t.law (f j)).finite
  apply Pins.paid_times t hn s (fun _ ok => ok.2.1)
  refine pick hn B.T B.hT _ Pins.actualF_ambient r.ζ μ (Pins.exceptions B U r.base A d ∘ f)
    (fun j _ => Pins.accepted_limit B U r.base A d (f j) t.maxTime)
    (fun j => Pins.exceptions_meas B U r.base A d (f j) t.h0)
    (fun j _ => (t.law (f j)).pos) ?_ (Section3.total B A f) (stamps B A f)
    (fun j _ => omega_weight pref.first t.large ha (f j))
    (fun j _ => Pins.pin_bin t hn (f j)) sums J a v mode
  intro j _
  have v := t.rare (f j)
  rw [t.size] at v
  exact v

end
end CoulombR3.Section3.FirstEquality
