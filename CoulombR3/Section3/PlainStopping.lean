import CoulombR3.Section3.PlainSelection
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

def pool (r : Coordinates.Range) (B : ExtendedBackground) (A ε D Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  chosenAt r B A ε D Z f ⊥ (fun _ => (n:ℝ)^(-4/(r.K:ℝ)))

structure Prepared (r : Coordinates.Range) (B : ExtendedBackground)
    (A D Z : ℝ) (M₀ : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  pref : r.Prefixes B A P
  clean : r.Clean B A (labels hn hc)
  fan : FanPathBound (presentGraph P B.T A) M₀
  bound : control r B A D Z (labels hn hc)

lemma pool_visible (v : 4/(r.K:ℝ) < alpha0)
    (h : H ∈ Pins.underlying (pool r B A ε D₀ Z (labels hn hc))) :
    Visible B A P H := by
  obtain ⟨X,hX,rfl⟩ := (Pins.underlying_iff _ _).mp h
  exact visible_cycle hn hc X v hX.2.2.2.2.1

lemma pool_small (h : H ∈ Pins.underlying (pool r B A ε D₀ Z f₀)) :
    Pins.rankH (Pins.actualF f₀ r.ν) H < r.g := by
  obtain ⟨_,e,rfl⟩ := (Pins.underlying_iff _ _).mp h
  exact e.2.1

def Equality (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (g : ℕ) :=
  mass r B A D Z f g = boundAt r n g

theorem Prepared.picked (sel : Selects r B U A bM d ε D₀ Z k n)
    (pr : Prepared r B A D₀ Z M₀ hn hc) (s : g < 5*r.K)
    (eq : Equality r B A D₀ Z (labels hn hc) g) :
    let f := labels hn hc
    let Y := pool r B A ε D₀ Z f
    (∀ H ∈ Pins.underlying Y, r.Selected B A ε D₀ Z H f) ∧
    Pins.GoodTimes B U r.base A d bM f (by exact_mod_cast hn) Z r.ζ
      (boundAt r n g) r.g r.ν (plain29 g) Y := by
  intro f Y
  have u := (first_limit r s).2
  have z := sel (by exact_mod_cast hn) P f pr.pref pr.bound ⊥ (plain29 g)
    (fun _ => (n:ℝ)^(-4/(r.K:ℝ))) (.inl ⟨g,u,rfl,eq,rfl,rfl⟩)
  have e : selectionZ (Pins.actualF f r.ν) ⊥ r.R (plain29 g) (graphWeight r B A D₀ Z f) =
      boundAt r n g := (plain_z29 _ _ _ _ u).trans eq
  exact ⟨z.1,e ▸ z.2⟩

def baseRequest (a : Ticket r g H) (B : ExtendedBackground)
    (U : Pins.Calibration) (A : ℝ) (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Pins.Gap H (fun j => (labels hn hc j).initialScale) P.N r.ν a.i ∧
  Result r B A k a.i hn hc .plain a.q ∧
  (∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) r.ν ↔ j ∈ a.F) ∧
  (∀ e ∈ a.q.order.forest.edgeSet, e ∉ a.q.order.R.edgeSet →
    (matched B U (r.q a.i) (edge H hn hc e) ↔ e ∈ a.S))

lemma compatible_iff (f : Prepared r B A D₀ Z M₀ hn hc)
    (m : r.Selected B A ε D₀ Z H (labels hn hc)) :
    a.Compatible B U A ε D₀ Z b₀ k hn hc ↔ baseRequest a B U A k hn hc :=
  ⟨fun h => ⟨h.1.gap,h.2⟩,fun h => ⟨⟨f.pref,f.clean,m,a.slot,h.1,True.intro⟩,h.2⟩⟩

end
end CoulombR3.Section3.FirstEquality
