import CoulombR3.Section3.PlainTicket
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

def times (a : Ticket r g H) (B : ExtendedBackground) (U : Pins.Calibration)
    (A d bM Z : ℝ) (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Pins.eligible B U r.base A d bM (labels hn hc) H
    (by exact_mod_cast hn : 3 ≤ (n:ℝ)) Z r.g k b r.ν a.request

lemma Compatible.valid (f : a.Compatible B U A ε D₀ Z b₀ k hn hc) (b : ℕ) :
    Pins.Valid B U r.base A (labels hn hc) H r.g k b r.ν a.request :=
  ⟨a.slot,f.1.gap,by simp [request],by simp [request]⟩

lemma Compatible.measured (f : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (u : t ∈ a.times B U A d bM Z k b hn hc) :
    Measurements r B U A bM d Z k b a.i hn hc a.q t (fun _ => 0) a.F a.S := by
  refine ⟨f.2.2.1,f.2.2.2,unrestrict (f.valid b) u,u.2.2,
    fun _ _ => ⟨le_rfl,(physical f.1.phys.first).nn⟩,?_⟩
  intro j e
  rw [a.middle] at e
  contradiction

def need (a : Ticket r g H) (B : ExtendedBackground) (A d Z : ℝ)
    (k b M₀ : ℕ) (p : 3 ≤ (n:ℝ)) (P : GroupSystem n) (v : TreeVolume.Times a.q) :=
  sufficient B A d M₀ a.q P v ∧ TimedAt B p (massCap r Z k b) a.q v

/-- Full, unprojected witnesses at a common stopping time. -/
def accepts (a : Ticket r g H) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM ε d Z D₀ A b₀ : ℝ) (k b M₀ : ℕ) (τ : State n → ℝ) (y : State n)
    (t : Pins.Times n) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    history P 0 = y ∧ τ y = P.t₁ ∧ a.Compatible B U A ε D₀ Z b₀ k hn hc ∧
    Visible B A P H ∧ FanPathBound (presentGraph P B.T A) M₀ ∧
    t ∈ a.times B U A d bM Z k b hn hc

theorem carries (a : Ticket r g H) (p : 3 ≤ (n:ℝ))
    {R : Set (State n × TreeVolume.Times a.q)}
    (w : ∀ y t, (y,t) ∈ E → a.accepts B U bM ε d Z D₀ A b₀ k b M₀ τ y t)
    (sub : R ⊆ forget a.q '' E) :
    Admits r B U bM ε d Z D₀ A b₀ k b a.i a.q .plain a.turn ∅
      (fun _ _ => 0) a.F a.S τ R (a.need B A d Z k b M₀ p) := by
  intro y v h
  obtain ⟨⟨z,t⟩,m,l⟩ := sub h
  change (z,project a.q t) = (y,v) at l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
  obtain ⟨P,hn,hc,e,u,f,c,r,b⟩ := w _ _ m
  exact ⟨P,e,u,⟨_,rfl,hn,hc,f.1,f.2.1,f.measured b⟩,fun _ h => (Set.notMem_empty _ h).elim,
    ⟨c,check_original f.2.1 b,r⟩,tags_original p f.2.1 b⟩
end Ticket

end
end CoulombR3.Section3.FirstEquality
