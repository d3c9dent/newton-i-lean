import CoulombR3.Section3.SeedRoute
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

variable {O : Observation r B A D₀ Z M₀ n} {a : Route r H} {η₁ : ℝ}

def Terminal (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η : ℝ) (k : ℕ)
    (f : Sym2 (Fin n) → LocalEdge P) (D : Full n) :=
  η < 1/100 ∧ D.Connected ∧ D.edgeSet.ncard ≤ lim r.g k η ∧
    ∀ Y, ¬ Reduction.Move n η r.α b₀ (Section3.total B A f) r.g k D Y

lemma Grown.terminal (u : Grown r B A b₀ η k f₀ I₀ D) (e : η < 1/100) :
    Terminal r B A b₀ η k f₀ D :=
  ⟨e,u.done.2.2.2.1,u.done.2.2.2.2.1,u.done.2.1⟩

lemma Terminal.ready (m : Terminal r B A b₀ η k (labels hn hc) (J.map H.hom))
    (l : Stop.Track B A P) : r.OKSeed B A b₀ k hn hc J := by
  refine ⟨J.map H.hom,η,m.1,?_⟩
  rw [l.size, show (fun e => Pins.weight B A (labels hn hc e)) = Section3.total B A (labels hn hc) from track_weights l]
  exact ⟨.refl,m.2.2.2,le_rfl,m.2.1,m.2.2.1,
    le_add_of_nonneg_right (mul_nonneg (by positivity) r.ha.le)⟩

def AdmissibleRoute (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A ε D Z b₀ η : ℝ) (k : ℕ) (a : Route r H) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  H ∈ Pins.underlying (select r B A ε D Z (labels hn hc) (a.J.map H.hom)) ∧
  Terminal r B A b₀ η k (labels hn hc) (a.J.map H.hom) ∧
  Pins.Gap H (fun j => (labels hn hc j).initialScale) P.N r.ν a.i ∧
  Result r B A k a.i hn hc a.mode a.q ∧
  (∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) r.ν ↔ j ∈ a.F) ∧
  (∀ e ∈ a.q.order.forest.edgeSet, e ∉ a.q.order.R.edgeSet →
    (matched B U (r.q a.i) (edge H hn hc e) ↔ e ∈ a.S)) ∧ Allowed r B A hn hc a.cut

lemma AdmissibleRoute.compatible
    (h : AdmissibleRoute r B U A ε D₀ Z b₀ η k a hn hc)
    (ap : 0 < A) (pr : Prepared r B A D₀ Z M₀ hn hc) :
    a.Compatible B U A ε D₀ Z b₀ k hn hc := by
  obtain ⟨m,t,u,l⟩ := h
  obtain ⟨X,hX,eq⟩ := (Pins.underlying_iff _ _).mp m
  have h₁ : r.Selected B A ε D₀ Z H (labels hn hc) :=
    ⟨pr.bound,X,eq,hX.2.2.2.2.2,hX.2.1,hX.2.2.1,hX.2.2.2.1⟩
  have z := track ap pr
  refine ⟨⟨pr.pref,pr.clean,h₁,a.slot,u,?_⟩,l⟩
  refine ⟨t.ready z,?_,fun e v => ⟨(l.2.2.2 _ v).1,(l.2.2.2 _ v).2.1⟩⟩
  intro e w c v
  rw [z.size,z.bill]
  simpa only [neg_mul,Section3.total] using (pool m).2.2 e w c v

end
end CoulombR3.Section3.Specification
