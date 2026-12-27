import CoulombR3.Section3.SeedTilt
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

lemma pool {f : Sym2 (Fin n) → LocalEdge P}
    (w : H ∈ Pins.underlying (select r B A ε D₀ Z f D)) :
    D ≤ H ∧ Pins.rankH (Pins.actualF f r.ν) H < r.g ∧
    ∀ e ∈ H.edgeSet, e ∉ D.edgeSet → ¬H.spanningCoe.IsBridge e →
      (n:ℝ)^(-4*r.α) ≤ Section3.total B A f e := by
  obtain ⟨X,t,rfl⟩ := (Pins.underlying_iff _ _).mp w
  exact ⟨t.1,t.2.1,fun e h m v => t.2.2.2.2.1 e ⟨h,m,v⟩⟩

def Allowed (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) {J : H.coe.Subgraph} (cut : Option (Sym2 J.verts)) :=
  ∀ e, cut = some e → e ∈ cyclic J.coe ∧ cost B A H hn hc (embedEdge J e) ≤ P.N^(2*r.p.lam) ∧
    ((edge H hn hc (embedEdge J e)).dStar B.Tbar).real univ ≤ P.N^(-r.p.a/2)

lemma Allowed.chosen (h : Allowed r B A hn hc cut)
    (s : Result r B A k i hn hc (.specified J ξ cut) q) :
    Chosen B (r.q i) H q.order.π hn hc := by
  intro e a
  rw [s.choice] at a
  obtain ⟨x,b,rfl⟩ := Option.map_eq_some_iff.mp a
  exact (h x b).2.2

theorem Grown.permit (w : Grown r B A b₀ η k (labels hn hc) I₀ D)
    (l : Stop.Track B A P) (ep : η < 1/100)
    (z : H ∈ Pins.underlying (select r B A ε D₀ Z (labels hn hc) D))
    {cut : Option (Sym2 (D.comap H.hom).verts)} (a : Allowed r B A hn hc cut) :
    r.SeedInfo B A b₀ k hn hc (D.comap H.hom) cut := by
  obtain ⟨h,_,u⟩ := pool z
  refine ⟨w.ready l ep h,?_,fun e t => ⟨(a e t).1,(a e t).2.1⟩⟩
  rw [within h]
  intro e m v c
  rw [l.size,l.bill]
  simpa only [neg_mul,Section3.total] using u e m v c

end
end CoulombR3.Section3.Specification
