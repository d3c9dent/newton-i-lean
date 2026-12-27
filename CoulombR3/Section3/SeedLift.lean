import CoulombR3.Section3.StopTheorem
import CoulombR3.Section3.Specified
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

lemma within (z : D ≤ H) : (D.comap H.hom).map H.hom = D := by
  apply le_antisymm
  · constructor
    · rintro _ ⟨u,h,rfl⟩;exact h
    · rintro _ _ ⟨u,v,h,rfl,rfl⟩;exact h.2
  constructor
  · intro i h
    exact ⟨⟨i,z.1 h⟩,h,rfl⟩
  · intro i j h
    exact ⟨⟨i,z.1 (D.edge_vert h)⟩,⟨j,z.1 (D.edge_vert h.symm)⟩,⟨z.2 h,h⟩,rfl,rfl⟩

lemma sublift (_h : D ≤ H) (j : (D.comap H.hom).verts) : j.val.val ∈ D.verts := j.property

lemma native (z : D ≤ H) (x : D.verts) :
    ∃ j : (D.comap H.hom).verts, j.val.val = x.val :=
  ⟨⟨⟨x.val,z.1 x.2⟩,x.2⟩,rfl⟩

lemma track (ap : 0 < A) (pr : Prepared r B A D₀ Z M₀ hn hc) : Stop.Track B A P := by
  have z := pr.pref.first
  obtain ⟨_,_,_,_,t,⟨_,v,_,e,_⟩,_⟩ := z
  exact ⟨physical pr.pref.first,hn,e.le.trans v,ap⟩

lemma track_weights (l : Stop.Track B A P) :
    weights B A hn hc = Section3.total B A (labels hn hc) := funext fun _ => l.bill _

end
end CoulombR3.Section3.Specification
