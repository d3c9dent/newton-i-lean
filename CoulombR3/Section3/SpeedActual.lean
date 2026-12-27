import CoulombR3.Section3.SpeedData
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

variable {D₁ : ℝ} {f : V → Fin n}

variable {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
    {v₀ : TreeVolume.Times a.q}
variable (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

variable {I₀ D : Full n} {k₀ : ℕ}
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))

lemma all_incident (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ D)
    (u : i₀ ∈ D.verts) (ne : i₀ ≠ j₀)
    (big : (n:ℝ)^η < Section3.total B A (labels hn hc) s(i₀,j₀)) :
    s(i₀,j₀) ∈ D.edgeSet := by
  by_contra h
  have e : (⊤ : SimpleGraph (Fin n)).Adj i₀ j₀ := ne
  exact g.done.2.1 _ (.inl ⟨i₀,u,j₀,e,h,big,rfl⟩)

def SmallEdges (B : ExtendedBackground) (A M : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (D : Full n) :=
  ∀ j ∈ D.edgeSet, Section3.total B A (labels hn hc) j ≤ (n:ℝ)^M

lemma incident_bound
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ D)
    (u : i₀ ∈ D.verts) (m : η ≤ M) (e : SmallEdges B A M hn hc D)
    (j₀ : Fin n) (ne : i₀ ≠ j₀) : bulkWeight P B.T A i₀ j₀ ≤ (n:ℝ)^M := by
  rw [←price_eq hn hc B A ne]
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases h : s(i₀,j₀) ∈ D.edgeSet
  · exact e _ h
  exact le_trans (not_lt.mp (mt (all_incident g u ne) h))
    (Real.rpow_le_rpow_of_exponent_le p m)

lemma code_mem (a : Route r H) (y : a.J.verts) : code a y ∈ (a.J.map H.hom).verts :=
  ⟨y.val,y.property,rfl⟩

def rootAt (p₁ : Seat a) (v : TreeVolume.Times a.q) :=
  (scene a.q a.i v (p₁.u v) a.F a.S).L.anchor a.origin

include l₀ vc in
lemma root_mem : rootAt p₁ (project a.q t₀) ∈ Icc 0 P.t₁ :=
  ⟨le_max_right ..,(l₀.realizes vc).fits _⟩

include l₀ vc rel panel in
lemma root_bounded : ‖z₂.2‖ ≤ sizeR r B := by
  rw [rel.root]
  exact (l₀.realizes vc).bounded panel.lit a.origin (root_mem l₀ vc)

def traceCap (r : Coordinates.Range) (B : ExtendedBackground) (M N : ℝ) :=
  min (FeeM r M N) (scaleMax r B)

include l₀ vc panel g in
lemma trace_cap (ok : Scale r B A P) (hm : 0 ≤ M) (m : η ≤ M)
    (e : SmallEdges B A M hn hc (a.J.map H.hom)) (y : a.J.verts) :
    Bound B P (code a y) (traceCap r B M n) := by
  have h := l₀.realizes vc
  have u := impulse h.prefixes ok hm (by linarith [panel.size])
    (incident_bound g (code_mem a y) m e)
  have b := bounded_unpaid h.prefixes panel.fld (i₀:=code a y)
    (fun t ht => h.bounded panel.lit y.val ht)
  exact fun _ t => le_min (u _ t) (b _ t)

end
end CoulombR3.Section3.VelocityTest
