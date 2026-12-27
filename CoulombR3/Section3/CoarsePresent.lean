import CoulombR3.Section3.CoarseFan
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

variable (panel : Panel w B U M ε d Z D A C k b n data)
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin} {z₂ : Phases (Ed q) × PhasePoint}
  {E₁ : Set (Config (Ed q))}

variable {z₄ : PhasePoint} {s : ℝ}
    (e : Evidence w B U M ε d Z D A k b m o x F₀ use a z₄ s)

lemma chain_edges {V : Type} {T P : SimpleGraph V} {a b : V} {l : T.Walk a b}
    (t : l.support.IsChain P.Adj) : ∀ e ∈ l.edges, e ∈ P.edgeSet := by
  induction l with
  | nil => simp
  | @cons a b c u l ih =>
    rw [Walk.support_cons] at t
    have r : P.Adj a b := by
      cases l with
      | nil => simpa using t
      | cons => rw [Walk.support_cons,List.isChain_cons_cons] at t; exact t.1
    rw [Walk.edges_cons]
    exact List.forall_mem_cons.mpr ⟨r,ih t.tail⟩

lemma chain_cycle {e : Sym2 H.verts} {G : SimpleGraph H.verts}
    (t : IsPresentChord q.tree tree G s(a₁,b₁))
    (u : e ∈ (treePath q.tree tree a₁ b₁).edges) : e ∈ G.edgeSet := by
  obtain ⟨a,b,r,_,_,_,p⟩ := t
  rcases Sym2.eq_iff.mp r with m|m
  · rw [m.1,m.2] at u
    exact chain_edges p e u
  rw [m.1,m.2,← treePath_reverse,Walk.edges_reverse,List.mem_reverse] at u
  exact chain_edges p e u

lemma cycle_live (o : Orientation q) (v : Times q)
    (t : IsPresentChord q.tree tree (present H B A P) s(a₁,b₁))
    (p : ∀ j, OnPath tree a₁ b₁ j → PointCheck B A d P v j) :
    TestedPath B P A d o tree v a₁ b₁ := by
  intro j e
  have a := chain_cycle t e
  rw [o.names] at a
  exact ⟨(show (presentGraph P B.T A).Adj (o.child j) (o.father j) from a).2, p j e⟩

end
end CoulombR3.Section3.TreeVolume
