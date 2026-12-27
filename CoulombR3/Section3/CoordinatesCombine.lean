import CoulombR3.Section3.CoordinatesArrange
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

open Sync
variable {D₀ F₀ : SimpleGraph V} {A₀ : D₀.Subgraph} {z : V → V}
  {X P₀ : List (Sym2 V)} {Y : List (Sym2 A₀.verts)} {o₀ : A₀.verts}
  {zi : A₀.verts → A₀.verts}

variable {N η α b₀ : ℝ} {g₀ k : ℕ} {w₀ : Sym2 V → ℝ}

variable {rate : Rates V} {δ : ℝ} {β γ : ℕ → ℝ} {q₀ : Sym2 V → ℝ → ℝ}
    {i j : ℕ} {Z : Finset (Sym2 V)}
attribute [local instance high] liveEq

variable {p : Option (Sym2 A₀.verts)}

structure PairedLog (A₀ : D₀.Subgraph) (M : SimpleGraph V) (o : A₀.verts)
    (P₀ X : List (Sym2 V)) (Y : List (Sym2 A₀.verts)) (p : Option (Sym2 A₀.verts))
    (w₀ : Sym2 V → ℝ) (q₀ : Sym2 V → ℝ → ℝ) (N : ℝ)
    (a b γ : ℕ → ℝ) (j : ℕ) (z : V → V) (zi : A₀.verts → A₀.verts) : Prop where
  outer : ShellLog A₀ M (leftOver A₀ X Y) o P₀ X w₀ q₀ N a b γ j z
  inner : InsideTrace A₀.coe (inside A₀ M) (w₀ ∘ embedEdge A₀) (q₀ ∘ embedEdge A₀) N a b γ j p Y zi
  ac : (A₀.spanningCoe.deleteEdges {e | e ∈ P₀}).IsAcyclic
  interior : Within A₀ X Y z zi
  keep : ∀ e ∈ (inside A₀ M).edgeSet, embedEdge A₀ e ∈ (leftOver A₀ X Y).edgeSet

structure Script (L : Layout V) (M : SimpleGraph V) (rate : Rates V)
    (A₀ : D₀.Subgraph) (X : List (Sym2 V)) (Y : List (Sym2 A₀.verts))
    (p : Option (Sym2 A₀.verts)) (j : ℕ) (π : Plan V) : Prop where
  out : covered π.outside = X.toFinset
  middle : π.middle = p.map (embedEdge A₀)
  inn : π.core = lift Subtype.val Y
  dis : ∀ e, π.middle = some e → e ∉ covered π.inside
  pos : π.outside.length = j
  len : π.inside.length ≤ Y.length
  outer : Manual L M rate π.core 0 π.outside π.outside.length
  inner : Manual L M rate ∅ π.outside.length π.inside π.count

variable (h : EndData A₀ M w₀ q₀ N δ η α b₀ g₀ k rate γ β)
  (log : PairedLog A₀ M o₀ P₀ X Y p w₀ q₀ N rate.lo rate.hi γ j z zi)
include h log

lemma PairedLog.inc (pr : ∀ e, p = some e → e ∈ A₀.coe.edgeSet) :
    ∀ e ∈ removals A₀ X Y, e ∈ D₀.edgeSet := by
  intro e he
  rcases List.mem_append.mp he with a|a
  · exact shell_mem h log.ac log.outer _ a
  obtain ⟨f,m,rfl⟩ := List.mem_map.mp a
  have b : f ∈ A₀.coe.edgeSet := by
    by_cases k : p = some f
    · exact pr f k
    exact sealed_inner log.inner f m (fun g l eq => k (eq.symm ▸ l))
  rw [Subgraph.edgeSet_coe] at b
  exact A₀.edgeSet_subset b

theorem write (r : L.Rooted M d) (dir : Tree.Directed L (leftOver A₀ X Y) z)
    (ex : Export D₀ (leftOver A₀ X Y) id w₀ q₀ N γ k rate) (hj : j+Y.length < 2*g₀) :
    ∃ π, Script L M rate A₀ X Y p j π := by
  have s := log.interior.site dir
  obtain ⟨dx,dy,dis⟩ := log.interior.split
  obtain ⟨l,b,m⟩ := from_shell h log.ac s log.outer r ex (by omega) dx (shell_skip A₀ X Y) dis
  have k := h.split
  have u := restrict_limits h.main A₀ k.connected k.subgraph
  obtain ⟨l',b',n,eq,pres⟩ := from_inside k.inner r u (ex.restrict A₀ s.preserve) log.inner dy hj
    (inside_keep log.keep k s) (s.rows _)
  have pj : l.length = j := by have := b.length; omega
  refine ⟨⟨l,p.map (embedEdge A₀),l'⟩,m,rfl,eq,pres,pj,n,?_,?_⟩
  · change Manual L M rate ((p.map (Sym2.map Subtype.val)).toFinset ∪ covered l') 0 l l.length
    rw [eq,pj]
    exact b
  change Manual L M rate ∅ l.length l' (l.length+l'.length)
  rwa [pj]

end Replay

end
end CoulombR3.Section3.Coordinates
