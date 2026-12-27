import CoulombR3.Section3.SeedSubtree
import CoulombR3.Section3.SeedShell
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

variable (h : EndData A₀ M w₀ q₀ N δ η α b₀ g₀ k rate γ β)
  (log : PairedLog A₀ M o₀ P₀ X Y p w₀ q₀ N rate.lo rate.hi γ j z zi)
include h log

theorem write_locked (r : L.Rooted M d) (dir : Tree.Directed L (leftOver A₀ X Y) z)
    (ex : Export D₀ (leftOver A₀ X Y) id w₀ q₀ N γ k rate) (hj : j+Y.length < 2*g₀) :
    ∃ π, Script L M rate A₀ X Y p j π ∧
      DisjointGroups A₀ (leftOver A₀ X Y) π.outside ∧
      (∀ x ∈ A₀.verts, ∀ e, ¬Need L M π.outside x e) ∧
      ∀ x ∈ A₀.verts, ∀ e, lock L M (π.outside ++ π.inside) x = some e → e ∈ A₀.edgeSet := by
  have s := log.interior.site dir
  obtain ⟨dx,dy,dis⟩ := log.interior.split
  let Y₁ := Y ++ ((Finset.univ : Finset A₀.verts).toList.map fun x => s(x,x))
  have d₁ : Disjoint X.toFinset (lift Subtype.val Y₁) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    unfold Y₁ at he'
    rw [lift_append,Finset.mem_union] at he'
    rcases he' with he'|he'
    · exact Finset.disjoint_left.mp dis he he'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he')
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    exact D₀.loopless.irrefl _ (shell_mem h log.ac log.outer _ (List.mem_toFinset.mp he))
  obtain ⟨l,b,m,free⟩ := from_shell_any h log.ac s log.outer Y₁ r ex (by omega) dx (shell_skip A₀ X Y) d₁
  have k := h.split
  have u := restrict_limits h.main A₀ k.connected k.subgraph
  obtain ⟨l',b',n,eq,int,pres⟩ := from_inside_internal k.inner r u (ex.restrict A₀ s.preserve) log.inner dy hj
    (inside_keep log.keep k s) (s.rows _)
  have pj : l.length = j := by have := b.length; omega
  refine ⟨⟨l,p.map (embedEdge A₀),l'⟩,⟨m,rfl,eq,pres,pj,n,?_,?_⟩,free,?_,?_⟩
  · change Manual L M rate ((p.map (Sym2.map Subtype.val)).toFinset ∪ covered l') 0 l l.length
    rw [eq,pj]
    exact b.trim (by unfold Y₁; rw [lift_append]; exact Finset.subset_union_left)
  · change Manual L M rate ∅ l.length l' (l.length+l'.length)
    rwa [pj]
  · intro x hx e he
    obtain ⟨⟨v,hv⟩,mark⟩ := he
    have skip := ((b.guide hv).excludes mark r.ord).2
    have mem : s(x,x) ∈ lift Subtype.val Y₁ := by
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨s(⟨x,hx⟩,⟨x,hx⟩),List.mem_append_right _
        (List.mem_map.mpr ⟨⟨x,hx⟩,by simp,rfl⟩),rfl⟩
    exact skip _ mem x (by simp) (.refl _)
  intro x hx e he
  change lock L M (l ++ l') x = some e at he
  unfold lock at he
  split at he
  · rename_i h₀
    have hn : Need L M (l ++ l') x e := (Option.some.inj he) ▸ h₀.choose_spec
    obtain ⟨⟨v,hv⟩,mark⟩ := hn
    rcases List.mem_append.mp hv with vp|vp
    · have skip := ((b.guide vp).excludes mark r.ord).2
      have mem : s(x,x) ∈ lift Subtype.val Y₁ := by
        apply List.mem_toFinset.mpr
        exact List.mem_map.mpr ⟨s(⟨x,hx⟩,⟨x,hx⟩),List.mem_append_right _
          (List.mem_map.mpr ⟨⟨x,hx⟩,by simp,rfl⟩),rfl⟩
      exact (skip _ mem x (by simp) (.refl _)).elim
    obtain ⟨w,hw,rfl⟩ := int _ _ vp
    rwa [Subgraph.edgeSet_coe] at hw
  contradiction

end Replay

end
end CoulombR3.Section3.Coordinates
