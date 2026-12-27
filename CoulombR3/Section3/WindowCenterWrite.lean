import CoulombR3.Section3.SeedSubtree
import CoulombR3.Section3.WindowCenterLog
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
  (log : PairedLog A₀ M o₀ P₀ X [] none w₀ q₀ N rate.lo rate.hi γ j z zi)
include h log

theorem center_write (asg : Assignment (leftOver A₀ X []) z) (r : L.Rooted M d) (dir : Tree.Directed L (leftOver A₀ X []) (shiftBase A₀ z o₀))
    (ex : Export D₀ (leftOver A₀ X []) id w₀ q₀ N γ k rate) (hj : j < 2*g₀) :
    ∃ π, Script L M rate A₀ X [] none j π ∧
      DisjointGroups A₀ (leftOver A₀ X []) π.outside ∧
      (∀ x ∈ A₀.verts, ∀ e, ¬Need L M π.outside x e) ∧
      ∀ x ∈ A₀.verts, ∀ e, lock L M (π.outside ++ π.inside) x = some e → e ∈ A₀.edgeSet := by
  have con := h.split.connected
  have s := ((center_root con log.interior
    asg o₀).2.1).site dir
  obtain ⟨dx,dy,dis⟩ := log.interior.split
  let Y₁ := ([] : List (Sym2 A₀.verts)) ++ ((Finset.univ : Finset A₀.verts).toList.map fun x => s(x,x))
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
  obtain ⟨l,b,m,free⟩ := centered_shell h log.ac s (center_shift con log.interior o₀) log.outer Y₁ r ex (by omega) dx (shell_skip A₀ X []) d₁
  have pj : l.length = j := by have := b.length; omega
  have outside : ∀ x ∈ A₀.verts, ∀ e, ¬Need L M l x e := by
    intro x hx e he
    obtain ⟨⟨v,hv⟩,mark⟩ := he
    have skip := ((b.guide hv).excludes mark r.ord).2
    have mem : s(x,x) ∈ lift Subtype.val Y₁ := by
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨s(⟨x,hx⟩,⟨x,hx⟩),List.mem_append_right _
        (List.mem_map.mpr ⟨⟨x,hx⟩,by simp,rfl⟩),rfl⟩
    exact skip _ mem x (by simp) (.refl _)
  refine ⟨⟨l,none,[]⟩,⟨m,rfl,by simp [Plan.core,lift],by simp,pj,le_rfl,?_,.nil _⟩,free,outside,?_⟩
  · change Manual L M rate (∅ ∪ covered []) 0 l l.length
    rw [pj,covered_nil,Finset.union_empty]
    exact b.trim (Finset.empty_subset _)
  intro x hx e he
  change lock L M (l ++ []) x = some e at he
  rw [List.append_nil] at he
  unfold lock at he
  split at he
  · rename_i u
    exact (outside x hx _ u.choose_spec).elim
  contradiction

end Replay

end
end CoulombR3.Section3.Coordinates
