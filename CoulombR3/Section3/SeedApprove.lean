import CoulombR3.Section3.SeedProduct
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

variable {q : Rates V} {Z : Finset (Sym2 V)} {i j k : ℕ} {l m : List (Move V)}
    {μ : Sym2 W → ℝ} {P : Record D R}
def Internal (D : SimpleGraph W) (f : W → V) (l : List (Move V)) : Prop :=
  ∀ e b, Move.ordinary e (some b) ∈ l → ∃ g ∈ D.edgeSet, Sym2.map f g = b

theorem approved_internal (c : Chart M f R o) (h : L.Rooted M d)
    (a : Flow L f o S) (w : μ e.val = q.mass (across f e))
    (z : ReadLog L f P) (gone : Gone L f e)
    (rule : Forced left right o S i (fun e => μ e.val) q.lo q.hi e P)
    (p : Pruned left right o (S.erase e) J P)
    (sup : Supported f o J Z) :
    ∃ m : Move V, m.edges = {across f e} ∧
      (∀ a b, m = .ordinary a (some b) → ∃ g ∈ D.edgeSet, Sym2.map f g = b) ∧ Approve L M q i Z m := by
  rcases rule with ⟨_,b⟩|⟨_,ord,b,u,v,Q,lu,lv,s⟩
  · exact ⟨.weak (across f e),rfl,by simp,fun _ _ _ => w.symm.trans_le b,by simp⟩
  have ax := a.skip gone
  rcases s with ⟨rfl,rfl,_⟩|⟨ne,rfl⟩
  · have l := gone_leaf p lu (List.mem_cons_self ..)
    have r := after_leaf p lv (by
      intro q
      exact l (.inr ⟨u,q,lu.2.2.1⟩))
    refine ⟨.ordinary _ (some (across f u)),rfl,?_,?_,?_⟩
    · intro d b he
      obtain ⟨_,rfl⟩ := Move.ordinary.inj he |>.imp_right Option.some.inj
      exact ⟨_,u.property.1,rfl⟩
    · intro d' L' b' h'
      have j := (ax.retime b').prune p ((z.retime b').log h'.ord)
      exact ⟨w.symm.trans_le b,fun anchor => guarded c j sup l r
        (parallel c h' ord.2.1 lu lv (z.retime b' _ _ (List.mem_cons_self ..))
          (common_clock anchor))⟩
    rintro g j h₀
    obtain ⟨rfl,rfl⟩ := Move.ordinary.inj h₀ |>.imp_right Option.some.inj
    exact guide c ax h.ord ord.2.1 lu lv (z _ _ (List.mem_cons_self ..)) r sup
  refine ⟨.ordinary _ none,rfl,by simp,?_,by simp⟩
  intro d' L' b' h'
  have y := (z.retime b').log h'.ord
  have j := (ax.retime b').prune p y
  refine ⟨w.symm.trans_le b,fun _ => ?_⟩
  have su : (left e,u) ∈ (left e,u)::(right e,v)::Q := List.mem_cons_self ..
  have sv : (right e,v) ∈ (left e,u)::(right e,v)::Q := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  exact guarded c j sup (gone_leaf p lu su) (gone_leaf p lv sv)
    ⟨(ax.retime b').stops c lu (y _ _ su) lv ne.symm,(ax.retime b').stops c lv (y _ _ sv) lu ne⟩

end Replay

end
end CoulombR3.Section3.Coordinates
