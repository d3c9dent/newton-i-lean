import CoulombR3.Section2.ReducePruning
import CoulombR3.Section2.ReducePrescribed
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {W E : Type} [Fintype W] [Fintype E] {l r : E → W} {root : Option W} {S : Finset E} {e : E}

lemma unique_remaining {v : W} (d : degAt l r S v = 1) (nr : root ≠ some v) :
    ∃ f, Leaf l r root S v f := by
  by_contra! h
  have z : degAt l r S v = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have no : ¬ touches l r f v := fun a => h f ⟨nr,hf,a,d⟩
    unfold touches at no
    push Not at no
    simp [no.1,no.2]
  omega

lemma two_leaves (mem : e ∈ S) (ne : l e ≠ r e) (dl : degAt l r S (l e) = 2)
    (dr : degAt l r S (r e) = 2) (nl : root ≠ some (l e)) (nr : root ≠ some (r e)) :
    ∃ f g, Leaf l r root (S.erase e) (l e) f ∧ Leaf l r root (S.erase e) (r e) g ∧
      ((f = g ∧ ∀ i ∈ (S.erase e).erase f, ¬ touches l r i (r e)) ∨
      (f ≠ g ∧ Leaf l r root ((S.erase e).erase f) (r e) g)) := by
  rw [← deg_erase l r _ mem] at dl dr
  simp [ne,Ne.symm ne] at dl dr
  obtain ⟨f,hf⟩ := unique_remaining dl nl
  obtain ⟨g,hg⟩ := unique_remaining dr nr
  refine ⟨f,g,hf,hg,?_⟩
  by_cases h : f = g
  · subst g; exact .inl ⟨rfl,(leaf_free hg).2⟩
  have miss := (leaf_free hg).2 f (Finset.mem_erase.mpr ⟨h,hf.2.1⟩)
  unfold touches at miss
  push Not at miss
  have eq := deg_erase l r (r e) hf.2.1
  simp [miss.1,miss.2,dr] at eq
  exact .inr ⟨h,nr,Finset.mem_erase.mpr ⟨Ne.symm h,hg.2.1⟩,hg.2.2.1,eq⟩

def Core (l r : E → W) (root : Option W) (S : Finset E) :=
  ∀ e ∈ S, ∀ v, touches l r e v → root ≠ some v → 2 ≤ degAt l r S v

def Ordinary (l r : E → W) (root : Option W) (S : Finset E) (e : E) :=
  e ∈ S ∧ l e ≠ r e ∧ degAt l r S (l e) = 2 ∧ degAt l r S (r e) = 2 ∧
    root ≠ some (l e) ∧ root ≠ some (r e)

theorem orient_pair (o : Ordinary l r root S e) :
    ∃ K L f g, Core l r root K ∧ Leaf l r root (S.erase e) (l e) f ∧
      Leaf l r root (S.erase e) (r e) g ∧
      ((f = g ∧ Pruned l r root (S.erase e) K ((l e,f)::L) ∧
        r e ∉ L.map Prod.fst ∧ ∀ i ∈ K, ¬ touches l r i (r e)) ∨
      (f ≠ g ∧ Pruned l r root (S.erase e) K ((l e,f)::(r e,g)::L))) := by
  obtain ⟨m,n,x,y,u,v⟩ := o
  obtain ⟨f,g,a,b,h⟩ := two_leaves m n x y u v
  rcases h with ⟨eq,free⟩ | ⟨ne,c⟩
  · obtain ⟨K,L,p,k⟩ := prune l r root ((S.erase e).erase f)
    obtain ⟨sub,_,_,_,ok⟩ := prune_order p
    refine ⟨K,L,f,g,k,a,b,.inl ⟨eq,.step a p,?_,fun i hi => free i (sub hi)⟩⟩
    intro mem
    obtain ⟨⟨i,j⟩,hj,eq'⟩ := List.mem_map.mp mem
    change i = r e at eq'
    subst i
    exact free j (ok _ _ hj).1 (ok _ _ hj).2.2.2.1
  · obtain ⟨K,L,p,k⟩ := prune l r root (((S.erase e).erase f).erase g)
    exact ⟨K,L,f,g,k,a,b,.inr ⟨ne,.step a (.step c p)⟩⟩
end Blocks

end
end CoulombR3.Section2.Reduction


