import CoulombR3.Section2.ReduceQuotient
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {W E : Type} [Fintype W] [Fintype E]
def degAt (l r : E → W) (S : Finset E) (v : W) :=
  ∑ e ∈ S, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ)

def touches (l r : E → W) (e : E) (v : W) := l e = v ∨ r e = v

def Leaf (l r : E → W) (root : Option W) (S : Finset E) (v : W) (e : E) :=
  root ≠ some v ∧ e ∈ S ∧ touches l r e v ∧ degAt l r S v = 1

inductive Pruned (l r : E → W) (root : Option W) :
    Finset E → Finset E → List (W × E) → Prop
  | stop (S) : Pruned l r root S S []
  | step {v e S K L} : Leaf l r root S v e → Pruned l r root (S.erase e) K L →
      Pruned l r root S K ((v,e)::L)

variable {l r : E → W} {root : Option W} {S K : Finset E} {e : E} {v : W}

lemma deg_erase (l r : E → W) (v : W) (he : e ∈ S) :
    degAt l r (S.erase e) v + ((if l e = v then 1 else 0) + (if r e = v then 1 else 0)) =
      degAt l r S v := Finset.sum_erase_add _ _ he

lemma deg_pos (he : e ∈ S) (h : touches l r e v) : 1 ≤ degAt l r S v := by
  rw [← deg_erase l r v he]
  unfold touches at h
  rcases h with h|h <;> rw [if_pos h] <;> omega

lemma leaf_free (h : Leaf l r root S v e) :
    l e ≠ r e ∧ ∀ f ∈ S.erase e, ¬ touches l r f v := by
  obtain ⟨_,he,hv,d⟩ := h
  rw [← deg_erase l r v he] at d
  unfold touches at hv
  constructor
  · intro eq
    rw [eq] at d hv
    simp_all
  · intro f hf ht
    have := deg_pos hf ht
    rcases hv with hv|hv <;> rw [if_pos hv] at d <;> omega

theorem prune (l r : E → W) (root : Option W) (S : Finset E) :
    ∃ K L, Pruned l r root S K L ∧ ∀ e ∈ K, ∀ v, touches l r e v → root ≠ some v →
      2 ≤ degAt l r K v := by
  by_cases h : ∃ v e, Leaf l r root S v e
  · obtain ⟨v,e,he⟩ := h
    obtain ⟨K,L,p,c⟩ := prune l r root (S.erase e)
    exact ⟨K,_,.step he p,c⟩
  refine ⟨S,[],.stop _,?_⟩
  intro e he v hv nr
  have := deg_pos he hv
  by_contra! small
  exact h ⟨v,e,nr,he,hv,by omega⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem he.2.1

lemma prune_order {L : List (W × E)} (p : Pruned l r root S K L) :
    K ⊆ S ∧ S.card = K.card + L.length ∧ (L.map Prod.fst).Nodup ∧
    (L.map Prod.snd).Nodup ∧
    (∀ v e, (v,e) ∈ L → e ∈ S ∧ e ∉ K ∧ root ≠ some v ∧ touches l r e v ∧
      ∀ f ∈ K, ¬ touches l r f v) := by
  induction p with
  | stop S => simp
  | @step v e S K L h p ih =>
    obtain ⟨sub,len,nv,ne,ok⟩ := ih
    have he := h.2.1
    have free := (leaf_free h).2
    refine ⟨sub.trans (Finset.erase_subset ..),?_,?_,?_,?_⟩
    · rw [Finset.card_erase_of_mem he] at len
      have := Finset.card_pos.mpr ⟨e,he⟩
      simp; omega
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,nv⟩
      intro a
      obtain ⟨⟨i,f⟩,hf,rfl⟩ := List.mem_map.mp a
      exact free _ (ok _ _ hf).1 (ok _ _ hf).2.2.2.1
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ne⟩
      intro a
      obtain ⟨⟨i,f⟩,hf,rfl⟩ := List.mem_map.mp a
      exact Finset.notMem_erase _ _ (ok _ _ hf).1
    · intro i f hf
      rcases List.mem_cons.mp hf with eq|hf
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨he,fun a => Finset.notMem_erase _ _ (sub a),h.1,h.2.2.1,fun _ a => free _ (sub a)⟩
      exact ⟨Finset.mem_of_mem_erase (ok i f hf).1,(ok i f hf).2⟩
end Blocks

end
end CoulombR3.Section2.Reduction


