import CoulombR3.Section2.ReducePair
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {W E : Type} [Fintype W] [Fintype E]

def Forced (l r : E → W) (root : Option W) (S : Finset E) (i : ℕ)
    (w : E → ℝ) (a b : ℕ → ℝ) (e : E) (L : List (W × E)) :=
  (e ∈ S ∧ w e ≤ a i) ∨
  ((∀ x ∈ S, a i < w x) ∧ Ordinary l r root S e ∧ w e ≤ b i ∧
    ∃ f g R, Leaf l r root (S.erase e) (l e) f ∧ Leaf l r root (S.erase e) (r e) g ∧
      ((f = g ∧ L = (l e,f)::R ∧ r e ∉ R.map Prod.fst) ∨
       (f ≠ g ∧ L = (l e,f)::(r e,g)::R)))

def Ready (l r : E → W) (root : Option W) (S : Finset E) (i : ℕ)
    (w : E → ℝ) (a b : ℕ → ℝ) :=
  (∀ e ∈ S, a i < w e) ∧ ∀ e, Ordinary l r root S e → b i < w e

inductive Run (l r : E → W) (root : Option W) (w : E → ℝ) (a b : ℕ → ℝ) :
    ℕ → Finset E → List E → List (W × E) → Finset E → Prop
  | done {S i} : Core l r root S → Ready l r root S i w a b → Run l r root w a b i S [] [] S
  | next {S i e J K L D R} : Core l r root S → Forced l r root S i w a b e L →
      Pruned l r root (S.erase e) J L → Run l r root w a b (i+1) J D R K →
      Run l r root w a b i S (e::D) (L++R) K

theorem execute (l r : E → W) (root : Option W) (w : E → ℝ) (a b : ℕ → ℝ)
    (i : ℕ) (S : Finset E) (core : Core l r root S) :
    ∃ D L K, Run l r root w a b i S D L K := by
  by_cases h : ∃ e ∈ S, w e ≤ a i
  · obtain ⟨e,he,u⟩ := h
    obtain ⟨J,L,p,c⟩ := prune l r root (S.erase e)
    have lt := (Finset.card_le_card (prune_order p).1).trans_lt (Finset.card_erase_lt_of_mem he)
    obtain ⟨D,R,K,run⟩ := execute l r root w a b (i+1) J c
    exact ⟨_,_,_,.next core (.inl ⟨he,u⟩) p run⟩
  push Not at h
  by_cases o : ∃ e, Ordinary l r root S e ∧ w e ≤ b i
  · obtain ⟨e,ord,u⟩ := o
    obtain ⟨J,L,f,g,c,x,y,hg⟩ := orient_pair ord
    have choice : ∃ Q, Pruned l r root (S.erase e) J Q ∧ Forced l r root S i w a b e Q := by
      rcases hg with ⟨eq,p,n,_⟩|⟨ne,p⟩
      · exact ⟨_,p,.inr ⟨h,ord,u,f,g,L,x,y,.inl ⟨eq,rfl,n⟩⟩⟩
      · exact ⟨_,p,.inr ⟨h,ord,u,f,g,L,x,y,.inr ⟨ne,rfl⟩⟩⟩
    obtain ⟨Q,p,z⟩ := choice
    have lt := (Finset.card_le_card (prune_order p).1).trans_lt (Finset.card_erase_lt_of_mem ord.1)
    obtain ⟨D,R,K,run⟩ := execute l r root w a b (i+1) J c
    exact ⟨_,_,_,.next core z p run⟩
  push Not at o
  exact ⟨_,_,_,.done core ⟨h,o⟩⟩
termination_by S.card

lemma prune_append {l r : E → W} {root : Option W} {S J K X : Finset E}
    {L R : List (W × E)} (p : Pruned l r root S J L) (sub : X ⊆ J)
    (q : Pruned l r root (J \ X) K R) : Pruned l r root (S \ X) K (L++R) := by
  induction p with
  | stop => simpa using q
  | @step v e S J L h p ih =>
    have xs := sub.trans (prune_order p).1
    have mem := Finset.mem_sdiff.mpr ⟨h.2.1,fun he => Finset.notMem_erase _ _ (xs he)⟩
    apply Pruned.step (v:=v) (e:=e)
    · refine ⟨h.1,mem,h.2.2.1,le_antisymm ?_ (deg_pos mem h.2.2.1)⟩
      exact (Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans h.2.2.2.le
    · rw [show (S \ X).erase e = S.erase e \ X by ext; simp; tauto]
      exact ih sub q

lemma run_spec {l r : E → W} {root : Option W} {w : E → ℝ} {a b : ℕ → ℝ}
    {i : ℕ} {S K : Finset E} {D : List E} {R : List (W × E)}
    (run : Run l r root w a b i S D R K) :
    Core l r root K ∧ Ready l r root K (i+D.length) w a b ∧
    D.Nodup ∧ S.card = D.length + R.length + K.card ∧
    (∀ e ∈ D, e ∈ S) ∧ Pruned l r root (S \ D.toFinset) K R := by
  induction run with
  | done c h => exact ⟨c,by simpa using h,by simp,by simp,by simp,by simpa using Pruned.stop _⟩
  | @next S i e J K L D R c f p run ih =>
    obtain ⟨ck,ready,nd,sz,sub,pr⟩ := ih
    obtain ⟨js,eq,_,_,_⟩ := prune_order p
    have es : e ∈ S := f.elim And.left fun a => a.2.1.1
    have ds : ∀ x ∈ D, x ∈ S.erase e := fun x hx => js (sub x hx)
    refine ⟨ck,by rw [List.length_cons,show i+(D.length+1) = i+1+D.length by omega]; exact ready,
      List.nodup_cons.mpr ⟨fun he => Finset.notMem_erase _ _ (ds e he),nd⟩,?_,?_,?_⟩
    · rw [Finset.card_erase_of_mem es] at eq
      have := Finset.card_pos.mpr ⟨e,es⟩
      rw [List.length_cons,List.length_append]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact es
      exact Finset.mem_of_mem_erase (ds x h)
    · rw [show S \ (e::D).toFinset = S.erase e \ D.toFinset by ext; simp; tauto]
      exact prune_append p (fun x hx => sub x (List.mem_toFinset.mp hx)) pr
end Blocks

end
end CoulombR3.Section2.Reduction

