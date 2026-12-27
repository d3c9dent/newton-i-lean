import CoulombR3.Section2.ReduceActualChord
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {W E : Type} [Fintype W] [Fintype E] {l r : E → W} {S B : Finset E}

def ClosedPart (l r : E → W) (S B : Finset E) :=
  B ⊆ S ∧ ∀ e ∈ B, ∀ v, touches l r e v → ∀ f ∈ S, touches l r f v → f ∈ B

def EdgeChain (l r : E → W) (S : Finset E) :=
  Relation.ReflTransGen (fun e f => e ∈ S ∧ f ∈ S ∧ ∃ v, touches l r e v ∧ touches l r f v)

lemma split_component (l r : E → W) (h : S.Nonempty) :
    ∃ B, B.Nonempty ∧ ClosedPart l r S B ∧ ClosedPart l r S (S \ B) ∧
      ∃ e ∈ B, ∀ f ∈ B, EdgeChain l r B e f := by
  obtain ⟨e,he⟩ := h
  let B := S.filter (EdgeChain l r S e)
  have start : e ∈ B := Finset.mem_filter.mpr ⟨he,.refl⟩
  have cl : ClosedPart l r S B := by
    refine ⟨Finset.filter_subset ..,?_⟩
    intro x hx v tx y hy ty
    obtain ⟨m,p⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hy,Relation.ReflTransGen.tail p ⟨m,hy,v,tx,ty⟩⟩
  refine ⟨B,⟨_,start⟩,cl,⟨Finset.sdiff_subset,?_⟩,e,start,?_⟩
  · intro x hx v tx y hy ty
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hy,fun a => n (cl.2 y a v ty x m tx)⟩
  intro f hf
  have p := (Finset.mem_filter.mp hf).2
  clear hf
  unfold EdgeChain at p ⊢
  induction p with
  | refl => exact .refl
  | @tail x y p step ih =>
    have u : x ∈ B := Finset.mem_filter.mpr ⟨step.1,p⟩
    exact ih.tail ⟨u,Finset.mem_filter.mpr ⟨step.2.1,p.tail step⟩,step.2.2⟩

lemma same_degree (c : ClosedPart l r S B) {e : E} (m : e ∈ B) {v : W}
    (t : touches l r e v) : degAt l r B v = degAt l r S v := by
  apply Finset.sum_subset c.1
  intro f hf no
  have z : ¬ touches l r f v := fun a => no (c.2 e m v t f hf a)
  unfold touches at z
  push Not at z
  simp [z.1,z.2]

lemma restrict_core {o : Option W} (c : ClosedPart l r S B) (h : Core l r o S) :
    Core l r o B := by
  intro e m v t n
  rw [same_degree c m t]
  exact h e (c.1 m) v t n

variable {D M : SimpleGraph V}
local instance (priority := high) schedEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

inductive Schedule (D M : SimpleGraph V) (o : Option M.ConnectedComponent)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ) :
    ℕ → Finset (Live D M) → List (Sym2 V) → ℕ → Prop
  | stop {i S C Q} : Run left right o (fun e : Live D M => w e.val) a b i S C Q ∅ →
      Schedule D M o w a b i S (C.map Subtype.val) (i+C.length)
  | batch {i S C Q K B T L j} :
      Run left right o (fun e : Live D M => w e.val) a b i S C Q K →
      ClosedPart left right K B → (∃ e ∈ B, ∀ f ∈ B, EdgeChain left right B e f) →
      Core left right o B →
      Ready left right o B (i+C.length) (fun e => w e.val) a b →
      T ⊆ B → (liftGraph T).IsAcyclic → Chords B T w →
      Schedule D M o w a b (i+C.length+1) (K \ B) L j →
      Schedule D M o w a b i S ((C ++ (B \ T).toList).map Subtype.val ++ L) j

theorem schedule (sub : M ≤ D) (w : Sym2 V → ℝ) (prot : Protected D M w)
    (o : Option M.ConnectedComponent) (a b : ℕ → ℝ) (i : ℕ) (S : Finset (Live D M))
    (core : Core left right o S) : ∃ L j, Schedule D M o w a b i S L j := by
  obtain ⟨C,Q,K,h⟩ := execute left right o (fun e => w e.val) a b i S core
  obtain ⟨c,r,_,sz,_⟩ := run_spec h
  rcases K.eq_empty_or_nonempty with k|k
  · subst K
    exact ⟨_,_,.stop h⟩
  obtain ⟨B,ne,u,v,p⟩ := split_component left right k
  have ready : Ready left right o B (i+C.length) (fun e => w e.val) a b := by
    refine ⟨fun e m => r.1 e (u.1 m),?_⟩
    rintro e ⟨m,n,x,y,z⟩
    exact r.2 e ⟨u.1 m,n,(same_degree u m (.inl rfl)).symm.trans x,
      (same_degree u m (.inr rfl)).symm.trans y,z⟩
  obtain ⟨T,t,ac,ch⟩ := finish_protected sub w prot B
  have lt : (K \ B).card < S.card := by
    rw [Finset.card_sdiff_of_subset u.1]
    have := Finset.card_pos.mpr ne
    have := Finset.card_le_card u.1
    omega
  obtain ⟨L,j,s⟩ := schedule sub w prot o a b (i+C.length+1) (K \ B) (restrict_core v c)
  exact ⟨_,_,.batch h u p (restrict_core u c) ready t ac ch s⟩
termination_by S.card
end Blocks
end
end CoulombR3.Section2.Reduction


