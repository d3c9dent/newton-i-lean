import CoulombR3.Section2.ReduceRooted
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) bindingEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}
lemma replay {o : Option M.ConnectedComponent} {w : Sym2 V → ℝ} {a b : ℕ → ℝ}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    {P H} (s : Journal D M o w a b i S L j P H) :
    ∃ R : List (Live D M), L = R.map Subtype.val ∧ R.toFinset ⊆ S ∧
      Pruned left right o (S \ R.toFinset) H P := by
  induction s with
  | @stop i S C Q run =>
    obtain ⟨_,_,nd,_,m,p⟩ := run_spec run
    exact ⟨C,rfl,fun e he => m e (List.mem_toFinset.mp he),p⟩
  | @batch i S C Q K B T L j W H run cl link core ready t atree ch s ih =>
    obtain ⟨R,rfl,sub,pp⟩ := ih
    obtain ⟨_,_,nc,_,m,p⟩ := run_spec run
    have ks := (prune_order p).1
    let Z := (B \ T).toList ++ R
    have zs : Z.toFinset ⊆ K := by
      intro e he
      simp [Z] at he
      rcases he with h|h
      · exact cl.1 h.1
      exact (Finset.mem_sdiff.mp (sub (List.mem_toFinset.mpr h))).1
    have eq : K \ Z.toFinset = T ∪ ((K \ B) \ R.toFinset) := by
      ext e
      have h : e ∈ B → e ∈ K := fun m => cl.1 m
      have g : e ∈ T → e ∈ B := fun m => t m
      have d : e ∈ R → e ∈ K ∧ e ∉ B := fun m =>
        Finset.mem_sdiff.mp (sub (List.mem_toFinset.mpr m))
      simp [Z]
      tauto
    have p' : Pruned left right o (S \ (C ++ Z).toFinset) (K \ Z.toFinset) Q := by
      rw [show S \ (C ++ Z).toFinset = (S \ C.toFinset) \ Z.toFinset by ext; simp; tauto]
      simpa using prune_append p zs (.stop _)

    have rest : Pruned left right o (K \ Z.toFinset) (T ∪ H) W := by
      rw [eq]
      apply prune_union pp
      intro e m v a f b c
      obtain ⟨k,n⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp m).1
      exact n (cl.2 f (t b) v c e k a)
    refine ⟨C++Z,by simp [Z],?_,
      prune_chain p' rest⟩
    intro e he
    rcases List.mem_append.mp (List.mem_toFinset.mp he) with h|h
    · exact m e h
    exact (Finset.mem_sdiff.mp (ks (zs (List.mem_toFinset.mpr h)))).1


variable {o : Option M.ConnectedComponent} {w : Sym2 V → ℝ} {a b : ℕ → ℝ}

def Marked (z : M.ConnectedComponent → V) (S : Finset (Live D M))
    (P : List (M.ConnectedComponent × Live D M)) (H : Finset (Live D M)) :=
  ∀ v ∈ active S, Anchor v P H → M.connectedComponentMk (z v) = v

inductive RootRun (D M : SimpleGraph V) (o : Option M.ConnectedComponent)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ) (z : M.ConnectedComponent → V) :
    ℕ → Finset (Live D M) → List (Live D M) →
      List (M.ConnectedComponent × Live D M) → Finset (Live D M) → Prop
  | done {S i} : Core left right o S → Ready left right o S i (fun e => w e.val) a b →
      RootRun D M o w a b z i S [] [] S
  | next {S i e J K L C R} :
      Core left right o S → Forced left right o S i (fun e => w e.val) a b e L →
      Pruned left right o (S.erase e) J L →
      (Ordinary left right o S e → (∀ f ∈ S, a i < w f.val) →
        ∀ f, Leaf left right o (S.erase e) (left e) f →
          Leaf left right o (S.erase e) (right e) f →
          M.connectedComponentMk (z (right e)) = right e) →
      RootRun D M o w a b z (i+1) J C R K →
      RootRun D M o w a b z i S (e::C) (L++R) K

lemma run_fixed {i S C R} (r : Run left right o (fun e : Live D M => w e.val) a b i S C R K)
    {z : M.ConnectedComponent → V} (marked : Marked z S R K) :
    RootRun D M o w a b z i S C R K := by
  induction r with
  | done c d => exact .done c d
  | @next S i e J K L C R core force p tail ih =>
    have sub := (prune_order p).1
    have activeS (v) (m : v ∈ active J) : v ∈ active S := by
      obtain ⟨f,u,t⟩ := active_iff.mp m
      exact active_iff.mpr ⟨f,Finset.mem_of_mem_erase (sub u),t⟩
    refine .next core force p ?_ (ih ?_)
    · intro ord high f l h
      have off (g) (m : g ∈ S.erase e) (n : g ≠ f) :=
        (leaf_free h).2 g (Finset.mem_erase.mpr ⟨n,m⟩)
      have fst : (left e,f) ∈ L := by
        rcases force with u|⟨_,_,_,g,k,W,u,_,t⟩
        · exact ((high _ u.1).not_ge u.2).elim
        have eq : g = f := Classical.byContradiction fun n =>
          (leaf_free l).2 g (Finset.mem_erase.mpr ⟨n,u.2.1⟩) u.2.2.1
        subst g
        rcases t with ⟨_,rfl,_⟩|⟨_,rfl⟩ <;> exact List.mem_cons_self
      have no : right e ∉ active J := by
        intro m
        obtain ⟨g,u,t⟩ := active_iff.mp m
        exact off g (sub u) (fun eq => ((prune_order p).2.2.2.2 _ _ fst).2.1 (eq ▸ u)) t
      have free : right e ∉ L.map Prod.fst := by
        rcases force with u|⟨_,_,_,g,k,W,u,v,t⟩
        · exact ((high _ u.1).not_ge u.2).elim
        have eq : g = f := Classical.byContradiction fun n =>
          (leaf_free l).2 g (Finset.mem_erase.mpr ⟨n,u.2.1⟩) u.2.2.1
        have eq' : k = f := Classical.byContradiction fun n => off k v.2.1 n v.2.2.1
        rcases t with ⟨_,rfl,n⟩|⟨ne,_⟩
        · simp [n,Ne.symm ord.2.1]
        exact (ne (eq.trans eq'.symm)).elim
      have q := (run_spec tail).2.2.2.2.2
      have post : right e ∉ active (J \ C.toFinset) := by
        intro m
        obtain ⟨g,u,t⟩ := active_iff.mp m
        exact no (active_iff.mpr ⟨g,(Finset.mem_sdiff.mp u).1,t⟩)
      have m : right e ∈ active S := active_iff.mpr ⟨e,ord.1,.inr rfl⟩
      exact marked _ m (by simpa using anchor_after (Pruned.stop (l:=left) (r:=right) (root:=o) S) m free q post)
    · intro v m h
      exact marked v (activeS v m) ⟨by simp [anchor_prefix p m,h.1],h.2⟩
end Blocks
end
end CoulombR3.Section2.Reduction


