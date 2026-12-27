import CoulombR3.Section2.ReduceCut
import CoulombR3.Section2.ReduceExpand
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) schedTraceEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {o : Option M.ConnectedComponent} {w : Sym2 V → ℝ} {a b : ℕ → ℝ}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}

def Paid (o : Option M.ConnectedComponent) (S X : Finset (Live D M)) :=
  ∀ U : Finset (Live D M), X ⊆ U → (liftGraph U).IsAcyclic →
    ∀ c, (∀ v, o = some v → color U v ≠ c) →
    (∀ e : Live D M, meets left right (color U) c e →
      color U (left e) = color U (right e) → e ∈ U) →
    ∀ e ∈ S, meets left right (color U) c e → e ∈ U

theorem trace_forest (am : M.IsAcyclic) (s : Schedule D M o w a b i S L j) :
    ∃ R : List (Live D M), L = R.map Subtype.val ∧ R.Nodup ∧ R.toFinset ⊆ S ∧
      (liftGraph (S \ R.toFinset)).IsAcyclic ∧ Paid o S (S \ R.toFinset) := by
  induction s with
  | @stop i S C Q run =>
    obtain ⟨_,_,nd,_,m,p⟩ := run_spec run
    have base : liftGraph (D:=D) (M:=M) ∅ = M := by
      ext x y
      simp [liftGraph,fromEdgeSet_adj]
    refine ⟨C,rfl,nd,fun e he => m e (List.mem_toFinset.mp he),
      peel_lift p (by rw [base]; exact am),?_⟩
    intro U incl ac c away free
    exact run_cut run (sparse_of_forest ac) (color U) c away (fun e => mono_color e)
      (by simp) free (fun e h n _ => incl (by simp [h,n]))
  | @batch i S C Q K B T L j run cl _ _ _ t atree ch s ih =>
    obtain ⟨R,rfl,nd,sub,ac,paid⟩ := ih
    obtain ⟨_,_,nc,_,m,p⟩ := run_spec run
    have ks := (prune_order p).1
    let Z := (B \ T).toList ++ R
    have zs : Z.toFinset ⊆ K := by
      intro e he
      simp [Z] at he
      rcases he with h|h
      · exact cl.1 h.1
      exact (Finset.mem_sdiff.mp (sub (List.mem_toFinset.mpr h))).1
    have nz : Z.Nodup := by
      refine List.nodup_append.mpr ⟨Finset.nodup_toList _,nd,?_⟩
      intro e h f hf eq
      subst f
      exact (Finset.mem_sdiff.mp (sub (List.mem_toFinset.mpr hf))).2
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1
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
    have tree := freeze cl t (show (K \ B) \ R.toFinset ⊆ K \ B from Finset.sdiff_subset)
      atree ac
    refine ⟨C ++ Z,by simp [Z],List.nodup_append.mpr ⟨nc,nz,?_⟩,?_,
      peel_lift p' (by rw [eq]; exact tree),?_⟩
    · intro e he f hf h
      subst f
      exact (Finset.mem_sdiff.mp (ks (zs (List.mem_toFinset.mpr hf)))).2
        (List.mem_toFinset.mpr he)
    · intro e he
      rcases List.mem_append.mp (List.mem_toFinset.mp he) with h|h
      · exact m e h
      exact (Finset.mem_sdiff.mp (ks (zs (List.mem_toFinset.mpr h)))).1
    intro U incl au c away free
    have rest := (prune_order p').1.trans incl
    rw [eq,Finset.union_subset_iff] at rest
    apply run_cut run (sparse_of_forest au) (color U) c away (fun e => mono_color e) _ free
    · intro e h n k
      have z : e ∉ Z := fun b => k (zs (List.mem_toFinset.mpr b))
      exact incl (by simp [h,n,z])
    · intro e h meet
      by_cases b : e ∈ B
      · exact free e meet (terminal_color rest.1 ch e b)
      exact paid U rest.2 au c away free e (Finset.mem_sdiff.mpr ⟨h,b⟩) meet

def Scheduled (D M : SimpleGraph V) (w : Sym2 V → ℝ) (o : Option V)
    (a b : ℕ → ℝ) (i : ℕ) (L : List (Sym2 V)) :=
  ∃ S P j, Pruned (left (D:=D) (M:=M)) right (o.map M.connectedComponentMk) Finset.univ S P ∧
    Schedule D M (o.map M.connectedComponentMk) w a b i S L j ∧
    ∃ z : V → V, Assignment (D.deleteEdges {e | e ∈ L}) z ∧ ∀ x, o = some x → z x = x

theorem scheduled_forest (c : D.Connected) (sub : M ≤ D) (w : Sym2 V → ℝ)
    (prot : Protected D M w) (o : Option V) (a b : ℕ → ℝ) (i : ℕ) :
    ∃ L, Scheduled D M w o a b i L ∧ L.Nodup ∧ L.length ≤ 2*graphNullity D ∧
      M ≤ D.deleteEdges {e | e ∈ L} ∧ (D.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges D L).IsTree := by
  obtain ⟨S,P,p,core⟩ := prune (left (D:=D) (M:=M)) right (o.map M.connectedComponentMk) Finset.univ
  obtain ⟨L,j,s⟩ := schedule sub w prot _ a b i S core
  obtain ⟨T,_,ac,_⟩ := finish_protected sub w prot S
  obtain ⟨R,rfl,nd,rs,tree,paid⟩ := trace_forest (ac.anti (show M ≤ liftGraph T from le_sup_left)) s
  let U := Finset.univ \ R.toFinset
  have pr : Pruned left right (o.map M.connectedComponentMk) U (S \ R.toFinset) P := by
    simpa [U] using prune_append p rs (.stop _)
  have au := peel_lift pr tree
  have eq := lift_delete sub R
  have ua := au
  unfold U at ua
  rw [eq] at ua
  refine ⟨_,⟨S,P,j,p,s,?_⟩,nd.map Subtype.val_injective,?_,
    (show M ≤ liftGraph U from le_sup_left).trans eq.le,ua,restoreBridges_isTree D c _ ua⟩
  · obtain ⟨z,hz,fix,_⟩ := orient o pr
    exact ⟨fun x => z (M.connectedComponentMk x),⟨fun x => (hz.1 x).mono eq.le,
      fun _ _ r => propagate hz (r.mono eq.ge)⟩,fix⟩
  rw [List.length_map]
  obtain ⟨x⟩ := c.nonempty
  let z := M.connectedComponentMk (o.getD x)
  have base (y) (h : o.map M.connectedComponentMk = some y) : y = z := by
    unfold z
    cases o <;> simp at h ⊢; exact h.symm
  have count : U.card + Fintype.card (liftGraph U).ConnectedComponent = Fintype.card M.ConnectedComponent := by
    simp only [Fintype.card_eq_nat_card]; exact live_count au
  have bound := cut_bound left right (quotient_link c) _ U (sparse_of_forest au)
    (color U) (onto_color U) (fun e => mono_color e) (by
      intro y away free e h
      by_cases m : e ∈ S
      · exact paid U (prune_order pr).1 au y away free e m h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun r => m (rs r)⟩) z base count
  have sz : U.card = Fintype.card (Live D M) - R.length := by
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,List.toFinset_card_of_nodup nd]
  have le : R.length ≤ Fintype.card (Live D M) := by
    rw [← List.toFinset_card_of_nodup nd]; exact Finset.card_le_univ _
  have qr := quotient_rank c sub
  rw [← Fintype.card_eq_nat_card,← Fintype.card_eq_nat_card] at qr
  omega
end Blocks
end
end CoulombR3.Section2.Reduction


