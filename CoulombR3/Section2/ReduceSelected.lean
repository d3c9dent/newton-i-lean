import CoulombR3.Section2.ReduceSparse
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) selectedEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)
def Output (D M : SimpleGraph V) (w : Sym2 V → ℝ) (o : Option V) (a b : ℕ → ℝ)
    (i : ℕ) (L : List (Sym2 V)) :=
  ∃ S P C Q K T, Pruned (left (M:=M) (D:=D)) right (o.map M.connectedComponentMk) Finset.univ S P ∧
    Run left right (o.map M.connectedComponentMk) (fun e : Live D M => w e.val) a b i S C Q K ∧
    T ⊆ K ∧ Chords K T w ∧ L = (C ++ (K \ T).toList).map Subtype.val ∧
    let U := D.deleteEdges {e | e ∈ L}
    ∃ z, Rooted (Finset.univ \ (C ++ (K \ T).toList).toFinset) z ∧
      (∀ x, o = some x → z (M.connectedComponentMk x) = x) ∧
      (∀ v e, (v,e) ∈ P++Q → Enters (Finset.univ \ (C ++ (K \ T).toList).toFinset) z v e) ∧
      (∀ x, U.Reachable x (z (M.connectedComponentMk x))) ∧
      (∀ x y, U.Reachable x y → z (M.connectedComponentMk x) = z (M.connectedComponentMk y))

theorem construct (c : D.Connected) (sub : M ≤ D) (w : Sym2 V → ℝ) (peak : Peak D M w)
    (o : Option V) (a b : ℕ → ℝ) (i : ℕ) :
    ∃ L, Output D M w o a b i L ∧ L.Nodup ∧ L.length ≤ 2*graphNullity D ∧
      M ≤ D.deleteEdges {e | e ∈ L} ∧ (D.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges D L).IsTree := by
  obtain ⟨S,P,C,Q,K,T,p,run,tk,ch,nd,m,ac,pr,t⟩ := forest c sub w peak
    (o.map M.connectedComponentMk) a b i
  let R := C ++ (K \ T).toList
  have eq := lift_delete sub R
  have h := total_bound c sub run tk ch nd (by rw [eq]; exact ac)
  refine ⟨R.map Subtype.val,⟨S,P,C,Q,K,T,p,run,tk,ch,rfl,?_⟩,
    nd.map Subtype.val_injective,by rw [List.length_map]; exact h,m,ac,t⟩
  obtain ⟨z,hz,hx,hv⟩ := orient o pr
  refine ⟨z,hz,hx,hv,?_,?_⟩
  · intro x; exact (hz.1 x).mono eq.le
  · intro x y r; exact propagate hz (r.mono eq.ge)

theorem selected {m : ℕ} (H : ConnStampedSubgraph G (Fin m)) {g : ℕ}
    (F : Finset (Sym2 V)) (rank : stampedRank F H.1 < g)
    (M : SimpleGraph H.1.sub.verts) (sub : M ≤ H.1.sub.coe) (matchM : Matching M)
    (w : Sym2 V → ℝ) (peak : Peak H.1.sub.coe M (fun e => w (Sym2.map Subtype.val e)))
    (o : Option H.1.sub.verts) (a b : ℕ → ℝ) (i : ℕ) :
    let D := H.1.sub.coe
    Linked (left (M:=M) (D:=D)) right ∧ (∀ e : Live D M, left e ≠ right e) ∧
    ∃ L, Output D M (fun e => w (Sym2.map Subtype.val e)) o a b i L ∧ L.Nodup ∧
      L.length < 2*g ∧ M ≤ D.deleteEdges {e | e ∈ L} ∧
      (D.deleteEdges {e | e ∈ L}).IsAcyclic ∧ (restoreBridges D L).IsTree := by
  intro D
  have c : D.Connected := (show H.1.sub.Connected from H.2).coe
  obtain ⟨L,r,n,u,x,y,z⟩ := construct c sub _ peak o a b i
  refine ⟨quotient_link c,loop_free matchM,L,r,n,?_,x,y,z⟩
  have h : graphNullity D ≤ stampedRank F H.1 := by
    unfold graphNullity
    rw [card_connectedComponent_eq_one_iff.mpr c]
    unfold D stampedRank edgeCount vertexCount
    rw [coe_edgeSet_ncard,Nat.card_coe_set_eq]; omega
  omega
end Blocks

end
end CoulombR3.Section2.Reduction

