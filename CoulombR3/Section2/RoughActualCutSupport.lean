import CoulombR3.Section2.RoughPackedGroups

open Set SimpleGraph

namespace CoulombR3.Section2
open CoulombR3.Section1
open RoughGoodCutData

namespace RoughCutLayout

variable {V : Type*} [Fintype V] [DecidableEq V] {Rest : Type*} [Fintype Rest] {n : ℕ}
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
variable (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

theorem second_child_retained (i j : Fin (n+1)) :
    L.index (.inl (.inr i)) ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second := by
  rintro ⟨k,_,hk,he⟩
  by_cases hji : j = i
  · subst j
    have hd := congrArg (U.dist root) (he.trans (L.second_eq i))
    change U.dist root ((L.cut i).segment.walk.getVert k) =
      U.dist root ((L.cut i).segment.walk.getVert ((L.cut i).second.val + 1)) at hd
    rw [(L.cut i).segment.walk_root_depth (by have := (L.cut i).second.isLt; omega),
      (L.cut i).segment.walk_root_depth (by have := (L.cut i).second.isLt; omega)] at hd
    omega
  · have hw : L.index (.inl (.inr i)) ∈ (L.cut i).segment.walk.support := by
      rw [L.second_eq]
      exact (L.cut i).segment.child_mem _
    exact (Finset.disjoint_left.mp (L.disjoint j i hji))
      (List.mem_toFinset.mpr (he ▸ (L.cut j).segment.walk.getVert_mem_support k))
      (List.mem_toFinset.mpr hw)

private theorem image_congr {C D : RoughActualCut B a b} (hCD : C = D)
    {t t' : Icc a b} (ht : t = t') {v v' : PhasePoint} (hv : v = v') :
    C.cut t.property v = D.cut t'.property v' := by subst D t' v'; rfl

set_option maxHeartbeats 1200000 in
/-- The new root phase used in the actual good/bad test already
satisfies the original child's physical time-zero support bound. -/
theorem originalCut_image (s : RoughArrayState n (Rest → RoughPin)) (i : Fin (n+1)) :
    let t := projIcc a b (h0.1.trans h0.2) (s.1 i).2.2.1
    (L.originalCut B g h0 z s i).cut t.property (s.1 i).1 =
      L.vertexPhase B g h0 z ∅ s (L.index (.inl (.inr i))) := by
  intro t
  let ps := L.prefixState B g h0 z s i.val
  let p := split i ps
  let D := L.stage B g h0 z i
  have hc : D.actual B p.2 = L.originalCut B g h0 z s i := L.prefixState_actual B g h0 z s i
  have hi : ps.1 i = s.1 i := L.prefixState_cell B g h0 z s i i.val le_rfl
  have ht : D.t₂ p.2 = t := congrArg (fun c : RoughCutCell =>
    projIcc a b (h0.1.trans h0.2) c.2.2.1) hi
  have hv : p.1 = (s.1 i).1 := congrArg Prod.fst hi
  have hEq : D.image B p = (L.originalCut B g h0 z s i).cut t.property (s.1 i).1 :=
    image_congr B hc ht hv
  rw [← hEq]
  exact (L.stage_image_eq B g h0 z i ps).trans
    (L.prefixState_retains B g h0 z s _ (L.second_child_retained i) i.val i.isLt.le)

/-- The support premise of the packed bound follows from the raw
pin bounds and the time-zero phase bound on the retained child. -/
theorem cut_support_of_original {R : ℝ} {Q : Set PhasePoint} (p : V → RoughPin)
    (i : Fin (n+1))
    (ht : (p (L.index (.inl (.inr i)))).1 ∈ Icc a b)
    (hu : ‖(p (L.index (.inl (.inl i)))).2.2‖ ≤ R)
    (hQ : L.vertexPhase B g h0 z ∅ (roughReadPinPairs L.index p)
      (L.index (.inl (.inr i))) ∈ Q) :
    let s := roughReadRawPairs L.index p
    (s.1 i).2.1 ∈ Icc a b ∧ ‖(s.1 i).1.2.2‖ ≤ R ∧
      (L.originalCut B g h0 z (cells s) i).cut
        (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1).property
        ((s.1 i).1.2.2,(s.1 i).2.2.2) ∈ Q := by
  intro s
  refine ⟨ht,hu,?_⟩
  have he := L.originalCut_image B g h0 z (cells s) i
  change (L.originalCut B g h0 z (cells s) i).cut
    (projIcc a b (h0.1.trans h0.2) ((cells s).1 i).2.2.1).property
    ((cells s).1 i).1 ∈ Q
  rw [he]
  exact hQ

end RoughCutLayout
end CoulombR3.Section2
