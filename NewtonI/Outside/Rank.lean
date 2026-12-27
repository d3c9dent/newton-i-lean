import NewtonI.Outside.Letters

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

open Words
variable {B Reg : Set (Sym2 V)} {W : FullWalk V n} {E : Edges V l}
variable {r : Rules V} {R M : ℕ} {H : (⊤ : SimpleGraph V).Subgraph}

variable {F : Finset (Sym2 V)}

lemma marked_count (hc : H.Connected)
    (hb : ∀ e ∈ H.edgeSet, e ∈ B → ¬ e.IsDiag → e ∈ F) :
    (H.edgeSet ∩ B).ncard ≤ CoulombR3.Section3.exteriorRank F H := by
  have hi := hc.coe.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at hi
  have he := Set.ncard_le_ncard (show H.edgeSet ∩ B ⊆ H.edgeSet ∩ (F : Set _) from
      fun _ he => ⟨he.1, hb _ he.1 he.2
        ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (H.edgeSet_subset he.1))⟩)
    (Set.toFinite _)
  unfold CoulombR3.Section3.exteriorRank
  omega

lemma total_size (hc : H.Connected)
    (hb : ∀ e ∈ H.edgeSet, e ∈ B → ¬ e.IsDiag → e ∈ F) :
    H.edgeSet.ncard ≤ (realPart H B).edgeSet.ncard + CoulombR3.Section3.exteriorRank F H := by
  have he : (realPart H B).edgeSet = H.edgeSet \ B := by ext; exact real_edge
  rw [he]
  have hi : H.edgeSet ⊆ (H.edgeSet \ B) ∪ (H.edgeSet ∩ B) := by grind
  exact ((Set.ncard_le_ncard hi (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
    (Nat.add_le_add_left (marked_count hc hb) _)

lemma rank_bound (W : FullWalk V n)
    (hb : ∀ e ∈ W.support.edgeSet, e ∈ B → ¬ e.IsDiag → e ∈ F)
    (h : 0 < n) (he : CoulombR3.Section3.exteriorRank F W.support ≤ R) :
    (Route.distinct W).card + 1 ≤ (Set.toFinite W.support.verts).toFinset.card + R ∧
    ((Route.distinct W).filter fun e => e ∈ B).card ≤ R := by
  rw [Route.distinct_eq]
  have eq : ((Set.toFinite W.support.edgeSet).toFinset.filter fun e => e ∈ B) =
      (Set.toFinite (W.support.edgeSet ∩ B)).toFinset := by ext; simp
  rw [eq,← Set.ncard_eq_toFinset_card,← Set.ncard_eq_toFinset_card,← Set.ncard_eq_toFinset_card]
  exact ⟨by unfold CoulombR3.Section3.exteriorRank at he; omega,(marked_count (W.support_connected h) hb).trans he⟩

lemma Trace.shape (h : Trace B E W) (hp : 0 < n)
    (hd : Disjoint B Reg) (ha : Route.entering (backwards W) Reg B)
    (hm : IsMatching Route.meet (W.support.edgeSet \ Reg))
    (hb : ∀ e ∈ W.support.edgeSet, e ∈ B → ¬ e.IsDiag → e ∈ F)
    (he : CoulombR3.Section3.exteriorRank F W.support ≤ R)
    (hh : count Reg E ≤ M) :
    Route.Bounded (backwards W) Reg B R M := by
  have hb' : ∀ e ∈ (backwards W).support.edgeSet, e ∈ B → ¬ e.IsDiag → e ∈ F := by
    simpa [backwards_support] using hb
  have hu := rank_bound (R:=R) (backwards W) hb' hp (by rwa [backwards_support])
  exact ⟨hp,hd,ha,by rwa [backwards_support],hu.1,hu.2,(h.repeat_eq hd).trans_le hh⟩

lemma binary_count (h : Route.Bounded (backwards W) Reg B R M) :
    (Route.visits W B).card ≤ 2*R+M := by
  have he : (Route.visits W B).card = (Route.visits (backwards W) B).card := by
    simp only [Route.visits,Finset.card_eq_sum_ones,Finset.sum_filter]
    symm
    exact Fintype.sum_equiv (Fin.revPerm (n:=n)) _ _ (fun _ => rfl)
  exact he.trans_le (Route.visit_bound _ _ _ h.disjoint h.arrival h.rank h.binary h.extras)

end
end NewtonI.Outside
