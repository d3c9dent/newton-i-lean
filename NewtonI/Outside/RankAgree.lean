import NewtonI.Append.Relative
import CoulombR3.Section3.ExternalBounds

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 400000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
variable {V : Type} [Fintype V]
variable {F F' : Finset (Sym2 V)} {H D : Support V}
local notation "rk" => CoulombR3.Section3.exteriorRank

/-- Edges of an exterior support miss `H`, so membership in `F` is membership
in `F \ E(H)`. -/
lemma marked_inter_eq_of_sdiff
    (hF : F \ H.edgeSet.toFinset = F' \ H.edgeSet.toFinset)
    (hd : Disjoint H.edgeSet D.edgeSet) :
    D.edgeSet ∩ (F : Set (Sym2 V)) = D.edgeSet ∩ (F' : Set (Sym2 V)) := by
  ext e
  constructor
  · intro ⟨he, hf⟩
    refine ⟨he, ?_⟩
    have hnot : e ∉ H.edgeSet := Set.disjoint_left.mp hd.symm he
    have : e ∈ F \ H.edgeSet.toFinset :=
      Finset.mem_sdiff.mpr ⟨hf, mt Set.mem_toFinset.mp hnot⟩
    exact (Finset.mem_sdiff.mp (hF ▸ this)).1
  · intro ⟨he, hf⟩
    refine ⟨he, ?_⟩
    have hnot : e ∉ H.edgeSet := Set.disjoint_left.mp hd.symm he
    have : e ∈ F' \ H.edgeSet.toFinset :=
      Finset.mem_sdiff.mpr ⟨hf, mt Set.mem_toFinset.mp hnot⟩
    exact (Finset.mem_sdiff.mp (hF.symm ▸ this)).1

lemma distinguished_eq_of_sdiff
    (hF : F \ H.edgeSet.toFinset = F' \ H.edgeSet.toFinset)
    (hd : Disjoint H.edgeSet D.edgeSet) :
    (D.edgeSet ∩ (F : Set (Sym2 V))).ncard =
      (D.edgeSet ∩ (F' : Set (Sym2 V))).ncard := by
  rw [marked_inter_eq_of_sdiff hF hd]

lemma exteriorRank_eq_of_agree
    (hF : ∀ e, e ∉ H.edgeSet → (e ∈ F ↔ e ∈ F'))
    (hd : Disjoint H.edgeSet D.edgeSet) :
    rk F D = rk F' D := by
  have hinter : D.edgeSet ∩ (F : Set (Sym2 V)) = D.edgeSet ∩ (F' : Set (Sym2 V)) := by
    ext e
    constructor
    · intro ⟨he, hf⟩
      exact ⟨he, (hF e (Set.disjoint_left.mp hd.symm he)).1 hf⟩
    · intro ⟨he, hf⟩
      exact ⟨he, (hF e (Set.disjoint_left.mp hd.symm he)).2 hf⟩
  unfold CoulombR3.Section3.exteriorRank
  rw [hinter]

lemma extra_eq_of_agree
    (hF : ∀ e, e ∉ H.edgeSet → (e ∈ F ↔ e ∈ F'))
    (hd : Disjoint H.edgeSet D.edgeSet) :
    Append.extra F H D = Append.extra F' H D := by
  unfold Append.extra
  rw [exteriorRank_eq_of_agree hF hd]

lemma exteriorRank_eq_of_sdiff
    (hF : F \ H.edgeSet.toFinset = F' \ H.edgeSet.toFinset)
    (hd : Disjoint H.edgeSet D.edgeSet) :
    rk F D = rk F' D := by
  unfold CoulombR3.Section3.exteriorRank
  rw [marked_inter_eq_of_sdiff hF hd]

lemma extra_eq_of_sdiff
    (hF : F \ H.edgeSet.toFinset = F' \ H.edgeSet.toFinset)
    (hd : Disjoint H.edgeSet D.edgeSet) :
    Append.extra F H D = Append.extra F' H D := by
  unfold Append.extra
  rw [exteriorRank_eq_of_sdiff hF hd]

lemma extra_union (hc : H.Connected) (dc : D.Connected)
    (hd : Disjoint H.edgeSet D.edgeSet)
    (meet : (H.verts ∩ D.verts).Nonempty) :
    rk F (H ⊔ D) = rk F H + Append.extra F H D := by
  rw [exterior_rank_union F H D hc dc hd meet]
  rfl

lemma extra_union_of_sdiff
    (hF : F \ H.edgeSet.toFinset = F' \ H.edgeSet.toFinset)
    (hc : H.Connected) (dc : D.Connected)
    (hd : Disjoint H.edgeSet D.edgeSet)
    (meet : (H.verts ∩ D.verts).Nonempty) :
    rk F (H ⊔ D) = rk F H + Append.extra F H D ∧
      rk F' (H ⊔ D) = rk F' H + Append.extra F H D := by
  refine ⟨extra_union hc dc hd meet, ?_⟩
  rw [extra_union (F := F') hc dc hd meet, extra_eq_of_sdiff hF hd]

end
end NewtonI.Outside
