import NewtonI.Outside.Trace
import CoulombR3.Section3.ExternalRatio
import CoulombR3.Section2.DominantCap

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Append
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {u v x y : V} {e f : Sym2 V} {n m j R : ℕ}
variable {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ} {M C : ℝ}
variable {D H J : Support V} {F : Finset (Sym2 V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

abbrev Marks (V : Type) (m : ℕ) := ConnStampedSubgraph (⊤ : SimpleGraph V) (Fin m)

def allowed (m : ℕ) (D : Support V) (C : ℝ) : Finset (Marks V m) :=
  Finset.univ.filter fun X => X.1.sub = D ∧ stampVariation X.1 ≤ C

lemma member {X : Marks V m} : X ∈ allowed m D C ↔ X.1.sub = D ∧ stampVariation X.1 ≤ C :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

def extend (hu : u ∈ D.verts) (h : (⊤ : SimpleGraph V).Adj u v)
    (X : ↥(allowed m D C) × Fin m) : Marks V m :=
  ⟨X.1.1.1.addEdge u v h X.2, touch_conn29 X.1.1.1.sub X.1.1.2
    (by rw [(member.mp X.1.2).1]; exact hu) h⟩

lemma inject (hu : u ∈ D.verts) (h : (⊤ : SimpleGraph V).Adj u v)
    (he : s(u,v) ∉ D.edgeSet) : Injective (extend (C:=C) (m:=m) hu h) := by
  rintro ⟨X,i⟩ ⟨Y,k⟩ eq
  have a := (member.mp X.2).1
  have b := (member.mp Y.2).1
  have hs (z) := congrArg (fun Z : Marks V m => Z.1.stamp z) eq
  apply Prod.ext
  · refine Subtype.ext (Subtype.ext (StampedSubgraph.ext (a.trans b.symm) ?_))
    funext z
    by_cases hz : z = s(u,v)
    · subst z
      exact (X.1.1.stamp_eq_none_of_not_mem (by rwa [a])).trans
        (Y.1.1.stamp_eq_none_of_not_mem (by rwa [b])).symm
    · simpa [extend,StampedSubgraph.addEdge,hz] using hs z
  · simpa [extend,StampedSubgraph.addEdge] using hs s(u,v)

def mass (C : ℝ) (wl : Sym2 V → Fin m → ℝ) (D : Support V) :=
  ∑ X ∈ allowed m D C, edgeWeightProd wl X.1

lemma capped : supportSumF M C w wl D = capFactor M w D * mass C wl D := by
  simp only [supportSumF,mass,allowed,Finset.sum_filter]

lemma extend_mass (hw : ∀ e l, 0 ≤ wl e l) (hw' : ∀ e, ∑ l, wl e l = w e)
    (hu : u ∈ D.verts) (h : (⊤ : SimpleGraph V).Adj u v) (he : s(u,v) ∉ D.edgeSet) :
    w s(u,v) * mass C wl D ≤ mass (C+138) wl (D ⊔ (⊤ : SimpleGraph V).subgraphOfAdj h) := by
  have a : w s(u,v) * mass C wl D =
      ∑ X : ↥(allowed m D C) × Fin m, wl s(u,v) X.2 * edgeWeightProd wl X.1.1.1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul,hw',← Finset.mul_sum]
    unfold mass
    rw [← Finset.sum_attach (allowed m D C) (fun X => edgeWeightProd wl X.1)]
    rfl
  rw [a,mass]
  refine Finset.sum_le_sum_of_injOn (extend (C:=C) (m:=m) hu h) (inject hu h he).injOn ?_ ?_ ?_
  · rintro _ hx
    obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := member.mp X.1.2
    exact member.mpr ⟨by simp [extend,StampedSubgraph.addEdge,ha],
      (variation_inc29 X.1.1.1 h (by rwa [ha]) X.2).trans (by gcongr)⟩
  · intro X _
    exact (edgeWeightProd_addEdge wl X.1.1.1 u v h X.2 (by rwa [(member.mp X.1.2).1])).symm.le
  · exact fun _ _ _ => edgeWeightProd_nonneg wl hw _

end
end NewtonI.Append
