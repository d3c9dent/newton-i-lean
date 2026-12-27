import CoulombR3.Section3.VolumeRows
import CoulombR3.Section3.VolumeVariation
import CoulombR3.Section3.RestoreTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

abbrev Times (q : Branch H) := Ed q → ℝ
def label (q : Branch H) (e : Ed q) : Sym2 (Fin n) := embedEdge H e.val
def project (q : Branch H) (t : Pins.Times n) : Times q := t ∘ label q
/-- The entry -2 is strictly below every physical time in this problem.
It is never used as a measurement. -/
def putTimes (q : Branch H) (v : Times q) : Pins.Times n :=
  Function.extend (label q) v (fun _ => -2)

lemma label_injective (q : Branch H) : Injective (label q) :=
  fun _ _ h => Subtype.ext (Sym2.map.injective (f:=fun v : H.verts => v.val)
    Subtype.val_injective h)

variable {v : Times q}

lemma put_eq (v : Times q) (e : Ed q) : putTimes q v (label q e) = v e :=
  (label_injective q).extend_apply _ _ e

lemma put_out (v : Times q) (e : Sym2 (Fin n)) (h : e ∉ Set.range (label q)) :
    putTimes q v e = -2 := Function.extend_apply' _ _ _ h

lemma put_back (f : project q t = v) (j : Sym2 H.verts) (m : j ∈ q.tree.edgeSet) :
    t (embedEdge H j) = putTimes q v (embedEdge H j) :=
  (congrFun f (⟨j,m⟩ : Ed q)).trans (put_eq _ ⟨j,m⟩).symm

lemma on_paths (f : project q t = v) (s : q.order.forest ≤ q.tree) :
    EqOn t (putTimes q v) q.order.paths := by
  rintro j ⟨_,_,_,_,_,_,_,p,l,h,u,rfl⟩
  exact put_back f _ (edgeSet_mono s (p l h u))

lemma through (f : project q t = v) (s : q.order.forest ≤ q.tree)
    (a : Admissible w B U M d A k i t q.order.paths H (labels hn hc)) :
    Extension w B U M d A k i (putTimes q v) q.order.paths H (labels hn hc) := by
  refine ⟨t,a,on_paths f s,?_⟩
  intro j _ h
  by_cases m : j ∈ Set.range (label q)
  · obtain ⟨j,rfl⟩ := m
    exact put_back f _ j.property
  rw [put_out v j m] at h
  norm_num at h

def changeSet (q : Branch H) := q.order.π.omitted.image (embedEdge H)

lemma change_off (f : project q t = v) (s : q.order.forest ≤ q.tree)
    (j) (m : j ∈ H.edgeSet) (h : j ∉ changeSet q) :
    putTimes q v j = t j := by
  induction j using Sym2.inductionOn with
  | _ x y =>
    have ad : H.Adj x y := m
    let a : H.verts := ⟨x,ad.fst_mem⟩
    let z : H.verts := ⟨y,ad.snd_mem⟩
    have r : q.order.forest.Adj a z := by
      change s(a,z) ∈ q.order.forest.edgeSet
      rw [Order.forest,Plan.tree,edgeSet_deleteEdges]
      exact ⟨ad,fun n => h (Finset.mem_image.mpr ⟨s(a,z),n,rfl⟩)⟩
    exact (put_back f s(a,z) (s r)).symm

end
end CoulombR3.Section3.TreeVolume
