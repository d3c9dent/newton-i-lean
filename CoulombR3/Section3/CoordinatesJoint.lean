import CoulombR3.Section3.CoordinatesField
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n} {V : Set (Fin n)}
namespace Twin
variable (T : Twin P Q) {t : Seg (duration P Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

open Exterior
variable {H : Full n} {i j : H.verts}

local instance (priority := high) eqIndex (n : ℕ) : DecidableEq (Fin n) :=
  fun x y => Classical.propDecidable (x = y)

lemma inside (i j : H.verts) : s(i.val,j.val) ∉ cross H i := by
  intro h
  obtain ⟨k,hk,b⟩ := mem_cross.mp h
  have eq : k = j := by rcases Sym2.eq_iff.mp b with h|h <;> grind
  exact hk (eq.symm ▸ j.property)

lemma joint_row (i j : H.verts) (x : State n)
    (r : Sym2 (Fin n) → R3) (J : Family (Fin n))
    (sub : ∀ e ∈ cross H i, e ∈ J) (mem : s(i.val,j.val) ∈ J)
    (row_ok : ∀ e, e ≠ s(i.val,j.val) →
      r e = pairRow i.val j.val H T.field e t (pos i x))
    (inner : r s(i.val,j.val) = T.field s(i.val,j.val) t (diff x i j)) :
    ∑ e ∈ J, r e = T.wall H.verts i t x + T.block i j t (diff x i j) := by
  have h := inside i j
  have eq : ∑ e ∈ insert s(i.val,j.val) (cross H i), r e = ∑ e ∈ J, r e := by
    apply Finset.sum_subset (Finset.insert_subset mem sub)
    intro e he no
    rw [row_ok _ (fun eq => no (eq ▸ Finset.mem_insert_self ..)),pairRow]
    rw [ite_eq_right no]; rfl
  rw [← eq,Finset.sum_insert h,inner,T.field_val,at_curve T.ha _ t.property,add_comm,
    ← T.cross_val,totalField,sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun e he => by
    rw [row_ok e (fun eq => h (eq ▸ he)),pairRow,ite_eq_left (Finset.mem_insert_of_mem he)]

lemma joint_total (i j : H.verts) (x : State n) :
    totalField (jointSet H i j) (jointField H i j T.field T.field) t (pos i x,pos j x) =
      (T.wall H.verts i t x + T.block i j t (diff x i j),
       T.wall H.verts j t x + T.block j i t (diff x j i)) := by
  rw [totalField,sum_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]
    refine T.joint_row i j x _ _ (fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      (Finset.mem_insert_self ..) ?_ ?_
    · intro e ne; simp [jointField,inputL,ne]
    rw [mutual_apply]
    rfl
  rw [Prod.snd_sum]
  refine T.joint_row j i x _ _ (fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    (by rw [Sym2.eq_swap];exact Finset.mem_insert_self ..) ?_ ?_
  · intro e ne
    simp [jointField,inputR,show e ≠ s(i.val,j.val) by rwa [Sym2.eq_swap]]
  rw [show s(j.val,i.val) = s(i.val,j.val) from Sym2.eq_swap,mutual_apply]
  rfl

lemma paired {M : SimpleGraph H.verts} (mt : Matching M) (h : M.Adj i j) (x : State n) :
    T.ref M t x i = ((x i).2,T.wall H.verts i t x + T.block i j t (diff x i j)) := by
  rw [ref,base_val,pile_val,Finset.sum_eq_single j]
  · rw [ite_eq_left (edges_iff.mpr h)]
  · intro k _ ne
    exact ite_eq_right (fun u => ne (mt _ _ _ (edges_iff.mp u) h))
  simp

def double (i j : Fin n) : State n →L[ℝ] (R3 × R3) × (R3 × R3) :=
  ((pos i).prod (pos j)).prod ((vel i).prod (vel j))

lemma joint_step {M : SimpleGraph H.verts} (mt : Matching M) (h : M.Adj i j)
    {u : Trip (duration P Q)} {R : Op ((R3 × R3) × (R3 × R3))}
    (r : Transfer u (jointSet H i j) (jointField H i j T.field T.field) R) (x : State n) :
    double i j (step T.ha (T.ref M) u.dst u.src x) = R (double i j x) := by
  refine signed_step T.ha (T.ref M) (double i j) ?_
    (joint_coeff (T.raw _) (T.raw _)) T.limited r x
  intro v hv y
  rw [at_curve T.ha _ hv]
  let s : Seg (duration P Q) := ⟨v,hv⟩
  change (((T.ref M s y i).1,(T.ref M s y j).1),((T.ref M s y i).2,(T.ref M s y j).2)) =
    (_,totalField _ _ s (pos i y,pos j y))
  rw [T.joint_total,T.paired mt h,T.paired mt h.symm]
  rfl
end Twin

end
end CoulombR3.Section3.Coordinates
