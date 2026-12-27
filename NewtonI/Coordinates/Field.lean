import NewtonI.Coordinates.Base
import CoulombR3.Section3.CoordinatesTrip
import NewtonI.Diagonal.Moments

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {x y : State n} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

namespace Twin
variable (T : Twin P Q) {t : Seg (P.commonTime Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

open Exterior
variable {H : Full A.n} {i j : H.verts}

def kE (_T : Twin P Q) := P.diagKernel Q 1
def field : Field (Fin A.n) R3 :=
  fun e => curve T.ha (T.block (ends e).1 (ends e).2)

lemma field_val (i j : Fin A.n) : T.field s(i,j) = curve T.ha (T.block i j) := by
  unfold field
  rcases Sym2.eq_iff.mp (ends_eq s(i,j)) with h|h
  · rw [h.1,h.2]
  rw [h.1,h.2,T.block_symm]

lemma limited : Limited T.kE (P.commonTime Q) := P.diagKernel_limited Q zero_le_one

lemma raw (J : Family (Fin A.n)) : Raw T.kE (P.commonTime Q) J T.field := by
  intro e _
  refine ⟨(cont_curve T.ha _).stronglyMeasurable,?_⟩
  intro v hv
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.field_val,at_curve T.ha _ hv]
    by_cases eq : i = j
    · subst j
      have z : T.block i i ⟨v,hv⟩ = 0 := by simp [block,net,network,bonds]
      simp [z,← ofReal_norm]
    have nd : ¬ s(i,j).IsDiag := by simpa using eq
    rw [kE, Trial.diagKernel,ite_eq_right nd,P.word_eval Q _ _ hv,one_mul,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((T.dominates _ _ eq).2 _)

lemma cross_val (i : H.verts) (x : State A.n) :
    totalField (cross H i) T.field t (pos i x) = T.wall H.verts i t x := by
  have h : cross H i = (outside H.verts).image (fun j => s(i.val,j)) := by
    ext; simp [mem_cross,outside]
  rw [wall_val,totalField,sum_apply,h,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _
    rw [T.field_val,at_curve T.ha _ t.property]
  intro j _ k _ h
  rcases Sym2.eq_iff.mp h with h|h <;> grind

lemma alone (M : SimpleGraph H.verts) (i : H.verts) (h : ∀ j, ¬ M.Adj i j) (x : State A.n) :
    T.ref M t x i = ((x i).2,totalField (cross H i) T.field t (pos i x)) := by
  rw [ref,base_val,T.cross_val,pile_val]
  simp [h]

def out (i : Fin A.n) : State A.n →L[ℝ] PhasePoint := ContinuousLinearMap.proj i

lemma single_step (M : SimpleGraph H.verts) (i : H.verts) (h : ∀ j, ¬ M.Adj i j)
    {u : Trip (P.commonTime Q)} {R : Op PhasePoint} (r : Transfer u (cross H i) T.field R) (x : State A.n) :
    step T.ha (T.ref M) u.dst u.src x i = R (x i) := by
  refine signed_step T.ha (T.ref M) (out i) ?_ (T.raw _).coeff T.limited r x
  intro v hv y
  rw [at_curve T.ha _ hv]
  exact T.alone M i h y
end Twin

namespace Twin
variable (T : Twin P Q) {t : Seg (P.commonTime Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

open Exterior
variable {H : Full A.n} {i j : H.verts}

local instance (priority := high) eqIndex (n : ℕ) : DecidableEq (Fin n) :=
  fun x y => Classical.propDecidable (x = y)

lemma inside (i j : H.verts) : s(i.val,j.val) ∉ cross H i := by
  intro h
  obtain ⟨k,hk,b⟩ := mem_cross.mp h
  have eq : k = j := by rcases Sym2.eq_iff.mp b with h|h <;> grind
  exact hk (eq.symm ▸ j.property)

lemma joint_row (i j : H.verts) (x : State A.n)
    (r : Sym2 (Fin A.n) → R3) (J : Family (Fin A.n))
    (sub : ∀ e ∈ cross H i, e ∈ J) (mem : s(i.val,j.val) ∈ J)
    (row_ok : ∀ e, e ≠ s(i.val,j.val) →
      r e = pairRow i.val j.val H T.field e t (pos i x))
    (inner : r s(i.val,j.val) = T.field s(i.val,j.val) t (CoulombR3.Section2.Particles.diff x i j)) :
    ∑ e ∈ J, r e = T.wall H.verts i t x + T.block i j t (CoulombR3.Section2.Particles.diff x i j) := by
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

lemma joint_total (i j : H.verts) (x : State A.n) :
    totalField (jointSet H i j) (jointField H i j T.field T.field) t (pos i x,pos j x) =
      (T.wall H.verts i t x + T.block i j t (CoulombR3.Section2.Particles.diff x i j),
       T.wall H.verts j t x + T.block j i t (CoulombR3.Section2.Particles.diff x j i)) := by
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

lemma paired {M : SimpleGraph H.verts} (mt : Matching M) (h : M.Adj i j) (x : State A.n) :
    T.ref M t x i = ((x i).2,T.wall H.verts i t x + T.block i j t (CoulombR3.Section2.Particles.diff x i j)) := by
  rw [ref,base_val,pile_val,Finset.sum_eq_single j]
  · rw [ite_eq_left (edges_iff.mpr h)]
  · intro k _ ne
    exact ite_eq_right (fun u => ne (mt _ _ _ (edges_iff.mp u) h))
  simp

def double (i j : Fin A.n) : State A.n →L[ℝ] (R3 × R3) × (R3 × R3) :=
  ((pos i).prod (pos j)).prod ((vel i).prod (vel j))

lemma joint_step {M : SimpleGraph H.verts} (mt : Matching M) (h : M.Adj i j)
    {u : Trip (P.commonTime Q)} {R : Op ((R3 × R3) × (R3 × R3))}
    (r : Transfer u (jointSet H i j) (jointField H i j T.field T.field) R) (x : State A.n) :
    double i j (step T.ha (T.ref M) u.dst u.src x) = R (double i j x) := by
  refine signed_step T.ha (T.ref M) (double i j) ?_
    (joint_coeff (T.raw _) (T.raw _)) T.limited r x
  intro v hv y
  rw [at_curve T.ha _ hv]
  let s : Seg (P.commonTime Q) := ⟨v,hv⟩
  change (((T.ref M s y i).1,(T.ref M s y j).1),((T.ref M s y i).2,(T.ref M s y j).2)) =
    (_,totalField _ _ s (pos i y,pos j y))
  rw [T.joint_total,T.paired mt h,T.paired mt h.symm]
  rfl
end Twin

end
end NewtonI.Coordinates
