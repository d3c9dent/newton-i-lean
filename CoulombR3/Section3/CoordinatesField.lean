import CoulombR3.Section3.CoordinatesTrip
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

def kE := kernels (labels T.size T.l.one) (labels T.size T.r.one)
def field : Field (Fin n) R3 :=
  fun e => curve T.ha (T.block (ends e).1 (ends e).2)

lemma field_val (i j : Fin n) : T.field s(i,j) = curve T.ha (T.block i j) := by
  unfold field
  rcases Sym2.eq_iff.mp (ends_eq s(i,j)) with h|h
  · rw [h.1,h.2]
  rw [h.1,h.2,T.block_symm]

lemma limited : Limited T.kE (duration P Q) := by
  have b (e) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ common P Q, T.K e u ≤ M := by
    obtain ⟨M,h⟩ := isCompact_Icc.bddAbove_image
      (show ContinuousOn (T.K e) (common P Q) from T.copies.cont _ _)
    exact ⟨max 0 M,le_max_left ..,fun u hu => (h (mem_image_of_mem _ hu)).trans (le_max_right ..)⟩
  choose M pos bd using b
  refine ⟨∑ e, M e,Finset.sum_nonneg fun e _ => pos e,?_⟩
  intro e u h
  unfold kE kernels wordKernel
  rw [Set.indicator_of_mem h]
  exact ENNReal.ofReal_le_ofReal ((bd e u h).trans
    (Finset.single_le_sum (f:=M) (fun i _ => pos i) (Finset.mem_univ _)))

lemma raw (J : Family (Fin n)) : Raw T.kE (duration P Q) J T.field := by
  intro e _
  refine ⟨(cont_curve T.ha _).stronglyMeasurable,?_⟩
  intro v hv
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.field_val,at_curve T.ha _ hv]
    by_cases eq : i = j
    · subst j
      have z : T.block i i ⟨v,hv⟩ = 0 := by simp [block,net,bonds]
      simp [z,← ofReal_norm]
    unfold kE kernels wordKernel
    rw [Set.indicator_of_mem hv,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((T.dominates _ _ eq).2 _)

lemma cross_val (i : H.verts) (x : State n) :
    totalField (cross H i) T.field t (pos i x) = T.wall H.verts i t x := by
  have h : cross H i = (outside H.verts).image (fun j => s(i.val,j)) := by
    ext; simp [mem_cross,outside]
  rw [wall_val,totalField,sum_apply,h,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _
    rw [T.field_val,at_curve T.ha _ t.property]
  intro j _ k _ h
  rcases Sym2.eq_iff.mp h with h|h <;> grind

lemma alone (M : SimpleGraph H.verts) (i : H.verts) (h : ∀ j, ¬ M.Adj i j) (x : State n) :
    T.ref M t x i = ((x i).2,totalField (cross H i) T.field t (pos i x)) := by
  rw [ref,base_val,T.cross_val,pile_val]
  simp [h]

def out (i : Fin n) : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj i

lemma single_step (M : SimpleGraph H.verts) (i : H.verts) (h : ∀ j, ¬ M.Adj i j)
    {u : Trip (duration P Q)} {R : Op PhasePoint} (r : Transfer u (cross H i) T.field R) (x : State n) :
    step T.ha (T.ref M) u.dst u.src x i = R (x i) := by
  refine signed_step T.ha (T.ref M) (out i) ?_ (T.raw _).coeff T.limited r x
  intro v hv y
  rw [at_curve T.ha _ hv]
  exact T.alone M i h y
end Twin

end
end CoulombR3.Section3.Coordinates
