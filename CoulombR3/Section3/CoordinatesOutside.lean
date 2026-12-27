import CoulombR3.Section3.CoordinatesZero
import CoulombR3.Section3.ExternalSolution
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


open Sync Exterior PinMoment
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {D : Path (duration P Q) (Op (State n))} {L : Layout V}
    {i : V} {j : Fin n} {x : R3} {u t r Y : ℝ} {g : Force (duration P Q) V}

def ExternalRows (T : Twin P Q) (V : Set (Fin n)) (D : Path (duration P Q) (Op (State n))) :=
  ∀ s y j, j ∉ V → D s y j = T.whole s y j

lemma ExternalRows.stage (h : ExternalRows T V D) (g : Force (duration P Q) V) (r : ℝ) :
    ExternalRows T V (stage D (boost g) r) := by
  intro s y j n
  change (D s y + r • boost g s y) j = _
  rw [Pi.add_apply,Pi.smul_apply,h s y j n,boost_off _ _ _ n,smul_zero,add_zero]

lemma external_base (T : Twin P Q) (S : Finset (Sym2 V)) : ExternalRows T V (T.base S) :=
  fun _ x _ h => T.base_out _ h x

lemma exterior_zero (hu : L.off (duration P Q) u) (i : V) (x : R3) (h : j ∉ V) :
    L.column T.ha D u i x 0 j = 0 := by
  unfold Layout.column
  have ht : (0:ℝ) ∈ common P Q := ⟨le_rfl,T.ha⟩
  rw [L.green_eq T.ha D _ ht (Ioo_subset_Icc_self hu.1),intervalIntegral.integral_same,add_zero,
    impulse,ite_eq_right hu.1.1.not_ge,add_zero,put_off _ h]

lemma exterior_eq (hu : L.off (duration P Q) u) (i : V) (x : R3) (h : j ∉ V) :
    Prim (duration P Q) (fun v => L.column T.ha D u i x v j)
      (fun v => curve T.ha D v (L.column T.ha D u i x v) j) := by
  let z := L.column T.ha D u i x
  have a : (0:ℝ) ∈ common P Q := ⟨le_rfl,T.ha⟩
  have w t (ht : t ∈ common P Q) := L.part T.ha D u i x a ht
  let f : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj j
  have b := w (duration P Q) ⟨T.ha,le_rfl⟩
  refine ⟨⟨f.integrable_comp b.1,f.integrable_comp b.2⟩,?_⟩
  intro t ht
  change f (z t) - f (z 0) = ∫ v in (0:ℝ)..t, f (curve T.ha D v (z v))
  have no s : f (impulse (fire i x) s u) = 0 := by
    unfold impulse
    split
    · change fire i x j = _
      rw [fire_apply,ite_eq_right (show j ≠ i.val from fun e => h (e.symm ▸ i.property))]; rfl
    exact map_zero _
  rw [← map_sub,L.law T.ha D (Ioo_subset_Icc_self hu.1) i x a ht,map_add,map_sub,no,no,sub_zero,
    zero_add,f.intervalIntegral_comp_comm (w _ ht)]

def branch (T : Twin P Q) : MatrixField (Fin n) R3 :=
  fun i j v b => if b then -T.field s(i,j) v else T.field s(i,j) v

lemma branch_dom (T : Twin P Q) : dominated T.kE (duration P Q) (branch T) := by
  intro i j _ v hv b
  have e := (T.raw {s(i,j)} _ (Finset.mem_singleton_self _)).2 _ hv
  cases b <;> simpa [branch,← ofReal_norm] using e

lemma branch_val (T : Twin P Q) (j : Fin n) (v : ℝ) (z : State n) :
    vel j (curve T.ha T.whole v z) =
      ∑ l, if j = l then 0 else branch T j l v false (pos j z) + branch T j l v true (pos l z) := by
  change (T.whole (projIcc 0 (duration P Q) T.ha v) z j).2 = _
  simp only [T.whole_val]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : j = l
  · subst l; simp [diff]
  simp only [h,↓reduceIte,branch,Bool.false_eq_true,neg_apply,T.field_val]
  change T.block j l _ (pos j z - pos l z) = _
  rw [map_sub,sub_eq_add_neg]
  rfl

end
end CoulombR3.Section3.Coordinates
