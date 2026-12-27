import CoulombR3.Section3.CoordinatesStrong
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


variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

open Reduction.Blocks
variable {M : SimpleGraph V} {i j : V} {t u : ℝ}

namespace Layout

def Earlier (L : Layout V) (d : V → ℕ) := ∀ i j, L.parent i = some j → d j < d i

def partRow (L : Layout V) (S : Finset V) : Op (Phases V) :=
  ContinuousLinearMap.pi (fun i => if i ∈ S then (L.row i).comp (put V) else ContinuousLinearMap.proj i)

lemma partRow_val (L : Layout V) (S : Finset V) (x : Phases V) (i : V) :
    L.partRow S x i = if i ∈ S then L.row i (put V x) else x i := by
  unfold partRow
  simp only [ContinuousLinearMap.pi_apply]
  split <;> rfl

def addRow (i : V) : PhasePoint →L[ℝ] Phases V :=
  ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.id ℝ _ else 0

lemma addRow_val (i j : V) (x : PhasePoint) : addRow i x j = if j = i then x else 0 := by
  simp only [addRow,ContinuousLinearMap.pi_apply]
  split <;> rfl

lemma prior_root {i : V} (h : L.parent i = none) (x : Phases V) : L.prior i (put V x) = 0 := by
  unfold prior; rw [h]; rfl

lemma prior_child {i j : V} (h : L.parent i = some j) (x : Phases V) : L.prior i (put V x) = x j := by
  unfold prior; rw [h]; exact put_on j x

theorem Earlier.part {d : V → ℕ} (ord : L.Earlier d) (S : Finset V) :
    (L.partRow S).det = 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · rw [empty,show L.partRow ∅ = ContinuousLinearMap.id ℝ _ by
        apply ContinuousLinearMap.ext; intro x; funext i; simp [partRow_val]]
      exact LinearMap.det_id
    obtain ⟨i,hi,least⟩ := Finset.exists_min_image S d (Finset.ne_empty_iff_nonempty.mp empty)
    let U := -((L.prior i).comp (put V))
    have zero (x) : U (addRow i x) = 0 := by
      change -L.prior i (put V (addRow i x)) = 0
      cases h : L.parent i with
      | none => rw [prior_root h,neg_zero]
      | some j => rw [prior_child h,addRow_val,ite_eq_right (ne_of_apply_ne d (ord i j h).ne),neg_zero]
    have prior_eq (x) : U (L.partRow (S.erase i) x) = -L.prior i (put V x) := by
      change -L.prior i (put V (L.partRow (S.erase i) x)) = _
      cases h : L.parent i with
      | none => rw [prior_root h,prior_root h]
      | some j =>
        have n : j ∉ S := fun a => (ord i j h).not_ge (least j a)
        rw [prior_child h,prior_child h,partRow_val,ite_eq_right (fun m => n (Finset.mem_of_mem_erase m))]
    have eq : L.partRow S =
        (ContinuousLinearMap.id ℝ _ + (addRow i).comp U).comp (L.partRow (S.erase i)) := by
      apply ContinuousLinearMap.ext
      intro x
      funext j
      change L.partRow S x j = L.partRow (S.erase i) x j + addRow i (U (L.partRow (S.erase i) x)) j
      rw [prior_eq,partRow_val,partRow_val,addRow_val]
      by_cases e : j = i
      · subst j
        simp [hi,row,put_on,sub_eq_add_neg]
      simp [e]
    rw [eq,det_comp,shear _ _ zero,one_mul]
    exact ih _ (Finset.erase_ssubset hi)

end Layout

end
end CoulombR3.Section3.Coordinates
