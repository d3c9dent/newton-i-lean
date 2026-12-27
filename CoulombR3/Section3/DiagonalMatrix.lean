import CoulombR3.Section3.DiagonalPicard
import CoulombR3.Section3.DiagonalFlow
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b t : ℝ} {f g F G : ℝ → E}


abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def block (d : ℝ) (A : Op E) : Op (E × E) :=
  (d • ContinuousLinearMap.snd ℝ E E).prod (A.comp (ContinuousLinearMap.fst ℝ E E))

omit [CompleteSpace E] in
lemma block_apply (d : ℝ) (A : Op E) (x : E × E) :
    block d A x = (d • x.2,A x.1) := rfl

omit [CompleteSpace E] in
lemma block_bound (d : ℝ) (A : Op E) : ‖block d A‖ ≤ max |d| ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_right (norm_nonneg _)) ?_
  intro x
  rw [block_apply,Prod.norm_def,norm_smul,Real.norm_eq_abs]
  exact max_le (mul_le_mul (le_max_left ..) (norm_snd_le x) (norm_nonneg _) (by positivity))
    ((A.le_opNorm _).trans (mul_le_mul (le_max_right ..) (norm_fst_le x) (norm_nonneg _) (by positivity)))

def Fundamental (a : ℝ) (A Φ : ℝ → Op E) :=
  Φ 0 = ContinuousLinearMap.id ℝ E ∧ Prim a Φ (fun t => (A t).comp (Φ t))

variable {A Φ Ψ : ℝ → Op E} {K : ℝ}

lemma Fundamental.solution (p : Fundamental a A Φ) (x : E) :
    Prim a (fun u => Φ u x) (fun u => A u (Φ u x)) :=
  p.2.map (ContinuousLinearMap.apply ℝ E x)

lemma Fundamental.unique (h : Driver a A K) (p : Fundamental a A Φ) (q : Fundamental a A Ψ) :
    EqOn Φ Ψ (Icc 0 a) := by
  intro t ht
  ext x
  exact h.unique (p.solution x) (q.solution x) (by rw [p.1,q.1]) ht

variable [FiniteDimensional ℝ E]

theorem Fundamental.det_of_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (p : Fundamental a A Φ) (ha : 0 ≤ a)
    (h : ∀ t, (LinearMap.toMatrix b b (A t).toLinearMap).trace = 0) :
    ∀ t ∈ Icc 0 a, (Φ t).det = 1 := by
  let M := fun t => LinearMap.toMatrix b b (A t).toLinearMap
  let X := fun t => LinearMap.toMatrix b b (Φ t).toLinearMap
  have index (i j : ι) :
      Prim a (fun t => X t i j) (fun t => (M t * X t) i j) := by
    let l := (b.coord i).toContinuousLinearMap
    have k := (p.solution (b j)).map l
    simp only [M,X,← LinearMap.toMatrix_comp b b b,LinearMap.toMatrix_apply]
    exact k
  have base : X 0 = 1 := by
    unfold X
    rw [p.1]
    exact LinearMap.toMatrix_id b
  have u := transfer_det M X h (fun i j => (index i j).int) (fun t ht i j => by
    rw [uIcc_of_le ha] at ht
    rw [← base]
    exact sub_eq_iff_eq_add'.mp ((index i j).eq _ ht))
  intro t ht
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix b]
  exact u t (Icc_subset_uIcc ht)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma block_trace {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (d : ℝ) (M : Op E) :
    (LinearMap.toMatrix (b.prod b) (b.prod b) (block d M).toLinearMap).trace = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  cases i with
  | inl j =>
    rw [Module.Basis.prod_repr_inl]
    simp [block_apply]
  | inr j =>
    rw [Module.Basis.prod_repr_inr]
    simp [block_apply]

theorem block_det {d : ℝ} {Y : ℝ → Op (E × E)} (ha : 0 ≤ a)
    (p : Fundamental a (fun u => block d (A u)) Y) :
    ∀ t ∈ Icc 0 a, (Y t).det = 1 := by
  let b := Module.finBasis ℝ E
  exact p.det_of_trace (b.prod b) ha (fun t => block_trace b d (A t))

end
end CoulombR3.Section3.Diagonal
