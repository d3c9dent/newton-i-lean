import CoulombR3.Section3.DiagonalStays
open MeasureTheory Set Matrix
open scoped Interval Classical
namespace CoulombR3.Section3.Diagonal
variable {n : Type} [Fintype n] [DecidableEq n] {a b : ℝ}

lemma det_ac (X : ℝ → Matrix n n ℝ)
    (h : ∀ i j, AbsolutelyContinuousOnInterval (fun t => X t i j) a b) :
    AbsolutelyContinuousOnInterval (fun t => (X t).det) a b := by
  simp_rw [Matrix.det_apply']
  generalize (Finset.univ : Finset (Equiv.Perm n)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert σ s hs ih =>
    simp only [Finset.sum_insert hs]
    refine AbsolutelyContinuousOnInterval.add ?_ ih
    apply AbsolutelyContinuousOnInterval.const_mul
    have aux (u : Finset n) : AbsolutelyContinuousOnInterval (fun t => ∏ i ∈ u, X t (σ i) i) a b := by
      induction u using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
      | @insert i u hi hu =>
        simp only [Finset.prod_insert hi]
        exact (h _ _).mul hu
    exact aux _

lemma det_deriv (X : ℝ → Matrix n n ℝ) (A : Matrix n n ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun u => X u i j) ((A * X t) i j) t) :
    HasDerivAt (fun u => (X u).det) (A.trace * (X t).det) t := by
  have e : A.trace * (X t).det = ∑ i, ((X t).updateRow i ((A * X t) i)).det := by
    rw [trace,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have f : (A * X t) i = ∑ k, A i k • X t k := by
      ext j
      simp [Matrix.mul_apply,Finset.sum_apply]
    rw [f,Matrix.det_updateRow_sum]
    rfl
  have d (M : Matrix n n ℝ) : M.det = _ := (Matrix.det_transpose M).symm.trans (Matrix.det_apply' _)
  rw [e]
  simp_rw [d,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  rw [← Finset.mul_sum]
  apply HasDerivAt.const_mul
  have p := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i u => X u i (σ i)) (f' := fun i => (A * X t) i (σ i)) (fun i _ => h i (σ i))
  convert p using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),smul_eq_mul]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp [Matrix.updateRow_apply,(Finset.mem_erase.mp hj).1]
  · simp [Matrix.updateRow_apply]


theorem transfer_det (A X : ℝ → Matrix n n ℝ)
    (zero : ∀ t, (A t).trace = 0)
    (integrable : ∀ i j, IntervalIntegrable (fun t => (A t * X t) i j) volume a b)
    (eqn : ∀ t ∈ uIcc a b, ∀ i j, X t i j = (1 : Matrix n n ℝ) i j +
      ∫ u in a..t, (A u * X u) i j) : ∀ t ∈ uIcc a b, (X t).det = 1 := by
  let Y := fun t => Matrix.of (fun i j => (1 : Matrix n n ℝ) i j +
      ∫ u in a..t, (A u * X u) i j)
  have eq (t) (ht : t ∈ uIcc a b) : X t = Y t := by ext i j; exact eqn t ht i j
  have ac := det_ac (a := a) (b := b) Y (fun i j =>
    (LipschitzWith.const ((1 : Matrix n n ℝ) i j)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((integrable i j).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc))
  have ae : ∀ᵐ t, ∀ i j, t ∈ uIcc a b → HasDerivAt (fun u => Y u i j) ((A t * X t) i j) t := by
    simp only [ae_all_iff]
    intro i j
    filter_upwards [(integrable i j).ae_hasDerivAt_integral] with t ht h
    exact (ht h a left_mem_uIcc).const_add _
  have dz : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun u => (Y u).det) 0 t := by
    filter_upwards [ae] with t ht h
    have r := det_deriv Y (A t) t (fun i j => by rw [← eq t h]; exact ht i j h)
    simpa [zero] using r
  obtain ⟨C,hC⟩ := ac.const_of_ae_hasDerivAt_zero dz
  have ya : Y a = 1 := by ext; simp [Y]
  intro t ht
  rw [eq t ht,hC t ht,← hC a left_mem_uIcc,ya,Matrix.det_one]

theorem phase_det (A : ℝ → Matrix n n ℝ) (sign : ℝ → ℝ)
    (X : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (integrable : ∀ i j, IntervalIntegrable
      (fun t => ((sign t • phaseTransferBlock (A t)) * X t) i j) volume a b)
    (eqn : ∀ t ∈ uIcc a b, ∀ i j, X t i j = (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) i j +
      ∫ u in a..t, ((sign u • phaseTransferBlock (A u)) * X u) i j) :
    ∀ t ∈ uIcc a b, (X t).det = 1 :=
  transfer_det (fun t => sign t • phaseTransferBlock (A t)) X
    (fun t => by rw [Matrix.trace_smul,phaseTransferBlock_trace_zero,smul_zero]) integrable eqn
end CoulombR3.Section3.Diagonal

