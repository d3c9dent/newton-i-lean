import NewtonI.Laws.Markov

/-! Disjoint blocks of k labels under a product law and under an
exchangeable law. The last incomplete block is unused. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal
namespace NewtonI.Blocks
noncomputable section
set_option maxHeartbeats 700000
variable {X : Type*} {n m k : ℕ}

def embedding (h : m*k ≤ n) : Fin m × Fin k ↪ Fin n :=
  ⟨fun p => (finProdFinEquiv p).castLE h,(Fin.castLE_injective h).comp finProdFinEquiv.injective⟩

def block (h : m*k ≤ n) (x : Fin n → X) (j : Fin m) (i : Fin k) :=
  x (embedding h (j,i))

def first (h : k ≤ n) (x : Fin n → X) (i : Fin k) := x (i.castLE h)

theorem perm_block (h : m*k ≤ n) (hk : k ≤ n) (j : Fin m) :
    ∃ σ : Perm n, ∀ (x : Fin n → X), first hk (permute σ x) = block h x j := by
  let i₀ : Fin m := ⟨0,j.pos⟩
  let π : Equiv.Perm (Fin m × Fin k) := Equiv.prodCongr (Equiv.swap i₀ j) (Equiv.refl (Fin k))
  refine ⟨π.viaFintypeEmbedding (embedding h),?_⟩
  intro x
  funext i
  have he : i.castLE hk = embedding h (i₀,i) := by
    apply Fin.ext
    change i.val = i.val + k * 0
    simp
  unfold first permute block
  rw [he,Equiv.Perm.viaFintypeEmbedding_apply_image]
  simp [π]

variable [MeasurableSpace X]

lemma first_measurable (h : k ≤ n) : Measurable (first (X:=X) h) :=
  Measurable.of_eval (fun i => measurable_pi_apply (i.castLE h))

lemma block_measurable (h : m*k ≤ n) (j : Fin m) :
    Measurable (fun x : Fin n → X => block h x j) :=
  Measurable.of_eval (fun i => measurable_pi_apply (embedding h (j,i)))

theorem exchange {P : Measure (Fin n → X)}
    (he : ∀ σ : Perm n, MeasurePreserving (permute σ) P P)
    (h : m*k ≤ n) (hk : k ≤ n) (j : Fin m) {A : Set (Fin k → X)} (ha : MeasurableSet A) :
    P.real {x | block h x j ∈ A} = P.real (first hk ⁻¹' A) := by
  obtain ⟨σ,hσ⟩ := perm_block (X:=X) h hk j
  have heq : {x | block h x j ∈ A} = permute σ ⁻¹' (first hk ⁻¹' A) := by
    ext x
    simp only [mem_preimage,mem_ofPred_eq,hσ]
  rw [heq,measureReal_def,measureReal_def,
    (he σ).measure_preimage ((first_measurable hk) ha).nullMeasurableSet]

theorem curry_preserves (R : Measure X) [IsProbabilityMeasure R] (m k : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin k) X)
      (Measure.pi (fun _ : Fin m × Fin k => R)) (product (product R k) m) := by
  let e := MeasurableEquiv.curry (Fin m) (Fin k) X
  suffices he : MeasurePreserving e.symm (product (product R k) m)
      (Measure.pi (fun _ : Fin m × Fin k => R)) from he.symm e.symm
  refine ⟨e.symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have he : e.symm ⁻¹' (univ.pi s) =
      univ.pi (fun j => univ.pi (fun i => s (j,i))) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,Prod.forall]
    rfl
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs),he,
    product,Measure.pi_pi,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact Measure.pi_pi (fun _ : Fin k => R) (fun i => s (j,i))

theorem independent_blocks (R : Measure X) [IsProbabilityMeasure R] (h : m*k ≤ n) :
    MeasurePreserving (block h) (product R n) (product (product R k) m) := by
  have hflat : MeasurePreserving (fun x p => x (embedding h p)) (product R n)
      (Measure.pi (fun _ : Fin m × Fin k => R)) := by
    refine ⟨Measurable.of_eval (fun p => measurable_pi_apply (embedding h p)),?_⟩
    have hi := iIndepFun.precomp (embedding h).injective (product_indep R n)
    apply ((iIndepFun_iff_map_fun_eq_pi_map (fun p =>
      (measurable_pi_apply (embedding h p)).aemeasurable)).mp hi).trans
    congr 1
    funext p
    exact (product_eval R (embedding h p)).map_eq
  exact (curry_preserves R m k).comp hflat

lemma count (hk : 1 ≤ k) (hkn : k ≤ n) : (n:ℝ) ≤ 2 * (k:ℝ) * (n/k:ℕ) := by
  have h1 : 1 ≤ n / k := Nat.div_pos hkn hk
  have h2 := Nat.lt_mul_div_succ n (show 0 < k from hk)
  have h3 : n ≤ 2 * k * (n/k) := by
    apply h2.le.trans
    calc
      _ ≤ k * (n/k + n/k) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
      _ = _ := by ring
  exact_mod_cast h3

end
end NewtonI.Blocks
