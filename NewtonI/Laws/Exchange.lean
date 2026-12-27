import NewtonI.Laws.Paths

/-! Newton-I. Permutation symmetry on the physical sample space, including
the maximal regular domain, the uncut flow, and the failed observations. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 800000
variable {n k : ℕ} {X : Type*}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def permute (σ : Perm n) (x : Fin n → X) (i : Fin n) := x (σ i)
theorem permute_inv (σ : Perm n) (x : Fin n → X) :
    permute σ.symm (permute σ x) = x := by funext i; simp [permute]

def SymmetricEvent (A : Set (Fin n → X)) :=
  ∀ (σ : Perm n) (x : Fin n → X), permute σ x ∈ A ↔ x ∈ A
theorem SymmetricEvent.inter {A D : Set (Fin n → X)}
    (a : SymmetricEvent A) (d : SymmetricEvent D) : SymmetricEvent (A ∩ D) :=
  fun σ x => and_congr (a σ x) (d σ x)
theorem SymmetricEvent.preimage {A : Set (Fin n → X)} (a : SymmetricEvent A) (σ : Perm n) :
    permute σ ⁻¹' A = A := Set.ext (a σ)

variable [MeasurableSpace X]

theorem product_project (μ : Measure X) [IsProbabilityMeasure μ]
    {f : Fin k → Fin n} (h : Injective f) :
    MeasurePreserving (fun x i => x (f i)) (product μ n) (product μ k) := by
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply _),?_⟩
  have he := iIndepFun.precomp h (product_indep μ n)
  have hi := (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    (measurable_pi_apply (f i)).aemeasurable)).mp he
  refine hi.trans ?_
  unfold product
  congr 1
  funext i
  exact (product_eval μ (f i)).map_eq

theorem symmetric_restrict {A : Set (Fin n → X)} (ha : SymmetricEvent A)
    (hm : MeasurableSet A) (μ : Measure X) [IsProbabilityMeasure μ] (σ : Perm n) :
    MeasurePreserving (permute σ) ((product μ n).restrict A) ((product μ n).restrict A) := by
  have hp : MeasurePreserving (permute σ) (product μ n) (product μ n) := product_reindex μ σ
  simpa only [ha.preimage σ] using hp.restrict_preimage hm

namespace Particles
variable {x : State n} {T : ℝ} {z : ℝ → State n}

theorem acc_permute (σ : Perm n) (x : State n) (i : Fin n) :
    acc (permute σ x) i = acc x (σ i) := by
  unfold acc
  rw [← Equiv.sum_comp σ (fun j => coulombK (diff x (σ i) j))]
  rfl

theorem rhs_permute (σ : Perm n) (x : State n) :
    rhs (permute σ x) = permute σ (rhs x) := by
  funext i
  exact Prod.ext rfl (acc_permute σ x i)

theorem Regular.permute_labels (h : Regular x T z) (σ : Perm n) :
    Regular (permute σ x) T (fun t => permute σ (z t)) := by
  refine ⟨congrArg (permute σ) h.initial,fun t ht => ?_,fun t ht i j hij => ?_⟩
  · rw [rhs_permute]
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp (h.deriv t ht) (σ i)
  · exact h.apart t ht _ _ (σ.injective.ne hij)

theorem domain_symmetric (T : ℝ) : SymmetricEvent (domain (n:=n) T) := by
  intro σ x
  constructor
  · rintro ⟨z,hz⟩
    have h := hz.permute_labels σ.symm
    rw [permute_inv] at h
    exact ⟨_,h⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,hz.permute_labels σ⟩

theorem lifetime_permute (σ : Perm n) (x : State n) : lifetime (permute σ x) = lifetime x := by
  unfold lifetime
  apply le_antisymm
  · exact iSup_le fun t => le_iSup_of_le
      ⟨t.val,t.property.1,(domain_symmetric _ σ x).mp t.property.2⟩ le_rfl
  · exact iSup_le fun t => le_iSup_of_le
      ⟨t.val,t.property.1,(domain_symmetric _ σ x).mpr t.property.2⟩ le_rfl

theorem evolve_permute (hn : 0 < n) (ht : 0 ≤ T) (σ : Perm n) (x : State n) :
    evolve T (permute σ x) = permute σ (evolve T x) := by
  by_cases h : x ∈ domain T
  · obtain ⟨z,hz⟩ := h
    rw [hz.evolve_eq hn ⟨ht,le_rfl⟩,(hz.permute_labels σ).evolve_eq hn ⟨ht,le_rfl⟩]
  · rw [evolve,evolve,dite_eq_right ((domain_symmetric _ σ _).not.mpr h),
      dite_eq_right h]
    rfl

theorem paths_permute (hn : 0 < n) (T : ℝ) (σ : Perm n) (x : State n) :
    paths hn T (permute σ x) = permute σ (paths hn T x) := by
  funext i
  change path hn T i (permute σ x) = path hn T (σ i) x
  by_cases h : x ∈ domain T
  · ext1 t
    rw [path_eval hn _ ((domain_symmetric _ σ _).mpr h),path_eval hn _ h,
      evolve_permute hn t.property.1]
    rfl
  · simp [path,h,(domain_symmetric _ σ _).not.mpr h]

end Particles
end
end NewtonI
