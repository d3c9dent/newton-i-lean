import NewtonI.Extreme.Paper

open Set Filter MeasureTheory Function
open scoped Classical Topology ENNReal
namespace NewtonI.Conclusion
open CoulombR3.Section1 Particles Transport VP.Picard Extreme
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3000

variable {T ε C c d L K δ η : ℝ} {n : ℕ} {I : Initial} {ht : 0 < T}
  {hT : T ≤ I.T₀} {U : Set (State n)} {x : State n}


/-- Close under relabelling by taking the union of all the translates.
The original set is contained in this event, so its failure probability
does not increase. -/
def saturation (U : Set (State n)) : Set (State n) := ⋃ σ : Perm n, permute σ ⁻¹' U

lemma subset_saturation (U : Set (State n)) : U ⊆ saturation U :=
  fun _ h => mem_iUnion.mpr ⟨Equiv.refl _,h⟩

lemma saturation_meas (m : MeasurableSet U) : MeasurableSet (saturation U) :=
  MeasurableSet.iUnion fun σ =>
    m.preimage (Measurable.of_eval fun i => measurable_pi_apply (σ i))

lemma saturation_symm (U : Set (State n)) : SymmetricEvent (saturation U) := by
  intro σ x
  constructor
  · intro h
    obtain ⟨τ,v⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨τ.trans σ,v⟩
  intro h
  obtain ⟨τ,v⟩ := mem_iUnion.mp h
  refine mem_iUnion.mpr ⟨τ.trans σ.symm,?_⟩
  change permute _ (permute σ x) ∈ U
  rw [show permute (τ.trans σ.symm) (permute σ x) = permute τ x by
    ext i <;> simp [permute]]
  exact v

lemma peak_eq (hn : 0 < n) (σ : Perm n) (x : State n) :
    peak T ε (permute σ x) ↔ peak T ε x := by
  have g := gaps_sub (T:=T) hn σ.symm (permute σ x)
  have s := speeds_sub (T:=T) hn σ.symm (permute σ x)
  rw [permute_inv] at g s
  rw [peak,peak,inverse,inverse,pmin,pmin,vmax,vmax,
    Subset.antisymm (gaps_sub hn σ x) g,Subset.antisymm (speeds_sub hn σ x) s]

lemma saturation_peak (hn : 0 < n) (b : ∀ x ∈ U, x ∈ domain T ∧ peak T ε x)
    {x} (m : x ∈ saturation U) : peak T ε x := by
  obtain ⟨σ,h⟩ := mem_iUnion.mp m
  exact (peak_eq hn σ x).mp (b _ h).2

lemma joint_loss {μ : Measure (State n)} [IsProbabilityMeasure μ]
    (m : ∀ x ∈ U, x ∈ domain T ∧ peak T ε x)
    (hn : 2 ≤ n) (ht : 0 ≤ T) (z : ℝ) :
    μ.real {x | lifetime x ≤ ENNReal.ofReal T} +
    μ.real {x | ENNReal.ofReal T < lifetime x ∧ (z < inverse T x ∨ z < (vmax T x)^2)} ≤
      μ.real Uᶜ + μ.real (U ∩ high T z) := by
  have hn' : 0 < n := by omega
  have a : {x : State n | lifetime x ≤ ENNReal.ofReal T} = (domain T)ᶜ := by
    ext x; simp only [mem_compl_iff,← lifetime_gt_iff hn' ht,not_lt,mem_ofPred_eq]
  have b : {x : State n | ENNReal.ofReal T < lifetime x ∧
      (z < inverse T x ∨ z < (vmax T x)^2)} = high T z := by
    ext x; simp only [high,mem_inter_iff,mem_ofPred_eq,lifetime_gt_iff hn' ht]
  have d : Disjoint ((domain (n:=n) T)ᶜ) (high T z) :=
    Set.disjoint_left.mpr fun _ p q => p q.1
  rw [a,b,← measureReal_union d (high_open hn ht z).measurableSet]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro x (u|v)
  · exact .inl (fun r => u (m _ r).1)
  by_cases h : x ∈ U
  · exact .inr ⟨h,v⟩
  exact .inl h


end
end NewtonI.Conclusion
