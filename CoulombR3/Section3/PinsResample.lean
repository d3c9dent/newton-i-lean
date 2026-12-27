import CoulombR3.Section2.DominantLaw
import CoulombR3.Section3.Pins
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000


variable {ι : Type} [Fintype ι]

def mix (D : Finset ι) (x : (ι → ℝ) × (ι → ℝ)) (i : ι) :=
  if i ∈ D then x.2 i else x.1 i

def draw (μ : ι → Measure ℝ) (i : ι) := timeLaw29 (μ i) univ

instance draw_prob (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (i : ι) :
    IsProbabilityMeasure (draw μ i) := by unfold draw; infer_instance

lemma times_cond (μ : Measure ℝ) [IsFiniteMeasure μ] {A : Set ℝ} (h : MeasurableSet A)
    (T : Set ℝ) : μ A * timeLaw29 μ A T = μ (A ∩ T) := by
  unfold timeLaw29
  split
  next z => rw [z,zero_mul,measure_mono_null inter_subset_left z]
  next p =>
    rw [cond_apply h,← mul_assoc,ENNReal.mul_inv_cancel p (measure_ne_top _ _),one_mul]

lemma mix_law (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (D : Finset ι) :
    MeasurePreserving (mix D) ((Measure.pi μ).prod (Measure.pi (draw μ))) (Measure.pi μ) := by
  have meas : Measurable (mix D) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ D <;> simp [mix,hi] <;> fun_prop
  refine ⟨meas,(Measure.pi_eq ?_).symm⟩
  intro S hS
  let A := fun i => if i ∈ D then univ else S i
  let B := fun i => if i ∈ D then S i else univ
  have eq : mix D ⁻¹' univ.pi S = univ.pi A ×ˢ univ.pi B := by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_prod,A,B,mix]
    constructor
    · intro h
      constructor <;> intro i <;> specialize h i <;> by_cases a₀ : i ∈ D <;> simp_all
    rintro ⟨a,b⟩ i
    specialize a i
    specialize b i
    by_cases a₀ : i ∈ D <;> simp_all
  rw [Measure.map_apply meas (MeasurableSet.pi countable_univ (fun i _ => hS i)),
    eq,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ D
  · simpa [A,B,hi,draw] using times_cond (μ i) MeasurableSet.univ (S i)
  simp [A,B,hi]

lemma draw_box (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (D : Finset ι) (Q : ι → Set ℝ)
    (mass : ∀ i ∈ D, (μ i).real univ ≤ 40 * (μ i).real (Q i))
    (pos : ∀ i ∈ D, 0 < (μ i).real univ) :
    1 ≤ 40^D.card * (Measure.pi (draw μ)).real (univ.pi (fun i => if i ∈ D then Q i else univ)) := by
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,← Finset.prod_const]
  rw [← Finset.prod_subset (s₁:=D) (Finset.subset_univ D)
    (f:=fun i => (draw μ i (if i ∈ D then Q i else univ)).toReal) (fun i _ hi => by simp [hi])]
  rw [← Finset.prod_mul_distrib]
  apply Finset.one_le_prod₀
  intro i hi
  rw [ite_eq_left hi]
  apply le_of_mul_le_mul_left _ (pos i hi)
  have eq := congrArg ENNReal.toReal (times_cond (μ i) MeasurableSet.univ (Q i))
  rw [ENNReal.toReal_mul,univ_inter] at eq
  rw [mul_one,mul_left_comm,measureReal_def,draw,eq]
  exact mass i hi

theorem resample (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (D : Finset ι) (Q : ι → Set ℝ)
    (mass : ∀ i ∈ D, (μ i).real univ ≤ 40 * (μ i).real (Q i))
    (pos : ∀ i ∈ D, 0 < (μ i).real univ)
    {S T : Set (ι → ℝ)} (m : MeasurableSet T)
    (ok : ∀ x ∈ S, ∀ y, (∀ i ∈ D, y i ∈ Q i) → mix D (x,y) ∈ T) :
    (Measure.pi μ).real S ≤ 40^D.card * (Measure.pi μ).real T := by
  let box := univ.pi (fun i => if i ∈ D then Q i else univ)
  have sub : S ×ˢ box ⊆ mix D ⁻¹' T := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply ok x hx y
    intro i hi
    simpa [hi] using hy i (mem_univ _)
  have h := measureReal_mono (μ:=(Measure.pi μ).prod (Measure.pi (draw μ))) sub
  rw [measureReal_prod_prod,measureReal_def (μ:= (Measure.pi μ).prod _),
    ← Measure.map_apply (mix_law μ D).measurable m,(mix_law μ D).map_eq] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 40^D.card))
  rw [mul_left_comm]
  exact le_mul_of_one_le_right measureReal_nonneg (draw_box μ D Q mass pos)

end
end CoulombR3.Section3.Pins
