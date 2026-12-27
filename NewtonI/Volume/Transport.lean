import NewtonI.Volume.Consistency
import NewtonI.Domain

/-!
# Phase volume on the surviving domain

A kick followed by a drift is a composition of two shears. Convergence
on each regular trajectory and outer regularity yield volume domination
for arbitrary sets of regular histories. This argument works without a
global smooth extension of the singular gravitational field.
-/
open MeasureTheory Metric Set Filter Function
open scoped Topology ENNReal
namespace NewtonI.Volume
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

section
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [μ.OuterRegular]

lemma volume_of_pointwise {s B : Set E} (f : ℕ → E → E)
    (hp : ∀ n, MeasurePreserving (f n) μ μ)
    (h : ∀ x ∈ s, ∃ y ∈ B, Tendsto (fun n => f n x) atTop (𝓝 y)) :
    μ s ≤ μ B := by
  rw [B.measure_eq_iInf_isOpen μ]
  refine le_iInf fun U => le_iInf fun hBU => le_iInf fun ho => ?_
  let A (n : ℕ) := {x | ∀ k ≥ n, f k x ∈ U}
  have hm : Monotone A := fun _ _ h _ hx k hk => hx k (h.trans hk)
  have hs : s ⊆ ⋃ n, A n := by
    intro x hx
    obtain ⟨y,hy,e⟩ := h x hx
    exact mem_iUnion.mpr (eventually_atTop.mp (e.eventually (ho.mem_nhds (hBU hy))))
  refine (measure_mono hs).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun n => ?_
  exact (measure_mono (show A n ⊆ f n ⁻¹' U from fun _ hx => hx n le_rfl)).trans_eq
    ((hp n).measure_preimage ho.measurableSet.nullMeasurableSet)
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [μ.OuterRegular]
    {F : ℝ → E → E} {S : ℝ → ℝ → E → E}

theorem transport_le (h : Consistent F S) (hp : ∀ t r, MeasurePreserving (S t r) μ μ)
    {T : ℝ} (ht : 0 ≤ T) {s B : Set E}
    (hs : ∀ x ∈ s, ∃ z, Curve T F z ∧ z 0 = x ∧ z T ∈ B) : μ s ≤ μ B := by
  have pres (r : ℝ) (n : ℕ) : MeasurePreserving (fun x => approx S r x n) μ μ := by
    induction n with
    | zero => exact MeasurePreserving.id μ
    | succ n ih => exact (hp _ r).comp ih
  apply volume_of_pointwise (fun n x => approx S (T/n) x n) (fun n => pres _ n)
  intro x hx
  obtain ⟨z,hz,rfl,hB⟩ := hs x hx
  exact ⟨z T,hB,hz.limit h ht⟩
end

end
end NewtonI.Volume

namespace NewtonI.Particles
set_option synthInstance.maxSize 8192
open CoulombR3.Section1 Volume
noncomputable section
variable {n : ℕ}

abbrev Config (n : ℕ) := Fin n → R3
def positions (x : State n) : Config n := fun i => (x i).1
def velocities (x : State n) : Config n := fun i => (x i).2
def assemble (p v : Config n) : State n := fun i => (p i,v i)
def vector (A : ℝ → Config n → Config n) (t : ℝ) (x : State n) : State n :=
  assemble (velocities x) (A t (positions x))

def step (A : ℝ → Config n → Config n) (t h : ℝ) (x : State n) : State n :=
  let v := velocities x + h • A t (positions x)
  assemble (positions x + h • v) v

theorem step_volume (A : ℝ → Config n → Config n) (hA : ∀ t, Measurable (A t)) (t h : ℝ) :
    MeasurePreserving (step A t h) volume volume := by
  let C := Config n
  let μ := (volume : Measure C)
  have kick : MeasurePreserving (fun p : C × C => (p.1,p.2 + h • A t p.1))
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g:=fun p v => v + h • A t p)
      (measurable_snd.add ((hA t).comp measurable_fst |>.const_smul h))
      (Eventually.of_forall fun p => (measurePreserving_add_right μ (h • A t p)).map_eq)
  have drift' : MeasurePreserving (fun p : C × C => (p.1,p.2+h • p.1))
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g:=fun v p => p + h • v)
      (measurable_snd.add (measurable_fst.const_smul h))
      (Eventually.of_forall fun v => (measurePreserving_add_right μ (h • v)).map_eq)
  have swap := Measure.measurePreserving_swap (μ:=μ) (ν:=μ)
  have pair := volume_measurePreserving_arrowProdEquivProdArrow R3 R3 (Fin n)
  exact (pair.symm _).comp ((swap.comp (drift'.comp (swap.comp kick))).comp pair)

theorem step_consistent (A : ℝ → Config n → Config n) : Consistent (vector A) (step A) := by
  intro t h x
  have eq : step A t h x - (x + h • vector A t x) =
      h^2 • assemble (A t (positions x)) 0 := by
    funext i
    apply Prod.ext
    · simp [step,assemble,positions,velocities,vector,smul_add,smul_smul,pow_two]
    · simp [step,assemble,positions,velocities,vector]
  rw [eq,norm_smul,Real.norm_of_nonneg (sq_nonneg h)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have q := norm_le_pi_norm (vector A t x) i
  simp only [assemble,vector,Pi.zero_apply,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at q ⊢
  exact (le_max_right ..).trans q

theorem phase_volume (A : ℝ → Config n → Config n) (hA : ∀ t, Measurable (A t))
    {T : ℝ} (ht : 0 ≤ T) {s B : Set (State n)}
    (hs : ∀ x ∈ s, ∃ z, Curve T (vector A) z ∧ z 0 = x ∧ z T ∈ B) :
    volume s ≤ volume B :=
  transport_le (step_consistent A) (step_volume A hA) ht hs

def grav (p : Config n) : Config n := fun i => -((n:ℝ)⁻¹ • ∑ j, coulombK (p i - p j))

theorem grav_meas : Measurable (grav (n:=n)) := by
  unfold grav coulombK
  fun_prop

theorem Regular.curve {x : State n} {z : ℝ → State n} {T : ℝ}
    (hz : Regular x T z) (hn : 0 < n) : Curve T (vector (fun _ => grav)) z := by
  refine ⟨fun t ht => (hz.deriv t ht).hasDerivWithinAt,hz.rhs_cont hn,?_⟩
  obtain ⟨d,hd,hs⟩ := hz.uniform
  obtain ⟨K,hK⟩ := rhs_lip hd (show 0 < (n:ℝ) from by exact_mod_cast hn)
  obtain ⟨r,hr,hsub⟩ := (isCompact_Icc.image_of_continuousOn hz.cont).exists_thickening_subset_open
    (open_safe d) (image_subset_iff.mpr hs)
  refine ⟨r/2,K,half_pos hr,K.coe_nonneg,?_⟩
  intro t ht w hw
  have h : w ∈ safe d := hsub (mem_thickening_iff.mpr
    ⟨z t,mem_image_of_mem _ ht,by rw [dist_eq_norm]; linarith⟩)
  exact hK.norm_sub_le h (hs t ht)

/-- §9.3, the required volume estimate on the actual survivor domain. -/
theorem survivor_volume_le {T : ℝ} (hn : 0 < n) (ht : 0 ≤ T) (B : Set (State n)) :
    volume (domain T ∩ evolve T ⁻¹' B) ≤ volume B := by
  apply phase_volume (fun _ => grav) (fun _ => grav_meas) ht
  rintro x ⟨⟨z,hz⟩,he⟩
  rw [mem_preimage,hz.evolve_eq hn ⟨ht,le_rfl⟩] at he
  exact ⟨z,hz.curve hn,hz.initial,he⟩
end
end NewtonI.Particles
