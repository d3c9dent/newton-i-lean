import NewtonI.Domain
import NewtonI.VP.Window

/-!
# The unconditioned product law of the physical phases in (A)

All samples here are the evaluation maps on the actual product space.
No coupling, law of a prepared sample, independence at positive particle
times, or collision avoidance hypothesis is part of the definition.
-/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

abbrev Datum := VP.Picard.Initial
def product {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ) :=
  Measure.pi fun _ : Fin n => μ
instance prob_product {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (product μ n) := by unfold product; infer_instance

lemma product_eval {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin n) : MeasurePreserving (fun z => z i) (product μ n) μ :=
  measurePreserving_eval (fun _ : Fin n => μ) i

lemma product_indep {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ) : iIndepFun (fun i : Fin n => fun z : Fin n → X => z i) (product μ n) :=
  iIndepFun_pi (X:=fun _ : Fin n => id (α:=X)) (μ:=fun _ => μ)
    (fun _ => measurable_id.aemeasurable)

lemma product_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) (n : ℕ) :
    (product μ n).map (fun z i => f (z i)) = product (μ.map f) n := by
  let h : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (μ:=fun _ : Fin n => μ) (f := fun _ => f)
    (fun _ => hf.aemeasurable)

lemma product_reindex {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z i => z (σ i)) (product μ n) (product μ n) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => X) σ.symm
  have he : (fun z : Fin n → X => fun i => z (σ i)) = e := by
    funext z i
    simp [e,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply]
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm

namespace VP.Picard.Initial
variable (I : Initial)
def μ : Measure PhasePoint := phaseDensity I.p
instance prob_μ : IsProbabilityMeasure I.μ := I.prob
def iid (n : ℕ) : Measure (State n) := product I.μ n
instance iid_prob (n : ℕ) : IsProbabilityMeasure (I.iid n) := prob_product I.μ n
lemma iid_eval {n : ℕ} (i : Fin n) : MeasurePreserving (fun x => x i) (I.iid n) I.μ :=
  product_eval _ i

lemma pos_singleton (x : R3) : I.μ {z | z.1 = x} = 0 := by
  apply withDensity_absolutelyContinuous volume _
  rw [show {z : PhasePoint | z.1 = x} = ({x} : Set R3) ×ˢ (univ : Set R3) by ext; simp]
  change (volume.prod volume) (({x} : Set R3) ×ˢ (univ : Set R3)) = 0
  simp [Measure.prod_prod]

lemma ae_positive : ∀ᵐ z ∂I.μ, 0 < I.p z := by
  have hm : MeasurableSet {z | ¬ 0 < I.p z} :=
    (measurableSet_lt (measurable_const (a:=(0:ℝ))) I.smooth.continuous.measurable).compl
  rw [ae_iff,μ,phaseDensity,withDensity_apply _ hm,
    setLIntegral_eq_zero_iff hm (I.smooth.continuous.measurable.ennreal_ofReal)]
  exact Eventually.of_forall fun z hz => ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz)

lemma iid_positive (n : ℕ) : ∀ᵐ x ∂I.iid n, ∀ i, 0 < I.p (x i) :=
  eventually_all.mpr fun i => (I.iid_eval i).quasiMeasurePreserving.ae I.ae_positive

/-- The independent characteristics, constructed from the same physical labels. -/
def sample {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀) (n : ℕ) :
    NewtonSample (I.background ht hT).toNewtonBackground n (State n) where
  P := I.iid n
  hP := I.iid_prob n
  Z i x := x i
  hZ_meas i := measurable_pi_apply i
  hZ_iIndep := product_indep I.μ n
  hZ_law i := by
    rw [I.background_zero]
    exact (I.iid_eval i).map_eq

/-- Fubini with one label free. The other labels may be arbitrary. -/
theorem iid_section_null {n : ℕ} (i : Fin n) {A : Set (State n)} (hm : MeasurableSet A)
    (hh : ∀ x ∈ A, ∀ y ∈ A, (∀ j, j ≠ i → x j = y j) → (x i).1 = (y i).1) :
    I.iid n A = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => PhasePoint) i
    have he : MeasurePreserving e.symm (I.μ.prod (I.iid n)) (I.iid (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => I.μ) i).symm _
    rw [← he.measure_preimage hm.nullMeasurableSet, Measure.prod_apply_symm (he.measurable hm)]
    apply le_antisymm _ zero_le
    rw [← lintegral_zero (μ:=I.iid n)]
    apply lintegral_mono_ae
    refine Eventually.of_forall ?_
    intro w
    let B := {p | e.symm (p,w) ∈ A}
    change I.μ B ≤ 0
    apply le_of_eq
    rcases B.eq_empty_or_nonempty with hB | hB
    · rw [hB,measure_empty]
    obtain ⟨q,hq⟩ := hB
    refine measure_mono_null ?_ (I.pos_singleton q.1)
    intro p hp
    have comp (r : PhasePoint) : e.symm (r,w) i = r :=
      congrArg Prod.fst (e.apply_symm_apply (r,w))
    have other (j : Fin n) (r : PhasePoint) : e.symm (r,w) (i.succAbove j) = w j :=
      congrFun (congrArg Prod.snd (e.apply_symm_apply (r,w))) j
    have hv := hh _ hp _ hq (by
      intro j hj
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
      rw [← hk,other,other])
    rwa [comp,comp] at hv

theorem ae_distinct (n : ℕ) : ∀ᵐ x ∂I.iid n, x ∈ safe 0 := by
  have h (i j : Fin n) : ∀ᵐ x ∂I.iid n, i ≠ j → (x i).1 ≠ (x j).1 := by
    by_cases h : i = j
    · simp [h]
    simp only [h,ne_eq,not_false_eq_true,true_implies,ae_iff,not_not]
    exact I.iid_section_null i (measurableSet_eq_fun
      (measurable_pi_apply i).fst (measurable_pi_apply j).fst)
      (fun x hx y hy he => hx.trans ((congrArg Prod.fst (he j (Ne.symm h))).trans hy.symm))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with x hx i j hij
  exact norm_sub_pos_iff.mpr (hx i j hij)

theorem ae_lifetime_pos {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂I.iid n, 0 < lifetime x := by
  filter_upwards [I.ae_distinct n] with x hx
  simpa only [ENNReal.ofReal_zero] using (lifetime_gt_iff (x:=x) hn le_rfl).mpr
    (by rw [domain_zero]; exact hx)

end VP.Picard.Initial
end
end NewtonI
