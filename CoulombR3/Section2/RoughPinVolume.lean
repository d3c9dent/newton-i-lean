import CoulombR3.Section2.RoughVelocity
import Mathlib.MeasureTheory.Constructions.Pi

import CoulombR3.Section2.Kernels
/-! Small-measure exclusions for the actual edge-pin product. -/

open Set MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CoulombR3.Section2
open CoulombR3.Section1

abbrev RoughPin := ℝ × (R3 × R3)

/-- The velocity reference measure in eq:roughdensity, on the fixed
velocity support. -/
noncomputable def roughPinVelocityLaw (C : ℝ) : Measure R3 :=
  (volume.restrict (Metric.closedBall 0 C)).withDensity (fun u => ENNReal.ofReal ‖u‖⁻¹)

theorem roughPinVelocityLaw_ball (C : ℝ) (u₀ : R3) {r : ℝ} (hr : 0 < r) :
    roughPinVelocityLaw C (Metric.closedBall u₀ r) ≤
      ENNReal.ofReal (257 * unitBallVolumeR3 * r ^ 2) := by
  have hs := Metric.isClosed_closedBall (x := u₀) (ε := r)
  obtain ⟨hi, hbound⟩ := rough_ordinary_velocity_ball u₀ hr
  rw [roughPinVelocityLaw, withDensity_apply _ hs.measurableSet,
    Measure.restrict_restrict hs.measurableSet]
  refine (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    fun x => inv_nonneg.mpr (norm_nonneg x))]
  exact ENNReal.ofReal_le_ofReal hbound

theorem roughPinVelocityLaw_total {C : ℝ} (hC : 0 < C) :
    roughPinVelocityLaw C univ ≤ ENNReal.ofReal (257 * unitBallVolumeR3 * C ^ 2) := by
  obtain ⟨hi, hbound⟩ := rough_ordinary_velocity_ball 0 hC
  rw [roughPinVelocityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
      fun x => inv_nonneg.mpr (norm_nonneg x))]
  exact ENNReal.ofReal_le_ofReal hbound

/-- The time restriction in the bad-pin estimate costs the Lebesgue length
of the time window, with no dependence on the spatial law. -/
theorem roughPin_time_window {ν : Measure RoughPin} {μ : Measure R3} [IsProbabilityMeasure μ]
    {A : ℝ≥0∞} {C a b : ℝ} (hC : 0 < C)
    (hν : ν ≤ A • (volume.prod (μ.prod (roughPinVelocityLaw C)))) :
    ν {p | p.1 ∈ Icc a b} ≤ A * ENNReal.ofReal (b - a) *
      ENNReal.ofReal (257 * unitBallVolumeR3 * C ^ 2) := by
  let : IsFiniteMeasure (roughPinVelocityLaw C) :=
    ⟨(roughPinVelocityLaw_total hC).trans_lt ENNReal.ofReal_lt_top⟩
  have h := Measure.le_iff'.mp hν (Icc a b ×ˢ (univ ×ˢ univ : Set (R3 × R3)))
  rw [smul_apply, smul_eq_mul, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc] at h
  have hset : {p : RoughPin | p.1 ∈ Icc a b} = Icc a b ×ˢ (univ ×ˢ univ : Set (R3 × R3)) := by
    ext p
    simp
  rw [hset]
  exact h.trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (roughPinVelocityLaw_total hC)))

/-- A velocity restriction on a hard pin costs the square of its radius,
including when the pin centre is away from the origin. -/
theorem roughPin_velocity_window {ν : Measure RoughPin} {μ : Measure R3} [IsProbabilityMeasure μ]
    {A : ℝ≥0∞} {C a b r : ℝ} (hC : 0 < C) (hr : 0 < r) (u₀ : R3)
    (hν : ν ≤ A • (volume.prod (μ.prod (roughPinVelocityLaw C)))) :
    ν {p | p.1 ∈ Icc a b ∧ p.2.2 ∈ Metric.closedBall u₀ r} ≤
      A * ENNReal.ofReal (b - a) * ENNReal.ofReal (257 * unitBallVolumeR3 * r ^ 2) := by
  let : IsFiniteMeasure (roughPinVelocityLaw C) :=
    ⟨(roughPinVelocityLaw_total hC).trans_lt ENNReal.ofReal_lt_top⟩
  have h := Measure.le_iff'.mp hν (Icc a b ×ˢ (univ ×ˢ Metric.closedBall u₀ r))
  rw [smul_apply, smul_eq_mul, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc] at h
  have hset : {p : RoughPin | p.1 ∈ Icc a b ∧ p.2.2 ∈ Metric.closedBall u₀ r} =
      Icc a b ×ˢ (univ ×ˢ Metric.closedBall u₀ r) := by
    ext p
    simp
  rw [hset]
  exact h.trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (roughPinVelocityLaw_ball C u₀ hr)))

/-- Lift one-pin exclusions to the full product with the original
unrestricted mass of each other edge. -/
theorem roughTree_badPin_union {ι : Type*} [Fintype ι]
    (ν : ι → Measure RoughPin) [∀ e, IsFiniteMeasure (ν e)]
    (bad : ι → Set RoughPin) (hm : ∀ e, MeasurableSet (bad e))
    (cost : ι → ℝ≥0∞) (hcost : ∀ e, ν e (bad e) ≤ cost e) :
    Measure.pi ν {pins | ∃ e, pins e ∈ bad e} ≤
      ∑ e, (∏ f ∈ Finset.univ.erase e, ν f univ) * cost e := by
  classical
  have hset : {pins | ∃ e, pins e ∈ bad e} = ⋃ e, Function.eval e ⁻¹' bad e := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, Function.eval]
  rw [hset]
  refine (measure_iUnion_fintype_le (Measure.pi ν) _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← Measure.map_apply (measurable_pi_apply e) (hm e), Measure.pi_map_eval,
    smul_apply, smul_eq_mul]
  exact mul_le_mul' le_rfl (hcost e)

/-- Close times on distinct pins cost one time window in the full edge
product, even though its centre depends on another pin. -/
theorem roughTree_closePinTimes {n : ℕ} (ν : Fin (n + 1) → Measure RoughPin)
    [∀ e, IsFiniteMeasure (ν e)] (i : Fin (n + 1)) (j : Fin n)
    {δ : ℝ} (cost : ℝ≥0∞)
    (hcost : ∀ t : ℝ, ν i {p | p.1 ∈ Icc (t - δ) (t + δ)} ≤ cost) :
    Measure.pi ν {pins | |(pins i).1 - (pins (i.succAbove j)).1| ≤ δ} ≤
      cost * ∏ e : Fin n, ν (i.succAbove e) univ := by
  let μ := Measure.pi fun e : Fin n => ν (i.succAbove e)
  let lift := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => RoughPin) i
  let bad : Set (RoughPin × (Fin n → RoughPin)) :=
    {p | |p.1.1 - (p.2 j).1| ≤ δ}
  have ht₁ : Measurable (fun p : RoughPin × (Fin n → RoughPin) => p.1.1) :=
    measurable_fst.comp measurable_fst
  have ht₂ : Measurable (fun p : RoughPin × (Fin n → RoughPin) => (p.2 j).1) :=
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
  have hm : MeasurableSet bad := measurableSet_le (ht₁.sub ht₂).abs measurable_const
  have hLift := measurePreserving_piFinSuccAbove ν i
  have hpre : {pins | |(pins i).1 - (pins (i.succAbove j)).1| ≤ δ} = lift ⁻¹' bad := rfl
  rw [hpre, ← Measure.map_apply lift.measurable hm, hLift.map_eq, Measure.prod_apply_symm hm]
  calc
    _ ≤ ∫⁻ _y, cost ∂μ := by
      apply lintegral_mono
      intro y
      change ν i ((fun x : RoughPin => (x, y)) ⁻¹' bad) ≤ cost
      have hset : (fun x : RoughPin => (x, y)) ⁻¹' bad = {p | p.1 ∈ Icc ((y j).1 - δ) ((y j).1 + δ)} := by
        ext p
        simp only [mem_preimage, bad, mem_ofPred_eq, mem_Icc, abs_le]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [hset]
      exact hcost _
    _ = _ := by
      rw [lintegral_const]
      change cost * (Measure.pi fun e : Fin n => ν (i.succAbove e)) univ = _
      rw [Measure.pi_univ]

/-- Apply the later-encounter bound to the exact ordinary velocity law
when the frozen-pin trajectory has the required expansion and time bounds. -/
theorem roughPin_ordinary_hit {C : ℝ} {I : Set ℝ} {X : R3 → ℝ → R3} {Z : ℝ → R3}
    {a D p c_exp V : ℝ}
    (hp : 0 < p) (hpD : p ≤ D) (hc_exp : 0 < c_exp) (hV : 0 ≤ V)
    (hexp : ∀ u₁ u₂ : R3, ∀ t ∈ I, c_exp * |t - a| * ‖u₁ - u₂‖ ≤ ‖X u₁ t - X u₂ t‖)
    (hX : ∀ u : R3, ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖X u t₁ - X u t₂‖ ≤ V * |t₁ - t₂|)
    (hZ : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖Z t₁ - Z t₂‖ ≤ V * |t₁ - t₂|) :
    roughPinVelocityLaw C {u | ∃ t ∈ I, D ≤ |t - a| ∧ ‖X u t - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) := by
  apply later_encounter_measure_le (by positivity [unitBallVolumeR3_nonneg]) _ hp hpD hc_exp hV
    hexp hX hZ
  intro v r hr
  rcases hr.eq_or_lt with hR | hR
  · subst r
    rw [Metric.closedBall_zero, roughPinVelocityLaw]
    have h := (withDensity_absolutelyContinuous (volume.restrict (Metric.closedBall (0 : R3) C))
      (fun u => ENNReal.ofReal ‖u‖⁻¹)).trans Measure.absolutelyContinuous_restrict
    rw [h (measure_singleton v)]
    exact bot_le
  · exact roughPinVelocityLaw_ball C v hR

private theorem roughVolumeBall (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ 3 * unitBallVolumeR3) := by
  rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  exact congrArg ENNReal.ofReal (volume_real_closedBall_R3 x hr)

/-- Borel enlargement of a close encounter between two endpoint paths. -/
noncomputable def roughDetachedGrid (T η C V : ℝ) (Φ : ℝ → PhasePoint → PhasePoint) (Z : ℝ → R3) :
    Set PhasePoint :=
  ⋃ j : Fin (Nat.floor (T / η) + 1),
    Φ ((j : ℝ) * η) ⁻¹' (Metric.closedBall (Z ((j : ℝ) * η)) ((1 + 2 * V) * η) ×ˢ
      Metric.closedBall (0 : R3) C)

/-- The final time grid for a detached component. A volume-preserving
endpoint map costs one position ball at each grid time. -/
theorem rough_detached_endpoint_grid {T η C V : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (Φ : ℝ → PhasePoint → PhasePoint) (Z : ℝ → R3)
    (hΦ : ∀ t ∈ Icc 0 T, MeasurePreserving (Φ t) volume volume)
    (hZ : ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Z u - Z t‖ ≤ V * |u - t|) :
    {z : PhasePoint |
      (∀ t ∈ Icc 0 T, ‖(Φ t z).2‖ ≤ C) ∧
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖(Φ u z).1 - (Φ t z).1‖ ≤ V * |u - t|) ∧
      ∃ t ∈ Icc 0 T, ‖(Φ t z).1 - Z t‖ ≤ η} ⊆ roughDetachedGrid T η C V Φ Z ∧
    MeasurableSet (roughDetachedGrid T η C V Φ Z) ∧
    volume (roughDetachedGrid T η C V Φ Z) ≤
      ENNReal.ofReal ((T + η) * (1 + 2 * V) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2) := by
  let n := Nat.floor (T / η) + 1
  let time (j : Fin n) : ℝ := (j : ℝ) * η
  let R := (1 + 2 * V) * η
  let A := R ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have htime (j : Fin n) : time j ∈ Icc 0 T := by
    have hj : j.val ≤ Nat.floor (T / η) := by have := j.isLt; dsimp [n] at this; omega
    have hc : (j : ℝ) ≤ T / η :=
      (show (j : ℝ) ≤ (Nat.floor (T / η) : ℝ) by exact_mod_cast hj).trans
        (Nat.floor_le (div_nonneg hT hη.le))
    exact ⟨by dsimp [time]; positivity, (le_div_iff₀ hη).1 hc⟩
  let B (j : Fin n) : Set PhasePoint :=
    Metric.closedBall (Z (time j)) R ×ˢ Metric.closedBall (0 : R3) C
  let S (j : Fin n) : Set PhasePoint := Φ (time j) ⁻¹' B j
  have hcover : {z : PhasePoint |
      (∀ t ∈ Icc 0 T, ‖(Φ t z).2‖ ≤ C) ∧
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖(Φ u z).1 - (Φ t z).1‖ ≤ V * |u - t|) ∧
      ∃ t ∈ Icc 0 T, ‖(Φ t z).1 - Z t‖ ≤ η} ⊆ ⋃ j, S j := by
    rintro z ⟨hzv, hzx, t, ht, hhit⟩
    let m := Nat.floor (t / η)
    have hm : m < n := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hη.le))
    let j : Fin n := ⟨m, hm⟩
    have h1 : time j ≤ t := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg ht.1 hη.le))
    have h2 : t < time j + η := by
      have h' := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one (t / η))
      change t < (m : ℝ) * η + η
      linarith only [show t < ((m : ℝ) + 1) * η from h']
    have hd : |time j - t| ≤ η := by rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
    have hZ' := hZ (time j) (htime j) t ht
    have hX' := hzx (time j) (htime j) t ht
    apply mem_iUnion.mpr ⟨j, ?_⟩
    change Φ (time j) z ∈ B j
    dsimp only [B]
    rw [mem_prod, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_zero_right]
    refine ⟨?_, hzv _ (htime j)⟩
    have hsplit : (Φ (time j) z).1 - Z (time j) =
        ((Φ (time j) z).1 - (Φ t z).1) + ((Φ t z).1 - Z t) + (Z t - Z (time j)) := by abel
    have hZ'' : ‖Z t - Z (time j)‖ ≤ V * |time j - t| := by rwa [norm_sub_rev]
    have hi := (norm_add_le (((Φ (time j) z).1 - (Φ t z).1) + ((Φ t z).1 - Z t))
      (Z t - Z (time j))).trans (add_le_add_left
        (norm_add_le ((Φ (time j) z).1 - (Φ t z).1) ((Φ t z).1 - Z t)) ‖Z t - Z (time j)‖)
    rw [← hsplit] at hi
    have hh := mul_le_mul_of_nonneg_left hd hV
    dsimp only [R]
    linarith only [hi, hX', hZ'', hh, hhit]
  have hvol (j : Fin n) : volume (S j) = ENNReal.ofReal A := by
    have hmeas : MeasurableSet (B j) := Metric.isClosed_closedBall.measurableSet.prod
      Metric.isClosed_closedBall.measurableSet
    change volume (Φ (time j) ⁻¹' B j) = _
    rw [← Measure.map_apply (hΦ _ (htime j)).measurable hmeas, (hΦ _ (htime j)).map_eq]
    dsimp only [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, roughVolumeBall _ hR, roughVolumeBall _ hC,
      ← ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg])]
    congr 1
    dsimp [A]
    ring
  change _ ⊆ ⋃ j, S j ∧ MeasurableSet (⋃ j, S j) ∧ volume (⋃ j, S j) ≤ _
  refine ⟨hcover, MeasurableSet.iUnion (fun j => (hΦ _ (htime j)).measurable
    (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)),
    (measure_iUnion_fintype_le volume S).trans ?_⟩
  simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hn : (n : ℝ) ≤ T / η + 1 := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using
      add_le_add_left (Nat.floor_le (div_nonneg hT hη.le)) (1 : ℝ)
  exact (mul_le_mul_of_nonneg_right hn hA).trans_eq (by
    dsimp only [A, R]
    field_simp)

/-- The final time grid for a detached component. A volume-preserving
endpoint map costs one position ball at each grid time. -/
theorem rough_detached_endpoint_volume {T η C V : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (Φ : ℝ → PhasePoint → PhasePoint) (Z : ℝ → R3)
    (hΦ : ∀ t ∈ Icc 0 T, MeasurePreserving (Φ t) volume volume)
    (hZ : ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Z u - Z t‖ ≤ V * |u - t|) :
    volume {z : PhasePoint |
      (∀ t ∈ Icc 0 T, ‖(Φ t z).2‖ ≤ C) ∧
      (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖(Φ u z).1 - (Φ t z).1‖ ≤ V * |u - t|) ∧
      ∃ t ∈ Icc 0 T, ‖(Φ t z).1 - Z t‖ ≤ η} ≤
      ENNReal.ofReal ((T + η) * (1 + 2 * V) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2) := by
  have h := rough_detached_endpoint_grid hT hη hC hV Φ Z hΦ hZ
  exact (measure_mono h.1).trans h.2.2

end CoulombR3.Section2
