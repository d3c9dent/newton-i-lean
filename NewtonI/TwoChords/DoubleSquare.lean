-- Adapted from CoulombR3/Section3/DoubleSquare.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoublePhase
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
set_option maxHeartbeats 6000000
variable (data : RoughFieldData B.Tbar B.T)
theorem volume_Wone {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 p q : ℝ} (hC3 : 0 < C3) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2)
           ≤
      ENNReal.ofReal (unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by
  have hmeas_joint : Measurable (fun p' : PhasePoint × ℝ =>
      WIntegrand C3 p q Xpos Xvel (fun s => (move B data.field s p'.1).1) (fun s => (move B data.field s p'.1).2) p'.2) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (move B data.field p'.2 p'.1).1) :=
      measurable_fst.comp ((move_m B data.field).comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p' : PhasePoint × ℝ => (move B data.field p'.2 p'.1).2) :=
      measurable_snd.comp ((move_m B data.field).comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p' : PhasePoint × ℝ |
        ‖Xpos p'.2 - (move B data.field p'.2 p'.1).1‖ ≤ C3 * p ∧ ‖Xvel p'.2 - (move B data.field p'.2 p'.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  unfold WTest
  rw [lintegral_lintegral_swap hmeas_joint.aemeasurable]
  calc ∫⁻ t in J, ∫⁻ z : PhasePoint,
        WIntegrand C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2) t
          
      ≤ ∫⁻ _ in J, ENNReal.ofReal (unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) :=
        setLIntegral_mono' hJ_meas fun t ht =>
          WIntegrand_mass_le data (hJ_sub ht) hC3 hp hq Xpos Xvel
    _ = ENNReal.ofReal (unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) * volume J := by simp

/-- Constant for Lemma `l:two` (`eq:WB2`). -/
noncomputable def C_WB2 (C3 : ℝ) : ℝ :=
  36 * max (unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (17 * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3)

lemma C_WB2_nonneg {C3 : ℝ} (hC3 : 0 < C3) : 0 ≤ C_WB2 C3 := by
  unfold C_WB2
  have h1 : 0 ≤ unitBallVolumeR3 ^ 2 * C3 ^ 6 := by
    have := unitBallVolumeR3_pos; positivity
  exact mul_nonneg (by norm_num) (le_trans h1 (le_max_left _ _))

/-- **Lemma `l:two` (`eq:WB2`)**: `E_Y[W_{p,q}(X, Y) * B_λ(Y, Z)²] ≤ (C_WB2 / b²) * volume J`. -/
theorem volume_WB2 {J : Set ℝ} (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b lam p q : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hlam : 0 < lam) (hp : 0 < p) (hq : 0 < q)
    {Xpos Xvel Zpos : ℝ → R3} (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) :
    ∫⁻ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2) *
          (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2  ≤
      ENNReal.ofReal (C_WB2 C3 / b ^ 2) * volume J := by
  let μ0 : Measure PhasePoint := volume
  have : SFinite μ0 := inferInstance
  let H : ℝ → PhasePoint → ℝ≥0∞ := fun t z =>
    WIntegrand C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2) t
  let G : ℝ → PhasePoint → ℝ≥0∞ := fun t' z =>
    BIntegrand lam (fun s => (move B data.field s z).1) Zpos t'
  have hH_joint : Measurable (fun p' : PhasePoint × ℝ => H p'.2 p'.1) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (move B data.field p'.2 p'.1).1) :=
      measurable_fst.comp ((move_m B data.field).comp (measurable_snd.prodMk measurable_fst))
    have hvel_m : Measurable (fun p' : PhasePoint × ℝ => (move B data.field p'.2 p'.1).2) :=
      measurable_snd.comp ((move_m B data.field).comp (measurable_snd.prodMk measurable_fst))
    have hset : MeasurableSet {p' : PhasePoint × ℝ |
        ‖Xpos p'.2 - (move B data.field p'.2 p'.1).1‖ ≤ C3 * p ∧ ‖Xvel p'.2 - (move B data.field p'.2 p'.1).2‖ ≤ C3 * q} :=
      (measurableSet_le ((hXpos.comp measurable_snd).sub hpos_m).norm measurable_const).inter
        (measurableSet_le ((hXvel.comp measurable_snd).sub hvel_m).norm measurable_const)
    exact measurable_const.ite hset measurable_const
  have hG_joint : Measurable (fun p' : PhasePoint × ℝ => G p'.2 p'.1) := by
    have hpos_m : Measurable (fun p' : PhasePoint × ℝ => (move B data.field p'.2 p'.1).1) :=
      measurable_fst.comp ((move_m B data.field).comp (measurable_snd.prodMk measurable_fst))
    exact ENNReal.measurable_ofReal.comp
      ((((measurable_const.add (hpos_m.sub (hZpos.comp measurable_snd)).norm).pow_const 2)).inv)
  have hB_meas : Measurable (fun z : PhasePoint => (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2) := by
    have h1 : Measurable (fun z : PhasePoint => ∫⁻ t' in J, G t' z) :=
      hG_joint.lintegral_prod_right'
    exact (measurable_const.mul h1).pow_const 2
  -- Swap `∫⁻ z` and `∫⁻ t in J`.
  have hstep1 :
      ∫⁻ z : PhasePoint,
          WTest J C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2) *
            (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2 ∂μ0 =
        ∫⁻ t in J, ∫⁻ z : PhasePoint,
          H t z * (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2 ∂μ0 := by
    have hrew : ∀ z : PhasePoint,
        WTest J C3 p q Xpos Xvel (fun s => (move B data.field s z).1) (fun s => (move B data.field s z).2) *
          (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2 =
        ∫⁻ t in J, H t z * (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2 := fun z => by
      have hHz : Measurable (fun t => H t z) :=
        Measurable.of_uncurry_left (f := fun z t => H t z) hH_joint
      dsimp only [WTest, H]
      exact (lintegral_mul_const _ hHz).symm
    simp_rw [hrew]
    have hprod_m : Measurable (fun p' : PhasePoint × ℝ =>
        H p'.2 p'.1 * (BTest J b lam (fun s => (move B data.field s p'.1).1) Zpos) ^ 2) :=
      hH_joint.mul (hB_meas.comp measurable_fst)
    exact lintegral_lintegral_swap (f := fun z t => H t z * (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2)
      hprod_m.aemeasurable
  rw [hstep1]
  -- Bound the inner integral for each `t ∈ J`.
  let M : ℝ := max (unitBallVolumeR3 ^ 2 * C3 ^ 6)
    (17 * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3)
  have hM_pos : 0 < M := lt_of_lt_of_le (by have := unitBallVolumeR3_pos; positivity)
    (le_max_left _ _)
  have hinner : ∀ t ∈ J,
      ∫⁻ z : PhasePoint, H t z * (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2 ∂μ0 ≤
        ENNReal.ofReal (C_WB2 C3 / b ^ 2) := by
    intro t htJ
    have ht : t ∈ Icc (-B.Tbar) B.T := hJ_sub htJ
    -- Rewrite `∫⁻ z, H t z * (BTest)^2 ∂μ0` via `μt = μ0.withDensity (H t)` and expand the square.
    let μt : Measure PhasePoint := μ0.withDensity (H t)
    have : SFinite μt := by unfold μt; infer_instance
    have hHt_meas : Measurable (H t) :=
      Measurable.of_uncurry_right (f := fun z t => H t z) hH_joint
    have hG_z : ∀ t', Measurable (G t') := fun t' =>
      Measurable.of_uncurry_right (f := fun z t' => G t' z) hG_joint
    have hG_t : ∀ z, Measurable (fun t' => G t' z) := fun z =>
      Measurable.of_uncurry_left (f := fun z t' => G t' z) hG_joint
    have hsq_exp :
        ∫⁻ z : PhasePoint, H t z * (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2 ∂μ0 =
          ENNReal.ofReal (lam / b) ^ 2 *
            ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt := by
      have h1 : ∀ z : PhasePoint,
          (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2 =
            ENNReal.ofReal (lam / b) ^ 2 *
              ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z := fun z => by
        unfold BTest
        rw [mul_pow]
        congr 1
        rw [sq]
        dsimp only [G]
        rw [← lintegral_mul_const _ (hG_t z)]
        congr 1; ext t₁
        rw [lintegral_const_mul _ (hG_t z)]
      have hG2_z : Measurable (fun z : PhasePoint => ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z) := by
        have h1' : Measurable (fun z => ∫⁻ t' in J, G t' z) := hG_joint.lintegral_prod_right'
        have heq : (fun z => ∫⁻ t₁ in J, ∫⁻ t₂ in J, G t₁ z * G t₂ z) =
            (fun z => (∫⁻ t' in J, G t' z) * (∫⁻ t' in J, G t' z)) := by
          ext z
          rw [← lintegral_mul_const _ (hG_t z)]
          congr 1; ext t₁; rw [lintegral_const_mul _ (hG_t z)]
        rw [heq]; exact h1'.mul h1'
      simp_rw [h1, ← mul_assoc, mul_comm (H t _) (ENNReal.ofReal (lam / b) ^ 2), mul_assoc]
      rw [lintegral_const_mul' (ENNReal.ofReal (lam / b) ^ 2) _ (by simp)]
      congr 1
      have hwd := lintegral_withDensity_eq_lintegral_mul μ0 hHt_meas hG2_z
      simp only [Pi.mul_apply] at hwd
      rw [← hwd]
      -- Swap `∫⁻ z ∂μt` with `∫⁻ t₁ in J` and `∫⁻ t₂ in J`.
      have hG2_joint : Measurable (fun p' : PhasePoint × ℝ => ∫⁻ t₂ in J, G p'.2 p'.1 * G t₂ p'.1) := by
        have : (fun p' : PhasePoint × ℝ => ∫⁻ t₂ in J, G p'.2 p'.1 * G t₂ p'.1) =
            (fun p' : PhasePoint × ℝ => G p'.2 p'.1 * ∫⁻ t₂ in J, G t₂ p'.1) := by
          ext ⟨z, t₁⟩
          exact lintegral_const_mul _ (hG_t z)
        rw [this]
        exact hG_joint.mul (hG_joint.lintegral_prod_right'.comp measurable_fst)
      rw [lintegral_lintegral_swap (f := fun z t₁ => ∫⁻ t₂ in J, G t₁ z * G t₂ z) hG2_joint.aemeasurable]
      congr 1; ext t₁
      have hG12_m : Measurable (fun p' : PhasePoint × ℝ => G t₁ p'.1 * G p'.2 p'.1) :=
        ((hG_z t₁).comp measurable_fst).mul hG_joint
      exact lintegral_lintegral_swap (f := fun z t₂ => G t₁ z * G t₂ z) hG12_m.aemeasurable
    rw [hsq_exp]
    -- Apply Cauchy-Schwarz in `z` with respect to `μt`.
    let Φ : ℝ → ℝ≥0∞ := fun t' => (∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt) ^ (1 / 2 : ℝ)
    have hCS : ∀ t₁ t₂ : ℝ,
        ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt ≤ Φ t₁ * Φ t₂ := by
      intro t₁ t₂
      have hpq : Real.HolderConjugate (2 : ℝ) 2 := by
        constructor <;> norm_num
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hpq
        (hG_z t₁).aemeasurable (hG_z t₂).aemeasurable
      simpa [Φ, ENNReal.rpow_two] using h
    have hfactor :
        ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt ≤
          (∫⁻ t' in J, Φ t') ^ 2 := by
      calc ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt
          ≤ ∫⁻ t₁ in J, ∫⁻ t₂ in J, Φ t₁ * Φ t₂ :=
            lintegral_mono fun t₁ => lintegral_mono fun t₂ => hCS t₁ t₂
        _ = ∫⁻ t₁ in J, Φ t₁ * ∫⁻ t₂ in J, Φ t₂ := by
            congr 1; ext t₁; rw [lintegral_const_mul'' _ (by
              have hsq_m : Measurable (fun p' : PhasePoint × ℝ => (G p'.2 p'.1) ^ 2) :=
                hG_joint.pow_const 2
              exact (hsq_m.lintegral_prod_left'.pow_const _).aemeasurable)]
        _ = (∫⁻ t' in J, Φ t') ^ 2 := by
            rw [sq, lintegral_mul_const'' _ (by
              have hsq_m : Measurable (fun p' : PhasePoint × ℝ => (G p'.2 p'.1) ^ 2) :=
                hG_joint.pow_const 2
              exact (hsq_m.lintegral_prod_left'.pow_const _).aemeasurable)]
    -- Bound `Φ t'` for `t' ∈ J` with `t' ≠ t` by `√M * min(q / lam², (√(q*lam) * |t-t'| * √|t-t'|)⁻¹)`.
    have hΦ_le : ∀ t' ∈ J, t' ≠ t →
        Φ t' ≤ ENNReal.ofReal (Real.sqrt M) *
          ENNReal.ofReal (min (q / lam ^ 2)
            ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
      intro t' ht'J hne
      have ht' : t' ∈ Icc (-B.Tbar) B.T := hJ_sub ht'J
      have hG2_eq : ∀ z : PhasePoint, (G t' z) ^ 2 =
          ENNReal.ofReal (((lam + ‖(move B data.field t' z).1 - Zpos t'‖) ^ 4)⁻¹) := fun z => by
        dsimp only [G, BIntegrand]
        rw [sq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [← mul_inv, ← pow_add]
      have hint_eq : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt =
          ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal (((lam + ‖(move B data.field t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0 := by
        simp_rw [hG2_eq]
        exact lintegral_withDensity_eq_lintegral_mul _ hHt_meas (by
          have hpos_m : Measurable (fun z : PhasePoint => (move B data.field t' z).1) :=
            measurable_fst.comp (move_mp data t').measurable
          exact ENNReal.measurable_ofReal.comp
            (((measurable_const.add (hpos_m.sub measurable_const).norm).pow_const 4).inv))
      -- Bound 1 (mass bound): `≤ M * q² / lam⁴`.
      have hb1 : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤ ENNReal.ofReal (M * (q / lam ^ 2) ^ 2) := by
        rw [hint_eq]
        calc ∫⁻ z : PhasePoint,
              H t z * ENNReal.ofReal (((lam + ‖(move B data.field t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0
            ≤ ∫⁻ z : PhasePoint, H t z * ENNReal.ofReal ((lam ^ 4)⁻¹) ∂μ0 := by
              refine lintegral_mono fun z => ?_
              gcongr
              exact le_add_of_nonneg_right (norm_nonneg _)
          _ = (∫⁻ z : PhasePoint, H t z ∂μ0) * ENNReal.ofReal ((lam ^ 4)⁻¹) :=
              lintegral_mul_const _ hHt_meas
          _ ≤ ENNReal.ofReal (unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2) *
                ENNReal.ofReal ((lam ^ 4)⁻¹) := by
              gcongr; exact WIntegrand_mass_le data ht hC3 hp hq Xpos Xvel
          _ ≤ ENNReal.ofReal (M * (q / lam ^ 2) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hM1 : unitBallVolumeR3 ^ 2 * C3 ^ 6 ≤ M := le_max_left _ _
              have : unitBallVolumeR3 ^ 2 * C3 ^ 6 * q ^ 2 * (lam ^ 4)⁻¹ =
                  (unitBallVolumeR3 ^ 2 * C3 ^ 6) * (q / lam ^ 2) ^ 2 := by
                field_simp [ne_of_gt hlam]
              rw [this]
              exact mul_le_mul_of_nonneg_right hM1 (by positivity)
      -- Bound 2 (two-time density + 3D integral): `≤ M / (q * lam * |t - t'|³)`.
      have hb2 : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤
          ENNReal.ofReal (M * ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2) := by
        rw [hint_eq]
        have hh_m : Measurable (fun y : R3 => ENNReal.ofReal (((lam + ‖y - Zpos t'‖) ^ 4)⁻¹)) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_const.add (measurable_id.sub measurable_const).norm).pow_const 4).inv)
        calc ∫⁻ z : PhasePoint,
              H t z * ENNReal.ofReal (((lam + ‖(move B data.field t' z).1 - Zpos t'‖) ^ 4)⁻¹) ∂μ0
            ≤ ENNReal.ofReal ((15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                (q * |t - t'| ^ 3)) *
                ∫⁻ y : R3, ENNReal.ofReal (((lam + ‖y - Zpos t'‖) ^ 4)⁻¹) :=
              WIntegrand_two_time_le data ht ht' hne.symm hC3 hp hq Xpos Xvel hh_m
          _ ≤ ENNReal.ofReal ((15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                (q * |t - t'| ^ 3)) * ENNReal.ofReal (17 * unitBallVolumeR3 / lam) := by
              gcongr; exact lintegral_inv_add_norm_pow_four_le hlam (Zpos t')
          _ ≤ ENNReal.ofReal (M * ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by have := unitBallVolumeR3_pos; positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hd_pos : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
              have hM2 : 17 * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3 ≤ M :=
                le_max_right _ _
              have hsq_id : ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) ^ 2 =
                  (q * lam * |t - t'| ^ 3)⁻¹ := by
                rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]
                congr 1
              rw [hsq_id]
              have hrew : (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 * C3 ^ 3 /
                    (q * |t - t'| ^ 3) * (17 * unitBallVolumeR3 / lam) =
                  (17 * (15 / 14 : ℝ) ^ 3 * unitBallVolumeR3 ^ 2 * C3 ^ 3) *
                    (q * lam * |t - t'| ^ 3)⁻¹ := by
                field_simp [ne_of_gt hq, ne_of_gt hlam, ne_of_gt hd_pos]
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hM2 (by positivity)
      -- Take square root of `min hb1 hb2`.
      have hmin : ∫⁻ z : PhasePoint, (G t' z) ^ 2 ∂μt ≤
          ENNReal.ofReal (M * (min (q / lam ^ 2)
            ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2) := by
        by_cases hcmp : q / lam ^ 2 ≤ (Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹
        · rw [min_eq_left hcmp]; exact hb1
        · rw [min_eq_right (le_of_not_ge hcmp)]; exact hb2
      have hmin_nn : 0 ≤ min (q / lam ^ 2)
          ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹) := by
        refine le_min (by positivity) (by positivity)
      calc Φ t'
          ≤ (ENNReal.ofReal (M * (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hmin (by norm_num)
        _ = ENNReal.ofReal ((M * (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) ^ 2) ^ (1 / 2 : ℝ)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        _ = ENNReal.ofReal (Real.sqrt M * min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
            congr 1
            rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hM_pos.le, Real.sqrt_sq hmin_nn]
        _ = ENNReal.ofReal (Real.sqrt M) * ENNReal.ofReal (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            ENNReal.ofReal_mul (Real.sqrt_nonneg M)
    -- Integrate `Φ` over `J` (ignoring `{t}` of measure zero).
    have hIntΦ : ∫⁻ t' in J, Φ t' ≤ ENNReal.ofReal (Real.sqrt M * (6 / lam)) := by
      have hae : ∀ᵐ t' ∂(volume.restrict J),
          Φ t' ≤ ENNReal.ofReal (Real.sqrt M) *
            ENNReal.ofReal (min (q / lam ^ 2)
              ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) := by
        have hne_ae : ∀ᵐ t' ∂(volume.restrict J), t' ≠ t :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem hJ_meas, hne_ae] with t' ht'J hne
        exact hΦ_le t' ht'J hne
      calc ∫⁻ t' in J, Φ t'
          ≤ ∫⁻ t' in J, ENNReal.ofReal (Real.sqrt M) *
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            lintegral_mono_ae hae
        _ ≤ ∫⁻ t' : ℝ, ENNReal.ofReal (Real.sqrt M) *
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            setLIntegral_le_lintegral J _
        _ = ENNReal.ofReal (Real.sqrt M) * ∫⁻ t' : ℝ,
              ENNReal.ofReal (min (q / lam ^ 2)
                ((Real.sqrt (q * lam) * (|t - t'| * Real.sqrt |t - t'|))⁻¹)) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (Real.sqrt M) * ENNReal.ofReal (6 / lam) := by
            gcongr; exact lintegral_min_WB2_le hlam hq t
        _ = ENNReal.ofReal (Real.sqrt M * (6 / lam)) :=
            (ENNReal.ofReal_mul (Real.sqrt_nonneg M)).symm
    calc ENNReal.ofReal (lam / b) ^ 2 *
            ∫⁻ t₁ in J, ∫⁻ t₂ in J, ∫⁻ z : PhasePoint, G t₁ z * G t₂ z ∂μt
        ≤ ENNReal.ofReal (lam / b) ^ 2 * (∫⁻ t' in J, Φ t') ^ 2 := by gcongr
      _ ≤ ENNReal.ofReal (lam / b) ^ 2 * (ENNReal.ofReal (Real.sqrt M * (6 / lam))) ^ 2 := by
          gcongr
      _ = ENNReal.ofReal (C_WB2 C3 / b ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hC_eq : C_WB2 C3 = 36 * M := rfl
          rw [hC_eq, mul_pow, Real.sq_sqrt hM_pos.le]
          field_simp [ne_of_gt hlam, ne_of_gt hb]; ring
  calc ∫⁻ t in J, ∫⁻ z : PhasePoint,
        H t z * (BTest J b lam (fun s => (move B data.field s z).1) Zpos) ^ 2 ∂μ0
      ≤ ∫⁻ _ in J, ENNReal.ofReal (C_WB2 C3 / b ^ 2) :=
        setLIntegral_mono' hJ_meas hinner
    _ = ENNReal.ofReal (C_WB2 C3 / b ^ 2) * volume J := by simp

end
end NewtonI.TwoChords
