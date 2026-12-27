import NewtonI.Bulk.Event
import NewtonI.PathIntegrals
import CoulombR3.Section2.FanCatalogExpectation

/-! Newton-I §3.5. Adapted from the Fan proofs in CoulombR3.Section2.
The new tests use Newtonian characteristics, with the shared FanWalk and FanCandidate. -/
open Set MeasureTheory ProbabilityTheory NewtonI
open scoped BigOperators Classical ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200

private theorem fan_pi_last_lintegral {k : ℕ} (μ : Measure PhasePoint)
    [IsProbabilityMeasure μ] {f : (Fin (k + 1) → PhasePoint) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.pi (fun _ : Fin (k + 1) => μ)) =
      ∫⁻ w, ∫⁻ z, f (Fin.insertNth (Fin.last k) w z)
        ∂(Measure.pi (fun _ : Fin k => μ)) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => PhasePoint) (Fin.last k)
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k)
  have hg : Measurable (fun p => f (e.symm p)) := hf.comp e.symm.measurable
  have hmap := lintegral_map (μ := Measure.pi (fun _ : Fin (k + 1) => μ)) hg he.measurable
  rw [he.map_eq] at hmap
  rw [lintegral_prod _ hg.aemeasurable] at hmap
  simpa [e] using hmap.symm

/-- Products with a new last test. The last internal label is exposed as a
coordinate rather than absorbed into an endpoint. -/
private noncomputable def fanWProduct (B : NewtonExtended) (J : Set ℝ) (C : ℝ)
    (X V Y U : ℝ → R3) :
    ∀ k : ℕ, (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin k → PhasePoint) → ℝ≥0∞
  | 0, p, q, _ => WTest J C (p 0) (q 0) X V Y U
  | k + 1, p, q, z =>
      let Z := fun t => (B.Ψ 0 t (z (Fin.last k))).1
      let W := fun t => (B.Ψ 0 t (z (Fin.last k))).2
      fanWProduct B J C X V Z W k (fun i => p i.castSucc) (fun i => q i.castSucc)
        (fun i => z i.castSucc) *
      WTest J C (p (Fin.last (k + 1))) (q (Fin.last (k + 1))) Z W Y U

private theorem fanWProduct_measurable (B : NewtonExtended) (J : Set ℝ) (C : ℝ)
    {α : Type*} [MeasurableSpace α]
    {X V Y U : α → ℝ → R3}
    (hX : Measurable (fun a : α × ℝ => X a.1 a.2))
    (hV : Measurable (fun a : α × ℝ => V a.1 a.2))
    (hY : Measurable (fun a : α × ℝ => Y a.1 a.2))
    (hU : Measurable (fun a : α × ℝ => U a.1 a.2)) :
    ∀ (k : ℕ) (p q : Fin (k + 1) → ℝ) (z : α → Fin k → PhasePoint),
      Measurable z → Measurable (fun a => fanWProduct B J C (X a) (V a) (Y a) (U a) k p q (z a)) := by
  intro k
  induction k generalizing Y U with
  | zero =>
    intro p q z _
    exact fan_WTest_measurable J C (p 0) (q 0) hX hV hY hU
  | succ k ih =>
    intro p q z hz
    let Z (a : α) (t : ℝ) := (B.Ψ 0 t (z a (Fin.last k))).1
    let W (a : α) (t : ℝ) := (B.Ψ 0 t (z a (Fin.last k))).2
    have hm : Measurable (fun a : α × ℝ => B.Ψ 0 a.2 (z a.1 (Fin.last k))) :=
      B.hΨ0_joint_meas.comp (measurable_snd.prodMk
        (((measurable_pi_apply (Fin.last k)).comp hz).comp measurable_fst))
    have hZ : Measurable (fun a : α × ℝ => Z a.1 a.2) := measurable_fst.comp hm
    have hW : Measurable (fun a : α × ℝ => W a.1 a.2) := measurable_snd.comp hm
    have hz' : Measurable (fun a (i : Fin k) => z a i.castSucc) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp hz
    exact (ih hZ hW _ _ _ hz').mul
      (fan_WTest_measurable J C _ _ hZ hW hY hU)

private theorem fanWProduct_lintegral (B : NewtonExtended) (J : Set ℝ) (C : ℝ)
    {X V Y U : ℝ → R3} (hX : Measurable X) (hV : Measurable V)
    (hY : Measurable Y) (hU : Measurable U) (k : ℕ) (p q : Fin (k + 1) → ℝ) :
    ∫⁻ z, fanWProduct B J C X V Y U k p q z
        ∂(Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))) =
      B.pathExpectation J C X V Y U k p q := by
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  induction k generalizing Y U with
  | zero =>
    simp only [fanWProduct, NewtonExtended.pathExpectation, lintegral_const,
      measure_univ, mul_one]
  | succ k ih =>
    have hm := fanWProduct_measurable B J C (α := Fin (k + 1) → PhasePoint)
      (X := fun _ => X) (V := fun _ => V) (Y := fun _ => Y) (U := fun _ => U)
      (hX.comp measurable_snd) (hV.comp measurable_snd)
      (hY.comp measurable_snd) (hU.comp measurable_snd) (k + 1) p q id measurable_id
    change Measurable (fun a => fanWProduct B J C X V Y U (k + 1) p q a) at hm
    change (∫⁻ z, fanWProduct B J C X V Y U (k + 1) p q z
      ∂(Measure.pi (fun _ : Fin (k + 1) => μ))) = _
    rw [fan_pi_last_lintegral μ hm, NewtonExtended.pathExpectation]
    congr 1
    funext w
    let Z := fun t => (B.Ψ 0 t w).1
    let W := fun t => (B.Ψ 0 t w).2
    have hflow : Measurable (fun t => B.Ψ 0 t w) :=
      B.hΨ0_joint_meas.comp (measurable_id.prodMk measurable_const)
    have hZm : Measurable Z := measurable_fst.comp hflow
    have hWm : Measurable W := measurable_snd.comp hflow
    have hinner := fanWProduct_measurable B J C (α := Fin k → PhasePoint)
      (X := fun _ => X) (V := fun _ => V) (Y := fun _ => Z) (U := fun _ => W)
      (hX.comp measurable_snd) (hV.comp measurable_snd)
      (hZm.comp measurable_snd) (hWm.comp measurable_snd) k
      (fun i => p i.castSucc) (fun i => q i.castSucc) id measurable_id
    have hprefix (z : Fin k → PhasePoint) :
        (fun i : Fin k => Fin.insertNth (α := fun _ => PhasePoint) (Fin.last k) w z i.castSucc) = z := by
      funext i
      have hi := Fin.insertNth_apply_succAbove (α := fun _ => PhasePoint) (Fin.last k) w z i
      simpa only [Fin.succAbove_last] using hi
    simp only [fanWProduct, Fin.insertNth_apply_same, hprefix]
    change Measurable (fun z => fanWProduct B J C X V Z W k
      (fun i => p i.castSucc) (fun i => q i.castSucc) z) at hinner
    rw [lintegral_mul_const _ hinner]
    exact congrArg (· * _) (ih hZm hWm _ _)


/-- The fixed-scale event that every edge of the path has a large test.
The internal coordinate order is the same as for `fanWProduct`. -/
def pull_FanLargePath (B : NewtonExtended) (J : Set ℝ) (C : ℝ) (b : ℝ)
    (X V Y U : ℝ → R3) :
    ∀ k : ℕ, (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin k → PhasePoint) → Prop
  | 0, p, q, _ => ENNReal.ofReal ((b ^ 2)⁻¹) ≤ WTest J C (p 0) (q 0) X V Y U
  | k + 1, p, q, z =>
      let Z := fun t => (B.Ψ 0 t (z (Fin.last k))).1
      let W := fun t => (B.Ψ 0 t (z (Fin.last k))).2
      pull_FanLargePath B J C b X V Z W k (fun i => p i.castSucc) (fun i => q i.castSucc)
        (fun i => z i.castSucc) ∧
      ENNReal.ofReal ((b ^ 2)⁻¹) ≤
        WTest J C (p (Fin.last (k + 1))) (q (Fin.last (k + 1))) Z W Y U

private theorem fanLargePath_one_le (B : NewtonExtended) (J : Set ℝ) (C : ℝ)
    {b : ℝ} (hb : 0 < b) {X V Y U : ℝ → R3}
    (k : ℕ) (p q : Fin (k + 1) → ℝ) (z : Fin k → PhasePoint)
    (h : pull_FanLargePath B J C b X V Y U k p q z) :
    1 ≤ ENNReal.ofReal (b ^ (2 * (k + 1))) * fanWProduct B J C X V Y U k p q z := by
  have htest {w : ℝ≥0∞} (hw : ENNReal.ofReal ((b ^ 2)⁻¹) ≤ w) :
      1 ≤ ENNReal.ofReal (b ^ 2) * w := by
    have hh := mul_le_mul_of_nonneg_left hw (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (b ^ 2) from bot_le)
    simpa only [← ENNReal.ofReal_mul (sq_nonneg b), mul_inv_cancel₀ (pow_ne_zero _ hb.ne'),
      ENNReal.ofReal_one] using hh
  induction k generalizing Y U with
  | zero => simpa [fanWProduct] using htest h
  | succ k ih =>
    obtain ⟨hp, hw⟩ := h
    have hh := mul_le_mul' (ih _ _ _ hp) (htest hw)
    rw [one_mul] at hh
    simpa only [fanWProduct, show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega,
      pow_add, ENNReal.ofReal_mul (pow_nonneg hb.le _), mul_mul_mul_comm] using hh

/-- For fixed edge scales, the Borel path estimate reduces to the iterated
large-test moment. A bound on the integral controls the outer measure even
before measurability of the path event is used. -/
theorem pull_fan_large_path_probability (B : NewtonExtended) (J : Set ℝ) (C : ℝ)
    {b : ℝ} (hb : 0 < b) {X V Y U : ℝ → R3}
    (hX : Measurable X) (hV : Measurable V) (hY : Measurable Y) (hU : Measurable U)
    (k : ℕ) (p q : Fin (k + 1) → ℝ) :
    (Measure.pi (fun _ : Fin k => phaseDensity (B.f 0)))
        {z | pull_FanLargePath B J C b X V Y U k p q z} ≤
      ENNReal.ofReal (b ^ (2 * (k + 1))) * B.pathExpectation J C X V Y U k p q := by
  let P := Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))
  let A := {z | pull_FanLargePath B J C b X V Y U k p q z}
  let g := fun z => fanWProduct B J C X V Y U k p q z
  let c := ENNReal.ofReal (b ^ (2 * (k + 1)))
  have hg : Measurable g := fanWProduct_measurable B J C (α := Fin k → PhasePoint)
    (X := fun _ => X) (V := fun _ => V) (Y := fun _ => Y) (U := fun _ => U)
    (hX.comp measurable_snd)
    (hV.comp measurable_snd) (hY.comp measurable_snd) (hU.comp measurable_snd) k p q id measurable_id
  have hsub : A ⊆ {z | 1 ≤ c * g z} :=
    fun z hz => fanLargePath_one_le B J C hb k p q z hz
  have hc : Measurable (fun z => c * g z) := measurable_const.mul hg
  have hm := mul_meas_ge_le_lintegral₀ (μ := P) hc.aemeasurable 1
  rw [one_mul, lintegral_const_mul _ hg] at hm
  change P A ≤ c * B.pathExpectation J C X V Y U k p q
  refine (measure_mono hsub).trans (hm.trans_eq ?_)
  exact congrArg (c * ·) (fanWProduct_lintegral B J C hX hV hY hU k p q)


/-- Sum the all-large class over one independent scale choice for every edge.
The uniform bound on the iterated moment can come from the two-endpoint
interaction estimate or the estimate for at least three edges. -/
theorem pull_fan_large_path_scale_union (B : NewtonExtended) (J : Set ℝ) (C : ℝ)
    {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) {X V Y U : ℝ → R3}
    (hX : Measurable X) (hV : Measurable V) (hY : Measurable Y) (hU : Measurable U)
    {ι : Type*} [Fintype ι] (k : ℕ) (p q : ι → ℝ)
    (hpath : ∀ a : Fin (k + 1) → ι,
      B.pathExpectation J C X V Y U k (p ∘ a) (q ∘ a) ≤ ENNReal.ofReal K) :
    (Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))).real
      (⋃ a : Fin (k + 1) → ι, {z | pull_FanLargePath B J C b X V Y U k (p ∘ a) (q ∘ a) z}) ≤
      (Fintype.card ι : ℝ) ^ (k + 1) * (b ^ (2 * (k + 1)) * K) := by
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let P := Measure.pi (fun _ : Fin k => μ)
  let A (a : Fin (k + 1) → ι) := {z | pull_FanLargePath B J C b X V Y U k (p ∘ a) (q ∘ a) z}
  have hn (a) : P.real (A a) ≤ b ^ (2 * (k + 1)) * K := by
    have ha := pull_fan_large_path_probability B J C hb hX hV hY hU k (p ∘ a) (q ∘ a)
    have hbound := ha.trans (mul_le_mul_of_nonneg_left (hpath a)
      (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (b ^ (2 * (k + 1))) from bot_le))
    rw [← ENNReal.ofReal_mul (pow_nonneg hb.le _)] at hbound
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hb.le _) hK))
  change P.real (⋃ a, A a) ≤ _
  calc
    _ ≤ ∑ a, P.real (A a) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _a : Fin (k + 1) → ι, b ^ (2 * (k + 1)) * K := Finset.sum_le_sum fun a _ => hn a
    _ = _ := by simp [nsmul_eq_mul]

theorem pull_pathExpectation_le_of_BTest_le
    (B : NewtonExtended) {J : Set ℝ} (hJ_meas : MeasurableSet J)
    (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 K : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0) (_hK : 0 ≤ K)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {k : ℕ} (hk : 1 ≤ k) {p q : Fin (k + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i)
    (hB : ∀ lam, lam ∈ Icc b 1 → BTest J b lam Xpos Zpos ≤ ENNReal.ofReal K) :
    B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q ≤
      ENNReal.ofReal (B.C_path C3 L R0 k * K) := by
  have hle := B.lemma_2_3_path hJ_meas hJ_sub hC3 hb hb1 hL hR0 hXpos hXvel hZpos hZvel
    hZ_lip hX_bdd hZ_bdd hk hp hq hq1 hpq
  have hsup : ⨆ lam, ⨆ (_ : lam ∈ Icc b 1), BTest J b lam Xpos Zpos ≤ ENNReal.ofReal K :=
    iSup₂_le hB
  have hCnn : 0 ≤ B.C_path C3 L R0 k := by
    unfold NewtonExtended.C_path
    exact mul_nonneg (B.C_WW_nonneg hC3) (pow_nonneg B.C_mixed_nonneg _)
  have hfac : 0 ≤ ENNReal.ofReal (B.C_path C3 L R0 k) := zero_le
  calc B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q
      ≤ ENNReal.ofReal (B.C_path C3 L R0 k) *
          ⨆ lam, ⨆ (_ : lam ∈ Icc b 1), BTest J b lam Xpos Zpos := hle
    _ ≤ ENNReal.ofReal (B.C_path C3 L R0 k) * ENNReal.ofReal K :=
        mul_le_mul_of_nonneg_left hsup hfac
    _ = ENNReal.ofReal (B.C_path C3 L R0 k * K) := by
        rw [← ENNReal.ofReal_mul hCnn]

end CoulombR3.Section2
