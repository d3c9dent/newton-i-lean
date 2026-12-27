import NewtonI.Binary.Risk
import NewtonI.TV.Density

/-! Lifting the first-traverse bound to the actual product law. -/
open MeasureTheory Set Metric Function Filter
open scoped Topology ENNReal Classical
open CoulombR3.Section1
namespace NewtonI
open Particles Binary
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
variable {n : ℕ} {b M : ℝ}

namespace Binary.Setup
variable (D : Setup)

def clear (n : ℕ) (b M : ℝ) := {z : State n | ∀ i j, i ≠ j → select i j z ∉ D.risk b M}

theorem clear_meas (n : ℕ) (hb : 0 < b) (M : ℝ) : MeasurableSet (D.clear n b M) := by
  have e : D.clear n b M = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), select i j ⁻¹' (D.risk b M)ᶜ := by
    ext x; simp only [clear,mem_ofPred_eq,mem_iInter,mem_preimage,mem_compl_iff]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
    fun _ => ?_
  have hm : Measurable (select i j) := by
    apply Measurable.of_eval
    intro k
    fin_cases k
    · exact measurable_pi_apply i
    · exact measurable_pi_apply j
  exact hm (D.risk_meas hb M).compl

theorem clear_symm (n : ℕ) (b M : ℝ) : SymmetricEvent (D.clear n b M) := by
  have hp (x : State n) (σ : Perm n) (hx : x ∈ D.clear n b M) :
      permute σ x ∈ D.clear n b M :=
    fun i j hij => hx _ _ (σ.injective.ne hij)
  intro σ x
  exact ⟨fun h => permute_inv σ x ▸ hp _ σ.symm h,hp _ σ⟩
end Binary.Setup

namespace VP.Picard.Initial
variable (I : Initial)

theorem select_law {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (select i j) (I.iid n) (I.iid 2) := by
  let f : Fin 2 → Fin n := ![i,j]
  have h : Injective f := by
    intro a c ha
    fin_cases a <;> fin_cases c
    · rfl
    · exact (hij ha).elim
    · exact (hij ha.symm).elim
    · rfl
  have he : select i j = fun x k => x (f k) := by
    funext x k; fin_cases k <;> rfl
  rw [he]; exact product_project I.μ h

theorem iid_le_volume {A : Set (State n)} (ha : MeasurableSet A) :
    I.iid n A ≤ ENNReal.ofReal (I.F^n) * volume A := by
  change product I.initialDensity.law n A ≤ _
  rw [I.initialDensity.product_density,withDensity_apply _ ha]
  apply (setLIntegral_mono' (g:=fun _ => ENNReal.ofReal (I.F^n)) ha
    (fun x _ => ENNReal.ofReal_le_ofReal (show I.initialDensity.tensor x ≤ I.F^n from
      calc
        _ ≤ ∏ _i : Fin n, I.F := Finset.prod_le_prod₀ (fun i _ => I.nn (x i)) (fun i _ => I.F_le (x i))
        _ = I.F^n := by simp))).trans
  rw [setLIntegral_const]

def supportBound := 1 + |I.full.c₀|
lemma supportBound_pos : 0 < I.supportBound := by unfold supportBound; positivity
theorem supportBound_le {z : PhasePoint} (hz : I.p z ≠ 0) : ‖z‖ ≤ I.supportBound := by
  have h := I.full.support 0 ⟨le_rfl,I.T_pos.le⟩ z (by rwa [I.full_initial])
  rw [Prod.norm_def,supportBound]
  apply max_le <;> linarith [norm_nonneg z.1,norm_nonneg z.2,le_abs_self I.full.c₀]

def valid (n : ℕ) := safe (n:=n) 0 ∩ {z : State n | ∀ i, 0 < I.p (z i)}
lemma valid_meas (n : ℕ) : MeasurableSet (I.valid n) := by
  have he : {z : State n | ∀ i, 0 < I.p (z i)} = ⋂ i, {z : State n | 0 < I.p (z i)} := by
    ext z; simp
  rw [valid,he]
  exact (open_safe _).measurableSet.inter (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (I.smooth.continuous.measurable.comp (measurable_pi_apply i)))
lemma valid_symm (n : ℕ) : SymmetricEvent (I.valid n) := by
  have hp (x : State n) (σ : Perm n) (hx : x ∈ I.valid n) : permute σ x ∈ I.valid n :=
    ⟨fun i j hij => hx.1 _ _ (σ.injective.ne hij),fun i => hx.2 (σ i)⟩
  intro σ x
  exact ⟨fun h => permute_inv σ x ▸ hp _ σ.symm h,hp _ σ⟩
lemma ae_valid (n : ℕ) : ∀ᵐ x ∂I.iid n, x ∈ I.valid n :=
  (I.ae_distinct n).and (I.iid_positive n)

def binaryCost (B : NewtonBackground) := I.F^2 * riskConst B I.supportBound
lemma binaryCost_nn (B : NewtonBackground) : 0 ≤ I.binaryCost B :=
  mul_nonneg (sq_nonneg _) (riskConst_nn _ _)

theorem binary_probability (hn : 0 < n) (D : Setup) (hs : D.S = Pair.scale n)
    (hb : 2 ≤ b) (hR : D.R = threshold b) :
    (I.iid n).real (I.valid n ∩ D.clear n b I.supportBound)ᶜ ≤ I.binaryCost D.B / b^18 := by
  have hb' : 0 < b := by linarith
  let A (i j : Fin n) := select i j ⁻¹' D.risk b I.supportBound
  have hr : MeasurableSet (D.risk b I.supportBound) := D.risk_meas hb' _
  have hp := I.binaryCost_nn D.B
  have h (i j : Fin n) (hij : i ≠ j) : (I.iid n).real (A i j) ≤
      I.binaryCost D.B * D.S^6 / b^18 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    unfold A
    rw [(I.select_law hij).measure_preimage hr.nullMeasurableSet]
    apply (I.iid_le_volume hr).trans
    apply (mul_le_mul_right (D.risk_volume hb hR I.supportBound_pos) _).trans
    rw [← ENNReal.ofReal_mul (sq_nonneg _),binaryCost]
    apply le_of_eq; congr 1; ring
  have he : (D.clear n b I.supportBound)ᶜ =
      {x | ∃ i j, i ≠ j ∧ x ∈ A i j} := by ext x; simp [A,Setup.clear]
  have hle : I.iid n (I.valid n ∩ D.clear n b I.supportBound)ᶜ ≤
      I.iid n (D.clear n b I.supportBound)ᶜ := by
    apply measure_mono_ae
    filter_upwards [I.ae_valid n] with x hx hbad using fun hclear => hbad ⟨hx,hclear⟩
  apply (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans
  rw [he]
  apply (I.union_pairs (by positivity) h).trans
  apply le_of_eq
  rw [hs]
  calc
    _ = (n*(Pair.scale n)^3)^2 * (I.binaryCost D.B / b^18) := by ring
    _ = _ := by rw [Pair.scale_norm hn,one_pow,one_mul]

end VP.Picard.Initial
end
end NewtonI
