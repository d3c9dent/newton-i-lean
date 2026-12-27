import CoulombR3.Section1.Probe

/-! The attractive field and the product sample, Newton-I (A), (B).
Adapted from CoulombR3.Section1.Probe. The common R3, phase space and
Lebesgue density are shared. The Poisson equation has the opposite sign. -/
open MeasureTheory ProbabilityTheory Set CoulombR3.Section1
namespace NewtonI
noncomputable def gravity (x : R3) := -coulombK x
lemma norm_gravity (x : R3) : ‖gravity x‖ = (‖x‖ ^ 2)⁻¹ := by
  rw [gravity, norm_neg, norm_coulombK]
lemma gravity_neg (x : R3) : gravity (-x) = -gravity x := by
  simp [gravity, coulombK_neg]
@[simp] lemma gravity_zero : gravity 0 = 0 := by simp [gravity, coulombK]

/-- A fixed Vlasov--Poisson background on `[0,T]`.

The field `E` is continuous, bounded by `Emax` and spatial-Lipschitz with constant `L0`;
it is self-consistent with the densities `f t`.  The densities `f t` are nonnegative,
uniformly bounded and uniformly Lipschitz in phase space with constant `Cf`, supported in
the ball `‖x‖ + ‖v‖ ≤ C0`, and are probability densities for every `t ∈ [0,T]`.

The flow `Φ` is measurable in phase space for every time and satisfies the characteristic
integral equations `(eq:modified)` with initial time `0`; it transports the initial density
`f 0` to `f t`. -/
structure NewtonBackground where
  T : ℝ
  hT : 0 < T
  hT_le_one : T ≤ 1
  L0 : ℝ
  hL0 : 0 ≤ L0
  C0 : ℝ
  hC0 : 1 ≤ C0
  Emax : ℝ
  hEmax : 0 ≤ Emax
  E : ℝ → R3 → R3
  f : ℝ → PhasePoint → ℝ
  Cf : ℝ
  hCf : 0 < Cf
  hE_cont : ContinuousOn (Function.uncurry E) (Icc (0 : ℝ) T ×ˢ (Set.univ : Set R3))
  hE_bound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : R3, ‖E t x‖ ≤ Emax
  hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : R3, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖
  hE_bound_global : ∀ t : ℝ, ∀ x : R3, ‖E t x‖ ≤ Emax
  hE_lip_global : ∀ t : ℝ, ∀ x y : R3, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖
  hE_self : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : R3,
    Integrable (fun z : PhasePoint => f t z • gravity (x - z.1)) volume ∧
    E t x = ∫ z, f t z • gravity (x - z.1)
  hf_meas : ∀ t, Measurable (f t)
  hf_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : PhasePoint, 0 ≤ f t z
  hf_bound : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : PhasePoint, f t z ≤ Cf
  hf_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ z₁ z₂ : PhasePoint,
    |f t z₁ - f t z₂| ≤ Cf * ‖z₁ - z₂‖
  hf_support : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : PhasePoint, f t z ≠ 0 →
    ‖z.1‖ + ‖z.2‖ ≤ C0
  hf_prob : ∀ t ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (phaseDensity (f t))
  Φ : ℝ → PhasePoint → PhasePoint
  hΦ_meas : ∀ t, Measurable (Φ t)
  hΦ_joint : Measurable (fun p : ℝ × PhasePoint => Φ p.1 p.2)
  hΦ_ode_pos : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : PhasePoint,
    (Φ t z).1 - z.1 = ∫ s in (0 : ℝ)..t, (Φ s z).2
  hΦ_ode_vel : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : PhasePoint,
    (Φ t z).2 - z.2 = ∫ s in (0 : ℝ)..t, E s (Φ s z).1
  hΦ_cont_pos : ∀ z : PhasePoint,
    ContinuousOn (fun t => (Φ t z).1) (Icc (0 : ℝ) T)
  hΦ_cont_vel : ∀ z : PhasePoint,
    ContinuousOn (fun t => (Φ t z).2) (Icc (0 : ℝ) T)
  hΦ_transport : ∀ t ∈ Icc (0 : ℝ) T,
    Measure.map (Φ t) (phaseDensity (f 0)) = phaseDensity (f t)

/-- The ODE integral equations force `Φ 0 = id`. -/
lemma NewtonBackground.Phi_zero (B : NewtonBackground) (z : PhasePoint) : B.Φ 0 z = z := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) B.T := ⟨le_rfl, B.hT.le⟩
  have hpos := B.hΦ_ode_pos 0 h0 z
  have hvel := B.hΦ_ode_vel 0 h0 z
  simp only [intervalIntegral.integral_same, sub_eq_zero] at hpos hvel
  exact Prod.ext hpos hvel

/-- A sample of `N` independent initial phase points with common law `f 0`, on a
probability space `(Ω, P)`. -/
structure NewtonSample (B : NewtonBackground) (N : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  P : Measure Ω
  hP : IsProbabilityMeasure P
  Z : Fin N → Ω → PhasePoint
  hZ_meas : ∀ j, Measurable (Z j)
  hZ_iIndep : iIndepFun Z P
  hZ_law : ∀ j, Measure.map (Z j) P = phaseDensity (B.f 0)

namespace NewtonSample

variable {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The position `Y_j(t,ω) = (Φ t (Z j ω)).1` of characteristic `j`. -/
noncomputable def Y (S : NewtonSample B N Ω) (j : Fin N) (t : ℝ) : Ω → R3 :=
  fun ω => (B.Φ t (S.Z j ω)).1

/-- The velocity `U_j(t,ω) = (Φ t (Z j ω)).2` of characteristic `j`. -/
noncomputable def U (S : NewtonSample B N Ω) (j : Fin N) (t : ℝ) : Ω → R3 :=
  fun ω => (B.Φ t (S.Z j ω)).2

/-- `Y_j(t,·)` is measurable. -/
lemma measurable_Y (S : NewtonSample B N Ω) (j : Fin N) (t : ℝ) :
    Measurable (S.Y j t) := by
  unfold Y
  exact measurable_fst.comp ((B.hΦ_meas t).comp (S.hZ_meas j))

/-- `U_j(t,·)` is measurable. -/
lemma measurable_U (S : NewtonSample B N Ω) (j : Fin N) (t : ℝ) :
    Measurable (S.U j t) := by
  unfold U
  exact measurable_snd.comp ((B.hΦ_meas t).comp (S.hZ_meas j))

/-- The position characteristic is continuous in time. -/
lemma continuousOn_Y (S : NewtonSample B N Ω) (j : Fin N) (ω : Ω) :
    ContinuousOn (fun t => S.Y j t ω) (Icc (0 : ℝ) B.T) :=
  B.hΦ_cont_pos (S.Z j ω)

/-- The velocity characteristic is continuous in time. -/
lemma continuousOn_U (S : NewtonSample B N Ω) (j : Fin N) (ω : Ω) :
    ContinuousOn (fun t => S.U j t ω) (Icc (0 : ℝ) B.T) :=
  B.hΦ_cont_vel (S.Z j ω)

/-- Integral equation for the position characteristic. -/
lemma Y_sub (S : NewtonSample B N Ω) (j : Fin N) (ω : Ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) :
    S.Y j t ω - (S.Z j ω).1 = ∫ s in (0 : ℝ)..t, S.U j s ω := by
  simpa [Y, U] using B.hΦ_ode_pos t ht (S.Z j ω)

/-- Integral equation for the velocity characteristic. -/
lemma U_sub (S : NewtonSample B N Ω) (j : Fin N) (ω : Ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) :
    S.U j t ω - (S.Z j ω).2 = ∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω) := by
  simpa [U, Y] using B.hΦ_ode_vel t ht (S.Z j ω)

/-- Joint measurability of the position characteristic in `(t,ω)`. -/
lemma measurable_Y_joint (S : NewtonSample B N Ω) (j : Fin N) :
    Measurable (fun p : ℝ × Ω => S.Y j p.1 p.2) := by
  have hZ : Measurable (fun p : ℝ × Ω => S.Z j p.2) :=
    (S.hZ_meas j).comp measurable_snd
  have hp : Measurable (fun p : ℝ × Ω => (p.1, S.Z j p.2)) := measurable_fst.prodMk hZ
  exact measurable_fst.comp (B.hΦ_joint.comp hp)

/-- Joint measurability of the velocity characteristic in `(t,ω)`. -/
lemma measurable_U_joint (S : NewtonSample B N Ω) (j : Fin N) :
    Measurable (fun p : ℝ × Ω => S.U j p.1 p.2) := by
  have hZ : Measurable (fun p : ℝ × Ω => S.Z j p.2) :=
    (S.hZ_meas j).comp measurable_snd
  have hp : Measurable (fun p : ℝ × Ω => (p.1, S.Z j p.2)) := measurable_fst.prodMk hZ
  exact measurable_snd.comp (B.hΦ_joint.comp hp)

/-- Postcomposition of independent initial points by a measurable map gives an i.i.d. family. -/
lemma iIndepFun_comp (S : NewtonSample B N Ω) {β : Type*} [MeasurableSpace β]
    (f : PhasePoint → β) (hf : Measurable f) :
    iIndepFun (fun j => f ∘ S.Z j) S.P :=
  S.hZ_iIndep.comp (fun _ => f) (fun _ => hf)

/-- Postcomposition of the initial points by a measurable map yields identically
distributed variables. -/
lemma identDistrib_comp (S : NewtonSample B N Ω) {β : Type*} [MeasurableSpace β]
    (f : PhasePoint → β) (hf : Measurable f) (j j' : Fin N) :
    IdentDistrib (f ∘ S.Z j) (f ∘ S.Z j') S.P S.P := by
  refine ⟨(hf.comp (S.hZ_meas j)).aemeasurable, (hf.comp (S.hZ_meas j')).aemeasurable, ?_⟩
  rw [← Measure.map_map hf (S.hZ_meas j), ← Measure.map_map hf (S.hZ_meas j'),
    S.hZ_law j, S.hZ_law j']

/-- Each initial phase point lies in the background's compact support almost surely. -/
lemma ae_mem_support (S : NewtonSample B N Ω) (j : Fin N) :
    ∀ᵐ ω ∂S.P, ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0 := by
  let support : Set PhasePoint := {z | ‖z.1‖ + ‖z.2‖ ≤ B.C0}
  have hs : MeasurableSet support :=
    measurableSet_le (measurable_fst.norm.add measurable_snd.norm) measurable_const
  have hzero : phaseDensity (B.f 0) supportᶜ = 0 := by
    rw [phaseDensity, withDensity_apply _ hs.compl]
    refine setLIntegral_eq_zero hs.compl (fun z hz => ?_)
    have hnot : ¬ ‖z.1‖ + ‖z.2‖ ≤ B.C0 := by simpa [support] using hz
    have hf0 : B.f 0 z = 0 := by
      by_contra h
      have hmem := B.hf_support 0 ⟨le_rfl, B.hT.le⟩ z h
      exact hnot hmem
    simp [hf0]
  rw [ae_iff]
  have hpre : S.P ((S.Z j) ⁻¹' supportᶜ) = 0 := by
    have hmap : Measure.map (S.Z j) S.P supportᶜ = 0 := by
      rw [S.hZ_law j, hzero]
    rw [Measure.map_apply (S.hZ_meas j) hs.compl] at hmap
    exact hmap
  simpa [support, Set.preimage_compl, Set.compl_setOf, not_le] using hpre

/-- The event that all sample points lie in the compact support has probability one. -/
lemma ae_all_mem_support (S : NewtonSample B N Ω) :
    ∀ᵐ ω ∂S.P, ∀ j : Fin N, ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0 := by
  rw [ae_all_iff]
  exact S.ae_mem_support

/-- If `N > 0`, the initial density `f 0` is a probability measure, as follows from the
sample law and `P` being a probability measure. -/
lemma isProbabilityMeasure_phaseDensity_zero (S : NewtonSample B N Ω) (hN : 0 < N) :
    IsProbabilityMeasure (phaseDensity (B.f 0)) := by
  let j : Fin N := ⟨0, hN⟩
  rw [← S.hZ_law j, Measure.isProbabilityMeasure_map_iff (S.hZ_meas j).aemeasurable]
  exact S.hP

/-- For `t ∈ [0,T]`, the density `f t` is a probability measure, as follows from the
transport of `f 0` by the flow. -/
lemma isProbabilityMeasure_phaseDensity (S : NewtonSample B N Ω) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    IsProbabilityMeasure (phaseDensity (B.f t)) := by
  rw [← B.hΦ_transport t ht,
    Measure.isProbabilityMeasure_map_iff (B.hΦ_meas t).aemeasurable]
  exact S.isProbabilityMeasure_phaseDensity_zero hN

end NewtonSample
namespace NewtonSample

variable {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The joint law of `(Y_j(t), U_j(t))` is the phase-space density `f t`. -/
lemma law_at_time (S : NewtonSample B N Ω) (j : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) :
    Measure.map (fun ω => (S.Y j t ω, S.U j t ω)) S.P = phaseDensity (B.f t) := by
  change Measure.map ((fun z : PhasePoint => B.Φ t z) ∘ S.Z j) S.P = phaseDensity (B.f t)
  rw [← Measure.map_map (B.hΦ_meas t) (S.hZ_meas j), S.hZ_law j, B.hΦ_transport t ht]

/-- A measurable set has `phaseDensity`-measure at most `Cf` times its Lebesgue measure. -/
lemma phaseDensity_apply_le (B : NewtonBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    {s : Set PhasePoint} (hs : MeasurableSet s) :
    phaseDensity (B.f t) s ≤ ENNReal.ofReal B.Cf * volume s := by
  rw [phaseDensity, withDensity_apply _ hs]
  have hmono : (∫⁻ z in s, ENNReal.ofReal (B.f t z)) ≤
      ∫⁻ _z in s, ENNReal.ofReal B.Cf :=
    setLIntegral_mono' hs (fun z _ => ENNReal.ofReal_le_ofReal (B.hf_bound t ht z))
  rw [setLIntegral_const] at hmono
  exact hmono

end NewtonSample
end NewtonI
