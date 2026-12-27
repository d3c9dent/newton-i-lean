import CoulombR3.Section1.Net

/-!
# Section 1.3: Uniform tests against independent characteristics

This file formalizes the interface of Section 1.3 (`s:probe`) of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*
and gives the precise statement of Proposition `p:test`.

The model consists of:

* `PhasePoint`, the phase space `ℝ³ × ℝ³`, and `phaseDensity f`, the Borel measure with
  density `f` with respect to Lebesgue measure;
* `VlasovBackground`, a fixed Vlasov--Poisson background: a bounded, spatial-Lipschitz,
  self-consistent field `E`, a family of probability densities `f t`, and a measurable
  characteristic flow `Φ` transporting `f 0` to `f t`;
* `CharacteristicSample`, a probability space carrying `N` independent phase points with
  common initial law `f 0`; the characteristics are `Y_j(t,ω) = (Φ t (Z j ω)).1` and
  `U_j(t,ω) = (Φ t (Z j ω)).2`;
* the deterministic probe quantities `r`, `b`, `d` of the paper;
* the predicate `probeGood`, which is precisely the conjunction of the bounds
  `(eq:count)`, `(eq:abs)`, `(eq:signed)` and `(eq:single)`;
* the theorem `proposition_1_3`, the statement of Proposition `p:test`.

The proof of the proposition is not carried out here (the only `sorry` in the file is the
body of `proposition_1_3`); the file provides a faithful and usable interface for it.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set

namespace CoulombR3
namespace Section1

universe u

/-- A point of phase space `ℝ³ × ℝ³`, written `(x,v)`. -/
abbrev PhasePoint := R3 × R3

/-- The Borel measure on phase space with density `f` with respect to Lebesgue measure. -/
noncomputable def phaseDensity (f : PhasePoint → ℝ) : Measure PhasePoint :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

/-- A fixed Vlasov--Poisson background on `[0,T]`.

The field `E` is continuous, bounded by `Emax` and spatial-Lipschitz with constant `L0`;
it is self-consistent with the densities `f t`.  The densities `f t` are nonnegative,
uniformly bounded and uniformly Lipschitz in phase space with constant `Cf`, supported in
the ball `‖x‖ + ‖v‖ ≤ C0`, and are probability densities for every `t ∈ [0,T]`.

The flow `Φ` is measurable in phase space for every time and satisfies the characteristic
integral equations `(eq:modified)` with initial time `0`; it transports the initial density
`f 0` to `f t`. -/
structure VlasovBackground where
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
    Integrable (fun z : PhasePoint => f t z • coulombK (x - z.1)) volume ∧
    E t x = ∫ z, f t z • coulombK (x - z.1)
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
lemma VlasovBackground.Phi_zero (B : VlasovBackground) (z : PhasePoint) : B.Φ 0 z = z := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) B.T := ⟨le_rfl, B.hT.le⟩
  have hpos := B.hΦ_ode_pos 0 h0 z
  have hvel := B.hΦ_ode_vel 0 h0 z
  simp only [intervalIntegral.integral_same, sub_eq_zero] at hpos hvel
  exact Prod.ext hpos hvel

/-- A sample of `N` independent initial phase points with common law `f 0`, on a
probability space `(Ω, P)`. -/
structure CharacteristicSample (B : VlasovBackground) (N : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  P : Measure Ω
  hP : IsProbabilityMeasure P
  Z : Fin N → Ω → PhasePoint
  hZ_meas : ∀ j, Measurable (Z j)
  hZ_iIndep : iIndepFun Z P
  hZ_law : ∀ j, Measure.map (Z j) P = phaseDensity (B.f 0)

namespace CharacteristicSample

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The position `Y_j(t,ω) = (Φ t (Z j ω)).1` of characteristic `j`. -/
noncomputable def Y (S : CharacteristicSample B N Ω) (j : Fin N) (t : ℝ) : Ω → R3 :=
  fun ω => (B.Φ t (S.Z j ω)).1

/-- The velocity `U_j(t,ω) = (Φ t (Z j ω)).2` of characteristic `j`. -/
noncomputable def U (S : CharacteristicSample B N Ω) (j : Fin N) (t : ℝ) : Ω → R3 :=
  fun ω => (B.Φ t (S.Z j ω)).2

/-- `Y_j(t,·)` is measurable. -/
lemma measurable_Y (S : CharacteristicSample B N Ω) (j : Fin N) (t : ℝ) :
    Measurable (S.Y j t) := by
  unfold Y
  exact measurable_fst.comp ((B.hΦ_meas t).comp (S.hZ_meas j))

/-- `U_j(t,·)` is measurable. -/
lemma measurable_U (S : CharacteristicSample B N Ω) (j : Fin N) (t : ℝ) :
    Measurable (S.U j t) := by
  unfold U
  exact measurable_snd.comp ((B.hΦ_meas t).comp (S.hZ_meas j))

/-- The position characteristic is continuous in time. -/
lemma continuousOn_Y (S : CharacteristicSample B N Ω) (j : Fin N) (ω : Ω) :
    ContinuousOn (fun t => S.Y j t ω) (Icc (0 : ℝ) B.T) :=
  B.hΦ_cont_pos (S.Z j ω)

/-- The velocity characteristic is continuous in time. -/
lemma continuousOn_U (S : CharacteristicSample B N Ω) (j : Fin N) (ω : Ω) :
    ContinuousOn (fun t => S.U j t ω) (Icc (0 : ℝ) B.T) :=
  B.hΦ_cont_vel (S.Z j ω)

/-- Integral equation for the position characteristic. -/
lemma Y_sub (S : CharacteristicSample B N Ω) (j : Fin N) (ω : Ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) :
    S.Y j t ω - (S.Z j ω).1 = ∫ s in (0 : ℝ)..t, S.U j s ω := by
  simpa [Y, U] using B.hΦ_ode_pos t ht (S.Z j ω)

/-- Integral equation for the velocity characteristic. -/
lemma U_sub (S : CharacteristicSample B N Ω) (j : Fin N) (ω : Ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) :
    S.U j t ω - (S.Z j ω).2 = ∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω) := by
  simpa [U, Y] using B.hΦ_ode_vel t ht (S.Z j ω)

/-- Joint measurability of the position characteristic in `(t,ω)`. -/
lemma measurable_Y_joint (S : CharacteristicSample B N Ω) (j : Fin N) :
    Measurable (fun p : ℝ × Ω => S.Y j p.1 p.2) := by
  have hZ : Measurable (fun p : ℝ × Ω => S.Z j p.2) :=
    (S.hZ_meas j).comp measurable_snd
  have hp : Measurable (fun p : ℝ × Ω => (p.1, S.Z j p.2)) := measurable_fst.prodMk hZ
  exact measurable_fst.comp (B.hΦ_joint.comp hp)

/-- Joint measurability of the velocity characteristic in `(t,ω)`. -/
lemma measurable_U_joint (S : CharacteristicSample B N Ω) (j : Fin N) :
    Measurable (fun p : ℝ × Ω => S.U j p.1 p.2) := by
  have hZ : Measurable (fun p : ℝ × Ω => S.Z j p.2) :=
    (S.hZ_meas j).comp measurable_snd
  have hp : Measurable (fun p : ℝ × Ω => (p.1, S.Z j p.2)) := measurable_fst.prodMk hZ
  exact measurable_snd.comp (B.hΦ_joint.comp hp)

/-- Postcomposition of independent initial points by a measurable map gives an i.i.d. family. -/
lemma iIndepFun_comp (S : CharacteristicSample B N Ω) {β : Type*} [MeasurableSpace β]
    (f : PhasePoint → β) (hf : Measurable f) :
    iIndepFun (fun j => f ∘ S.Z j) S.P :=
  S.hZ_iIndep.comp (fun _ => f) (fun _ => hf)

/-- Postcomposition of the initial points by a measurable map yields identically
distributed variables. -/
lemma identDistrib_comp (S : CharacteristicSample B N Ω) {β : Type*} [MeasurableSpace β]
    (f : PhasePoint → β) (hf : Measurable f) (j j' : Fin N) :
    IdentDistrib (f ∘ S.Z j) (f ∘ S.Z j') S.P S.P := by
  refine ⟨(hf.comp (S.hZ_meas j)).aemeasurable, (hf.comp (S.hZ_meas j')).aemeasurable, ?_⟩
  rw [← Measure.map_map hf (S.hZ_meas j), ← Measure.map_map hf (S.hZ_meas j'),
    S.hZ_law j, S.hZ_law j']

/-- Each initial phase point lies in the background's compact support almost surely. -/
lemma ae_mem_support (S : CharacteristicSample B N Ω) (j : Fin N) :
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
lemma ae_all_mem_support (S : CharacteristicSample B N Ω) :
    ∀ᵐ ω ∂S.P, ∀ j : Fin N, ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0 := by
  rw [ae_all_iff]
  exact S.ae_mem_support

/-- If `N > 0`, the initial density `f 0` is a probability measure, as follows from the
sample law and `P` being a probability measure. -/
lemma isProbabilityMeasure_phaseDensity_zero (S : CharacteristicSample B N Ω) (hN : 0 < N) :
    IsProbabilityMeasure (phaseDensity (B.f 0)) := by
  let j : Fin N := ⟨0, hN⟩
  rw [← S.hZ_law j, Measure.isProbabilityMeasure_map_iff (S.hZ_meas j).aemeasurable]
  exact S.hP

/-- For `t ∈ [0,T]`, the density `f t` is a probability measure, as follows from the
transport of `f 0` by the flow. -/
lemma isProbabilityMeasure_phaseDensity (S : CharacteristicSample B N Ω) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    IsProbabilityMeasure (phaseDensity (B.f t)) := by
  rw [← B.hΦ_transport t ht,
    Measure.isProbabilityMeasure_map_iff (B.hΦ_meas t).aemeasurable]
  exact S.isProbabilityMeasure_phaseDensity_zero hN

end CharacteristicSample

/-- `L = log N`. -/
noncomputable def probeLog (N : ℕ) : ℝ := Real.log (N : ℝ)

/-- The time-block scale `h = L ^ (-4/5)`. -/
noncomputable def probeH (N : ℕ) : ℝ := (probeLog N) ^ (-(4 / 5 : ℝ))

lemma probeLog_pos {N : ℕ} (hN : 1 < N) : 0 < probeLog N := by
  unfold probeLog
  have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact Real.log_pos h

lemma probeH_pos {N : ℕ} (hN : 1 < N) : 0 < probeH N := by
  unfold probeH
  exact Real.rpow_pos_of_pos (probeLog_pos hN) _

/-- The distance `r(t) = ‖X(t) - Y(t)‖` between a probe path `X` and a characteristic
position `Y`. -/
noncomputable def probeR (X Y : ℝ → R3) (t : ℝ) : ℝ := ‖X t - Y t‖

/-- The cutoff `b(t) = min (1) (max (√R) ‖X'(t) - U(t)‖)`. -/
noncomputable def probeB (R : ℝ) (X' U : ℝ → R3) (t : ℝ) : ℝ :=
  min 1 (max (Real.sqrt R) ‖X' t - U t‖)

/-- The distance cutoff `d(t) = R / b(t)`. -/
noncomputable def probeD (R : ℝ) (X' U : ℝ → R3) (t : ℝ) : ℝ :=
  R / probeB R X' U t

lemma probeR_nonneg (X Y : ℝ → R3) (t : ℝ) : 0 ≤ probeR X Y t :=
  norm_nonneg _

lemma probeB_pos {R : ℝ} (hR : 0 < R) (X' U : ℝ → R3) (t : ℝ) :
    0 < probeB R X' U t := by
  unfold probeB
  exact lt_min zero_lt_one (lt_of_lt_of_le (Real.sqrt_pos.mpr hR) (le_max_left _ _))

lemma probeB_le_one (R : ℝ) (X' U : ℝ → R3) (t : ℝ) : probeB R X' U t ≤ 1 :=
  min_le_left _ _

lemma probeB_ge_sqrt {R : ℝ} (hR1 : R ≤ 1) (X' U : ℝ → R3) (t : ℝ) :
    Real.sqrt R ≤ probeB R X' U t := by
  unfold probeB
  exact le_min (Real.sqrt_le_one.mpr hR1) (le_max_left _ _)

lemma probeD_pos {R : ℝ} (hR : 0 < R) (X' U : ℝ → R3) (t : ℝ) :
    0 < probeD R X' U t :=
  div_pos hR (probeB_pos hR X' U t)

/-- `R ≤ d(t)`, valid for every `R > 0`. -/
lemma le_probeD {R : ℝ} (hR : 0 < R) (X' U : ℝ → R3) (t : ℝ) :
    R ≤ probeD R X' U t := by
  unfold probeD
  rw [le_div_iff₀ (probeB_pos hR X' U t)]
  calc R * probeB R X' U t ≤ R * 1 :=
        mul_le_mul_of_nonneg_left (probeB_le_one R X' U t) hR.le
    _ = R := mul_one R

/-- `d(t) ≤ √R`, valid for `0 < R ≤ 1`. -/
lemma probeD_le_sqrt {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (X' U : ℝ → R3) (t : ℝ) :
    probeD R X' U t ≤ Real.sqrt R := by
  unfold probeD
  rw [div_le_iff₀ (probeB_pos hR X' U t)]
  calc R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt hR.le).symm
    _ ≤ Real.sqrt R * probeB R X' U t :=
        mul_le_mul_of_nonneg_left (probeB_ge_sqrt hR1 X' U t) (Real.sqrt_nonneg R)

namespace CharacteristicSample

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The joint law of `(Y_j(t), U_j(t))` is the phase-space density `f t`. -/
lemma law_at_time (S : CharacteristicSample B N Ω) (j : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) :
    Measure.map (fun ω => (S.Y j t ω, S.U j t ω)) S.P = phaseDensity (B.f t) := by
  change Measure.map ((fun z : PhasePoint => B.Φ t z) ∘ S.Z j) S.P = phaseDensity (B.f t)
  rw [← Measure.map_map (B.hΦ_meas t) (S.hZ_meas j), S.hZ_law j, B.hΦ_transport t ht]

/-- A measurable set has `phaseDensity`-measure at most `Cf` times its Lebesgue measure. -/
lemma phaseDensity_apply_le (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T)
    {s : Set PhasePoint} (hs : MeasurableSet s) :
    phaseDensity (B.f t) s ≤ ENNReal.ofReal B.Cf * volume s := by
  rw [phaseDensity, withDensity_apply _ hs]
  have hmono : (∫⁻ z in s, ENNReal.ofReal (B.f t z)) ≤
      ∫⁻ _z in s, ENNReal.ofReal B.Cf :=
    setLIntegral_mono' hs (fun z _ => ENNReal.ofReal_le_ofReal (B.hf_bound t ht z))
  rw [setLIntegral_const] at hmono
  exact hmono

/-- For a fixed deterministic probe path `X`, the distance `r(t,·)` is measurable. -/
lemma measurable_probeR (S : CharacteristicSample B N Ω) (X : ℝ → R3) (j : Fin N) (t : ℝ) :
    Measurable (fun ω => probeR X (fun u => S.Y j u ω) t) := by
  unfold probeR
  simpa using (measurable_const.sub (S.measurable_Y j t)).norm

/-- For a fixed deterministic probe velocity `X'`, the cutoff `b(t,·)` is measurable. -/
lemma measurable_probeB (S : CharacteristicSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    (j : Fin N) (t : ℝ) :
    Measurable (fun ω => probeB R X' (fun u => S.U j u ω) t) := by
  unfold probeB
  have h : Measurable (fun ω => ‖X' t - S.U j t ω‖) :=
    (measurable_const.sub (S.measurable_U j t)).norm
  exact measurable_const.min (measurable_const.max h)

/-- For a fixed deterministic probe velocity `X'`, the cutoff `d(t,·)` is measurable. -/
lemma measurable_probeD (S : CharacteristicSample B N Ω) (R : ℝ) (X' : ℝ → R3)
    (j : Fin N) (t : ℝ) :
    Measurable (fun ω => probeD R X' (fun u => S.U j u ω) t) := by
  unfold probeD
  exact measurable_const.div (S.measurable_probeB R X' j t)

end CharacteristicSample

/-- A closed subinterval `J' = [a,b]` of `[0,s]` of length at most `h`. -/
def IsTestInterval (s h : ℝ) (J' : Set ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ s ∧ b - a ≤ h ∧ J' = Icc a b

/-- The set `A` of indices hitting the neighborhood `{r_j ≤ 10 d_j}` at some time of `J'`. -/
noncomputable def probeHits (X X' : ℝ → R3) {N : ℕ} (Y U : Fin N → ℝ → R3) (R : ℝ)
    (J' : Set ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j : Fin N =>
    ∃ t ∈ J', probeR X (Y j) t ≤ 10 * probeD R X' (U j) t)

/-- The raw singular integral `∫_{J'} r^(-ν)` for a single characteristic. -/
noncomputable def probeRawIntegral (X Y : ℝ → R3) (J' : Set ℝ) (ν : ℕ) : ℝ :=
  ∫ t in J', (probeR X Y t ^ ν)⁻¹

/-- The singular integral `∫_{J' ∩ {r ≥ d}} r^(-ν)` for a single characteristic. -/
noncomputable def probeSingularIntegral (X X' : ℝ → R3) (Y U : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (ν : ℕ) : ℝ :=
  probeRawIntegral X Y (J' ∩ {t | probeD R X' U t ≤ probeR X Y t}) ν

/-- The Coulomb-field integral `∫_{J' ∩ {r ≥ d}} K(X - Y)` for a single characteristic. -/
noncomputable def probeFieldIntegral (X X' : ℝ → R3) (Y U : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) : R3 :=
  ∫ t in J' ∩ {t | probeD R X' U t ≤ probeR X Y t}, coulombK (X t - Y t)

/-- The set `[0,s] ∩ {r_j ≥ d_j / 2}` appearing in `(eq:single)`. -/
noncomputable def probeSingleDomain (X X' Y U : ℝ → R3) (R s : ℝ) : Set ℝ :=
  Icc 0 s ∩ {t | probeD R X' U t / 2 ≤ probeR X Y t}

/-- The random (sample-dependent) bounds `(eq:count)`, `(eq:abs)`, `(eq:signed)` for a fixed
probe member `(X,X')`, a fixed family of characteristics `(Y_j,U_j)`, and a fixed scale `R`
and prefix `[0,s]`.  They hold for every closed `J' ⊆ [0,s]` of length at most `h`. -/
noncomputable def probeWindowBounds (B : VlasovBackground) {N : ℕ}
    (X X' : ℝ → R3) (Y U : Fin N → ℝ → R3) (R s C : ℝ) : Prop :=
  ∀ J' : Set ℝ, IsTestInterval s (probeH N) J' →
    ((probeHits X X' Y U R J').card : ℝ) ≤ C * (N : ℝ) * R ^ 2 * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (Y j) (U j) R J' 2) ≤
      C * probeH N ∧
    (N : ℝ)⁻¹ * (∑ j : Fin N, probeSingularIntegral X X' (Y j) (U j) R J' 3) ≤
      C * probeLog N * probeH N ∧
    ‖(N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral X X' (Y j) (U j) R J')
        - ∫ t in J', B.E t (X t)‖ ≤ C * R * probeLog N * probeH N

/-- The deterministic single-characteristic bounds `(eq:single)` for a fixed probe member
`(X,X')`, a fixed family of characteristics `(Y_j,U_j)`, and a fixed scale `R` and prefix
`[0,s]`. -/
noncomputable def probeSingleBounds {N : ℕ}
    (X X' : ℝ → R3) (Y U : Fin N → ℝ → R3) (R s C : ℝ) : Prop :=
  ∀ j : Fin N,
    probeRawIntegral X (Y j) (probeSingleDomain X X' (Y j) (U j) R s) 2 ≤
      C * probeLog N / R ∧
    probeRawIntegral X (Y j) (probeSingleDomain X X' (Y j) (U j) R s) 3 ≤
      C * probeLog N / R ^ 2

/-- A test group `TG` is a probe group at scale `R` on `[0,s]` if it belongs to the
test-group class with the fixed background field, parameters `L0, C0, Emax`, `G = 1`,
`N` particles, endpoint `s`, and perturbation bound `R L^2`.  The member is the index `i`;
the actual path is `TG.x i` with derivative `TG.v i`. -/
def IsProbeMember (B : VlasovBackground) (N k_star : ℕ) (R s : ℝ) {k : ℕ}
    (TG : TestGroup k) (_i : Fin k) : Prop :=
  k ≤ k_star ∧
    IsNetGroup B.E B.L0 B.C0 B.Emax (R * (Real.log (N : ℝ)) ^ 2) (N : ℝ) s TG.cls TG

/-- The predicate on `ω` saying that all the bounds of Proposition `p:test` hold for the
listed scales `R : Fin m → ℝ`: for every `0 ≤ s ≤ T`, every probe member at every listed scale, the
bounds `(eq:count)`, `(eq:abs)` and `(eq:signed)` hold on every closed `J' ⊆ [0,s]` of
length at most `h = (log N)^(-4/5)`, and the deterministic bounds `(eq:single)` hold for
every characteristic.

Because the quantification is over all probe members, this event is uniform over probes
that may depend on the sample. -/
noncomputable def probeGood {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (k_star : ℕ) (C : ℝ) (m : ℕ) (R : Fin m → ℝ) : Ω → Prop :=
  fun ω =>
    ∀ (r : Fin m) (s : ℝ), 0 ≤ s → s ≤ B.T →
      ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
        IsProbeMember B N k_star (R r) s TG i →
          let X : ℝ → R3 := TG.x i
          let X' : ℝ → R3 := TG.v i
          let Y : Fin N → ℝ → R3 := fun j t => S.Y j t ω
          let U : Fin N → ℝ → R3 := fun j t => S.U j t ω
          probeSingleBounds X X' Y U (R r) s C ∧
          probeWindowBounds B X X' Y U (R r) s C

end Section1
end CoulombR3
