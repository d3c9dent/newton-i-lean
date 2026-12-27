import NewtonI.Probe.Grid
import NewtonI.Probe.Shell
import NewtonI.Probe.Single
import CoulombR3.Section1.ProbeConcentration
 
/-! Newton-I, §3.2. Adapted from CoulombR3.Section1.ProbeConcentration.
The characteristics follow the attractive field. -/
open scoped BigOperators Classical ENNReal
open MeasureTheory ProbabilityTheory Set
open CoulombR3.Section1
namespace NewtonI
universe u
set_option maxHeartbeats 1500000

open CoulombR3.Section1.Prob
/-- The canonical one-point sample with initial law `f 0` and `Z 0 = id`.  It is used only to
transfer the `Ω`-based measurability lemmas of `ProbeMeasurable` to `PhasePoint`-based
functionals of the flow. -/
noncomputable def pull_canonicalSample (B : NewtonBackground) :
    NewtonSample B 1 PhasePoint where
  P := phaseDensity (B.f 0)
  hP := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  Z := fun _ z => z
  hZ_meas := fun _ => measurable_id
  hZ_iIndep := by
    have := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
    exact iIndepFun.of_subsingleton
  hZ_law := fun _ => by simp

/-- First component of the Step 2 random vector, as a function of the initial phase point: the
normalized indicator that the characteristic hits `{r ≤ 10 d}` during `J'`. -/
noncomputable def pull_probeHitVar (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : ℝ :=
  if (∃ t ∈ J', probeR X (fun u => (B.Φ u z).1) t ≤
      10 * probeD R X' (fun u => (B.Φ u z).2) t) then R⁻¹ else 0

/-- The `20 d` version of the first component, used by the paper's Step 3 vector and Step 4
transfer. -/
noncomputable def pull_probeHit20Var (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : ℝ :=
  if (∃ t ∈ J', probeR X (fun u => (B.Φ u z).1) t ≤
      20 * probeD R X' (fun u => (B.Φ u z).2) t) then R⁻¹ else 0

/-- Second component of the Step 2 random vector, as a function of the initial phase point:
`A = ∫_{J' ∩ {r ≥ d/2}} r^{-2}`. -/
noncomputable def pull_probeAVar (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : ℝ :=
  probeRawIntegral X (fun u => (B.Φ u z).1)
    (J' ∩ {t | probeD R X' (fun u => (B.Φ u z).2) t / 2 ≤
      probeR X (fun u => (B.Φ u z).1) t}) 2

/-- Third component of the Step 2 random vector, as a function of the initial phase point:
`R ∫_{J' ∩ {r ≥ d/2}} r^{-3}`. -/
noncomputable def pull_probeThirdVar (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : ℝ :=
  R * probeRawIntegral X (fun u => (B.Φ u z).1)
    (J' ∩ {t | probeD R X' (fun u => (B.Φ u z).2) t / 2 ≤
      probeR X (fun u => (B.Φ u z).1) t}) 3

/-- Fourth component of the Step 2 random vector, as a function of the initial phase point:
`∫_{J' ∩ {r ≥ d}} K(X - Y)`. -/
noncomputable def pull_probeFieldVar (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    (J' : Set ℝ) (z : PhasePoint) : R3 :=
  pullIntegral X X' (fun u => (B.Φ u z).1) (fun u => (B.Φ u z).2) R J'

lemma pull_measurable_probeHitVar (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => pull_probeHitVar B X X' R (Icc a b) z) := by
  have hset := pull_measurableSet_probeHit (pull_canonicalSample B) X X' R (0 : Fin 1)
    hab hsub hR hX hX'
  have hset' : MeasurableSet {z : PhasePoint |
      ∃ t ∈ Icc a b, probeR X (fun u => (B.Φ u z).1) t ≤
        10 * probeD R X' (fun u => (B.Φ u z).2) t} := by
    simpa [pull_canonicalSample, NewtonSample.Y, NewtonSample.U] using hset
  unfold pull_probeHitVar
  exact Measurable.ite hset' measurable_const measurable_const

lemma pull_measurable_probeAVar (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => pull_probeAVar B X X' R (Icc a b) z) := by
  have h := pull_measurable_probeRawIntegral_singleDomain (pull_canonicalSample B) X X' (0 : Fin 1)
    R 2 hX hX'
  simpa [pull_probeAVar, pull_canonicalSample, NewtonSample.Y, NewtonSample.U] using h

lemma pull_measurable_probeThirdVar (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => pull_probeThirdVar B X X' R (Icc a b) z) := by
  have h := pull_measurable_probeRawIntegral_singleDomain (pull_canonicalSample B) X X' (0 : Fin 1)
    R 3 hX hX'
  have h' : Measurable (fun z : PhasePoint =>
      probeRawIntegral X (fun u => (B.Φ u z).1)
        (Icc a b ∩ {t | probeD R X' (fun u => (B.Φ u z).2) t / 2 ≤
          probeR X (fun u => (B.Φ u z).1) t}) 3) := by
    simpa [pull_canonicalSample, NewtonSample.Y, NewtonSample.U] using h
  unfold pull_probeThirdVar
  exact measurable_const.mul h'

lemma pull_measurable_probeFieldVar (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => pull_probeFieldVar B X X' R (Icc a b) z) := by
  have h := pull_measurable_pullIntegral (pull_canonicalSample B) X X' (0 : Fin 1) R hX hX'
  simpa [pull_probeFieldVar, pull_canonicalSample, NewtonSample.Y, NewtonSample.U] using h

/-- Joint measurability of the signed hit function
`(t,ω) ↦ probeR X (Y_j(·,ω)) t - c * probeD R X' (U_j(·,ω)) t`, restricted to `[a,b]`. -/
lemma pull_measurable_probeHitFunction_restrict_const
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N) (c : ℝ)
    {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun p : ℝ × Ω =>
      if p.1 ∈ Icc a b then
        probeR X (fun u => S.Y j u p.2) p.1 -
          c * probeD R X' (fun u => S.U j u p.2) p.1
      else 0) := by
  have hA := pull_measurable_probeR_joint_restrict S X hX j
  have hD := pull_measurable_probeD_joint_restrict S R X' hX' j
  have h : Measurable (fun p : ℝ × Ω =>
      (if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) -
        c * (if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0)) :=
    hA.sub (hD.const_mul c)
  have hEq : (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then
          probeR X (fun u => S.Y j u p.2) p.1 -
            c * probeD R X' (fun u => S.U j u p.2) p.1
        else 0) =
      fun p : ℝ × Ω =>
        (if p.1 ∈ Icc a b then probeR X (fun u => S.Y j u p.2) p.1 else 0) -
          c * (if p.1 ∈ Icc a b then probeD R X' (fun u => S.U j u p.2) p.1 else 0) := by
    funext p
    by_cases hp : p.1 ∈ Icc a b <;> simp [hp]
  rw [hEq]
  exact h

/-- **Measurability of the general-threshold hit event.**  For a closed interval
`[a,b] ⊆ [0,T]`, a fixed characteristic `j`, deterministic probe paths `X, X'` continuous on
`[a,b]`, and any threshold multiplier `c`, the event that `probeR ≤ c * probeD` at some time of
`[a,b]` is measurable. -/
theorem pull_measurableSet_probeHit_const
    {B : NewtonBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (X X' : ℝ → R3) (R : ℝ) (j : Fin N) (c : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    MeasurableSet {ω : Ω | ∃ t ∈ Icc a b,
      probeR X (fun u => S.Y j u ω) t ≤ c * probeD R X' (fun u => S.U j u ω) t} := by
  let f : ℝ → Ω → ℝ := fun t ω =>
    probeR X (fun u => S.Y j u ω) t - c * probeD R X' (fun u => S.U j u ω) t
  have hEvent : {ω : Ω | ∃ t ∈ Icc a b,
        probeR X (fun u => S.Y j u ω) t ≤ c * probeD R X' (fun u => S.U j u ω) t} =
      {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} := by
    ext ω
    constructor <;> rintro ⟨t, ht, hle⟩ <;> refine ⟨t, ht, ?_⟩
    · simp only [f] at hle ⊢
      linarith
    · simp only [f] at hle ⊢
      linarith
  rw [hEvent]
  rcases lt_or_eq_of_le hab with hlt | hEq
  · have hcont : ∀ ω, ContinuousOn (fun t => f t ω) (Icc a b) := by
      intro ω
      have hYcont : ContinuousOn (fun t => S.Y j t ω) (Icc a b) :=
        (S.continuousOn_Y j ω).mono hsub
      have hUcont : ContinuousOn (fun t => S.U j t ω) (Icc a b) :=
        (S.continuousOn_U j ω).mono hsub
      have hRcont := continuousOn_probeR hX hYcont
      have hDcont := continuousOn_probeD (R := R) hR hX' hUcont
      have hsub' := hRcont.sub ((continuousOn_const (c := c)).mul hDcont)
      convert hsub' using 1
    have hset : {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} =
        {ω : Ω | (⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ) ω) ≤ 0} := by
      ext ω
      exact exists_le_iff_iInf_rat_le hlt (hcont ω) 0
    rw [hset]
    have hFmeas : Measurable (fun p : ℝ × Ω =>
        if p.1 ∈ Icc a b then
          probeR X (fun u => S.Y j u p.2) p.1 -
            c * probeD R X' (fun u => S.U j u p.2) p.1
        else 0) := pull_measurable_probeHitFunction_restrict_const S X X' R j c hX hX'
    have hXe_meas : Measurable (extendByZero X a b) := measurable_extendByZero hX
    have hX'e_meas : Measurable (extendByZero X' a b) := measurable_extendByZero hX'
    have hMeasQ : ∀ q : {q : ℚ // (q : ℝ) ∈ Icc a b},
        Measurable (fun ω : Ω => f (q : ℝ) ω) := by
      intro q
      have hRj := pull_measurable_probeR_joint S (extendByZero X a b) hXe_meas j
      have hDj := pull_measurable_probeD_joint S R (extendByZero X' a b) hX'e_meas j
      have hcompconst : Measurable (fun ω : Ω => ((q : ℝ), ω)) :=
        measurable_const.prodMk measurable_id
      have h1 := hRj.comp hcompconst
      have h2 := hDj.comp hcompconst
      have hsub2 : Measurable (fun ω : Ω =>
          probeR (extendByZero X a b) (fun u => S.Y j u ω) (q : ℝ) -
            c * probeD R (extendByZero X' a b) (fun u => S.U j u ω) (q : ℝ)) :=
        h1.sub (h2.const_mul c)
      convert hsub2 using 1
      funext ω
      have hqmem : (q : ℝ) ∈ Icc a b := q.2
      simp [f, probeR, probeD, probeB, extendByZero_eq hqmem]
    have hgmeas : Measurable (fun ω : Ω =>
        ⨅ q : {q : ℚ // (q : ℝ) ∈ Icc a b}, f (q : ℝ) ω) :=
      Measurable.iInf hMeasQ
    exact measurableSet_le hgmeas measurable_const
  · have hset : {ω : Ω | ∃ t ∈ Icc a b, f t ω ≤ 0} = {ω : Ω | f b ω ≤ 0} := by
      rw [hEq]
      ext ω
      constructor
      · rintro ⟨t, ht, hle⟩
        have htb : t = b := le_antisymm ht.2 ht.1
        simpa [htb] using hle
      · intro hle
        exact ⟨b, by simp, hle⟩
    rw [hset]
    have hfmeas : Measurable (fun ω : Ω => f b ω) := by
      simp only [f]
      exact (S.measurable_probeR X j b).sub
        ((S.measurable_probeD R X' j b).const_mul c)
    exact measurableSet_le hfmeas measurable_const

lemma pull_measurable_probeHit20Var (B : NewtonBackground) (X X' : ℝ → R3) (R : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) B.T) (hR : 0 < R)
    (hX : ContinuousOn X (Icc a b)) (hX' : ContinuousOn X' (Icc a b)) :
    Measurable (fun z : PhasePoint => pull_probeHit20Var B X X' R (Icc a b) z) := by
  have hset := pull_measurableSet_probeHit_const (pull_canonicalSample B) X X' R (0 : Fin 1)
    (20 : ℝ) hab hsub hR hX hX'
  have hset' : MeasurableSet {z : PhasePoint |
      ∃ t ∈ Icc a b, probeR X (fun u => (B.Φ u z).1) t ≤
        20 * probeD R X' (fun u => (B.Φ u z).2) t} := by
    simpa [pull_canonicalSample, NewtonSample.Y, NewtonSample.U] using hset
  unfold pull_probeHit20Var
  exact Measurable.ite hset' measurable_const measurable_const

/-- Two-sided Bernstein bound for a scalar functional of the initial phase point, assuming only a
second-moment bound and a deterministic boundedness bound.  The mean is left as the actual
integral; the deviation is measured on the sum over `j : Fin N`. -/
lemma pull_probe_iid_tail_of_second_moment {B : NewtonBackground} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (S : NewtonSample B N Ω) {g : PhasePoint → ℝ}
    (hg : Measurable g) (j0 : Fin N) {v Bnd t : ℝ} (hN : 0 < N) (hv : 0 < v) (hBnd : 0 ≤ Bnd)
    (hsec : ∫ ω, (g (S.Z j0 ω)) ^ 2 ∂S.P ≤ v)
    (hbound : ∀ᵐ ω ∂S.P, |g (S.Z j0 ω)| ≤ Bnd)
    (ht : 0 ≤ t) :
    S.P.real {ω : Ω | t ≤ |∑ j : Fin N, g (S.Z j ω) -
        (N : ℝ) * (S.P[fun ω => g (S.Z j0 ω)])|} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((N : ℝ) * v + (2 * Bnd) * t / 3))) := by
  have : IsProbabilityMeasure S.P := S.hP
  let X : Fin N → Ω → ℝ := fun j ω => g (S.Z j ω)
  have hXmeas : ∀ j : Fin N, Measurable (X j) := fun j => hg.comp (S.hZ_meas j)
  have hindep : iIndepFun X S.P := by
    simpa [X, Function.comp_def] using S.iIndepFun_comp g hg
  have hident : ∀ i : Fin N, IdentDistrib (X i) (X j0) S.P S.P := by
    intro i
    simpa [X, Function.comp_def] using S.identDistrib_comp g hg i j0
  let m : ℝ := S.P[fun ω => g (S.Z j0 ω)]
  have hcenter : S.P[X j0] = m := rfl
  have hvar : ∫ ω, (X j0 ω - m) ^ 2 ∂S.P ≤ v := by
    have hvar_eq : ∫ ω, (X j0 ω - m) ^ 2 ∂S.P = variance (X j0) S.P := by
      rw [variance_eq_integral (hXmeas j0).aemeasurable]
    rw [hvar_eq]
    have h := variance_le_expectation_sq (μ := S.P) (X := X j0)
      (hXmeas j0).aestronglyMeasurable
    have hsq : S.P[(X j0) ^ 2] = ∫ ω, (X j0 ω) ^ 2 ∂S.P := rfl
    rw [hsq] at h
    refine h.trans ?_
    simpa [X] using hsec
  have hbound' : ∀ᵐ ω ∂S.P, |X j0 ω - m| ≤ 2 * Bnd := by
    have habs_int : |∫ ω, X j0 ω ∂S.P| ≤ ∫ ω, |X j0 ω| ∂S.P :=
      abs_integral_le_integral_abs
    have hint_abs : Integrable (fun ω => |X j0 ω|) S.P := by
      refine Integrable.of_bound (hXmeas j0).abs.aestronglyMeasurable Bnd ?_
      filter_upwards [hbound] with ω hω
      simpa [X, Real.norm_eq_abs] using hω
    have hm_abs : |m| ≤ Bnd := by
      calc |m| = |∫ ω, X j0 ω ∂S.P| := rfl
        _ ≤ ∫ ω, |X j0 ω| ∂S.P := habs_int
        _ ≤ ∫ _ω, Bnd ∂S.P :=
            integral_mono_ae hint_abs (integrable_const Bnd)
              (by filter_upwards [hbound] with ω hω; simpa [X] using hω)
        _ = Bnd := by simp
    filter_upwards [hbound] with ω hω
    have hX : |X j0 ω| ≤ Bnd := by simpa [X] using hω
    calc |X j0 ω - m| ≤ |X j0 ω| + |m| := abs_sub _ _
      _ ≤ Bnd + Bnd := add_le_add hX hm_abs
      _ = 2 * Bnd := by ring
  have htail := bernstein_two_sided_tail_iid_of_mean (μ := S.P) (X := X) (m := m) (v := v)
    (b := 2 * Bnd) (t := t) (by simpa using hN) hv (by positivity) hindep j0 hident
    hcenter hvar hbound' ht
  simpa [X, m, Fintype.card_fin] using htail

end NewtonI
