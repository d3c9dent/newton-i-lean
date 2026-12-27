import NewtonI.Pins.SpikeMass

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n}

def spikePow : ℕ := 306 + (2 * profilePower A + 3)

def blockPow : ℕ := 204 + (2 * profilePower A + 3) + Settings.power (profilePower A)

/-- One positive spike window, after the remaining factor of `U` is expanded. -/
lemma spike_mass_ratio (s : R.Stopped) (a : R.traceSize) (e f : Edge A.n)
    (hw : R.G.w e ≤ R.N ^ R.L.lamStar) :
    (R.G.μ e).real (R.positiveWindow f) / R.G.w e ≤
      2 * A.b ^ blockPow (A := A) * R.N⁻¹ +
        2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
          Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (R.L.lamStar / 2) := by
  have hw0 := R.G.ww e
  have hmass := R.spike_window_mass s a e f
  have hblock := R.block_inv_le (e := e)
  have hU : R.spikeU e =
      A.b ^ 102 * Real.sqrt (R.N * ((R.G.path e).Z * R.G.w e)) := rfl
  have hZ0 : 0 ≤ (R.G.path e).Z := (R.G.path e).ZZ.le
  have hscale := spike_scale_identity (N := R.N) (Z := (R.G.path e).Z)
    (w := R.G.w e) R.nn hZ0 hw0.le
  have hmain :
      R.N⁻¹ * ((1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) * R.spikeU e) =
        A.b ^ 102 * (1 + (R.G.path e).L) ^ 2 *
          (R.N ^ (-(1 : ℝ) / 6) * Real.sqrt ((R.G.path e).Z * R.G.w e)) := by
    rw [hU]
    calc
      R.N⁻¹ * ((1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) *
          (A.b ^ 102 * Real.sqrt (R.N * ((R.G.path e).Z * R.G.w e))))
          = A.b ^ 102 * (1 + (R.G.path e).L) ^ 2 *
              (R.N⁻¹ * R.N ^ ((1 : ℝ) / 3) *
                Real.sqrt (R.N * ((R.G.path e).Z * R.G.w e))) := by ring
      _ = A.b ^ 102 * (1 + (R.G.path e).L) ^ 2 *
            (R.N ^ (-(1 : ℝ) / 6) * Real.sqrt ((R.G.path e).Z * R.G.w e)) := by
          rw [hscale]
  have hsqrtw : Real.sqrt (R.G.w e) ≤ R.N ^ (R.L.lamStar / 2) := by
    have hs := Real.sqrt_le_sqrt hw
    have hr : Real.sqrt (R.N ^ R.L.lamStar) = R.N ^ (R.L.lamStar / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul R.nn.le]
      ring_nf
    exact hs.trans_eq hr
  have hsqrtZ : Real.sqrt ((R.G.path e).Z * R.G.w e) =
      Real.sqrt (R.G.path e).Z * Real.sqrt (R.G.w e) :=
    Real.sqrt_mul hZ0 _
  rw [div_le_iff₀ hw0]
  refine hmass.trans ?_
  have hsplit :
      2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.N⁻¹ * R.G.w e *
          ((R.G.path e).ℓ⁻¹ +
            (1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) * R.spikeU e) =
        2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e *
            (R.N⁻¹ * (R.G.path e).ℓ⁻¹) +
          2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e *
            (R.N⁻¹ * ((1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) *
              R.spikeU e)) := by
    ring
  rw [hsplit]
  have hleft :
      2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e *
          (R.N⁻¹ * (R.G.path e).ℓ⁻¹) ≤
        2 * A.b ^ blockPow (A := A) * R.N⁻¹ * R.G.w e := by
    have hb : 0 ≤ A.b ^ (204 + (2 * profilePower A + 3)) := pow_nonneg A.bp.le _
    have hN : 0 ≤ R.N⁻¹ := inv_nonneg.2 R.nn.le
    have hcoef : 0 ≤ 2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e * R.N⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) hw0.le) hN
    calc
      2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e *
          (R.N⁻¹ * (R.G.path e).ℓ⁻¹)
          = (2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e * R.N⁻¹) *
              (R.G.path e).ℓ⁻¹ := by ring
      _ ≤ (2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e * R.N⁻¹) *
            A.b ^ Settings.power (profilePower A) :=
          mul_le_mul_of_nonneg_left hblock hcoef
      _ = 2 * A.b ^ blockPow (A := A) * R.N⁻¹ * R.G.w e := by
          unfold blockPow
          ring
  have hright :
      2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e *
          (R.N⁻¹ * ((1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) * R.spikeU e)) ≤
        2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
          Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (R.L.lamStar / 2) * R.G.w e := by
    rw [hmain, hsqrtZ]
    have hb : A.b ^ (204 + (2 * profilePower A + 3)) * A.b ^ 102 =
        A.b ^ spikePow (A := A) := by
      unfold spikePow
      rw [← pow_add]
      congr 1
      ring
    calc
      2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.G.w e *
          (A.b ^ 102 * (1 + (R.G.path e).L) ^ 2 *
            (R.N ^ (-(1 : ℝ) / 6) *
              (Real.sqrt (R.G.path e).Z * Real.sqrt (R.G.w e))))
          = 2 * (A.b ^ (204 + (2 * profilePower A + 3)) * A.b ^ 102) *
              (1 + (R.G.path e).L) ^ 2 * Real.sqrt (R.G.path e).Z *
              R.N ^ (-(1 : ℝ) / 6) * Real.sqrt (R.G.w e) * R.G.w e := by ring
      _ = 2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
            Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
            Real.sqrt (R.G.w e) * R.G.w e := by rw [hb]
      _ ≤ 2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
            Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
            R.N ^ (R.L.lamStar / 2) * R.G.w e := by
          have hcoef : 0 ≤ 2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
              Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) := by
            have := A.bp
            positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrtw hcoef) hw0.le
  refine (add_le_add hleft hright).trans_eq ?_
  ring

lemma speedBad_off_positive (e : Edge A.n) {t : ℝ} (ht : t ≤ 0) :
    t ∉ R.speedBad e := by
  intro h
  have hclip : max t 0 = 0 := max_eq_right ht
  have : R.Csp < ‖R.P.v e.l e.r 0‖ := by
    simpa [speedBad, hclip] using h
  exact (not_lt_of_ge this.le) (R.initial_below_Csp (e := e))

lemma speed_window_cover (s : R.Stopped) (l : R.light) (e : Edge A.n) :
    ∃ fl fr : Edge A.n,
      R.speedBad e ∩ Ioc 0 R.P.s ⊆ R.positiveWindow fl ∪ R.positiveWindow fr := by
  let left := {f | f.touch e.l ∧ R.deep f ∧ R.N ^ (-R.q.c) ≤ R.G.Q f}
  let right := {f | f.touch e.r ∧ R.deep f ∧ R.N ^ (-R.q.c) ≤ R.G.Q f}
  have hl := R.spike_sources_subsingleton s e.l
  have hr := R.spike_sources_subsingleton s e.r
  -- Choose one representative on each endpoint, or the tested edge itself
  -- when that endpoint has no spike source. The window of an unused
  -- representative does not enlarge the cover once the subset is checked.
  by_cases hL : left.Nonempty
  · obtain ⟨fl, hfl⟩ := hL
    by_cases hR : right.Nonempty
    · obtain ⟨fr, hfr⟩ := hR
      refine ⟨fl, fr, ?_⟩
      intro t ht
      have hsub := R.speedBad_subset s l e ht
      simp only [mem_iUnion, mem_union] at hsub
      obtain ⟨f, hf, hwin⟩ := hsub
      rcases hf with hf | hf
      · exact Or.inl (by
          have : f = fl := hl hf hfl
          simpa [this] using hwin)
      · exact Or.inr (by
          have : f = fr := hr hf hfr
          simpa [this] using hwin)
    · refine ⟨fl, fl, ?_⟩
      intro t ht
      have hsub := R.speedBad_subset s l e ht
      simp only [mem_iUnion, mem_union] at hsub
      obtain ⟨f, hf, hwin⟩ := hsub
      rcases hf with hf | hf
      · exact Or.inl (by
          have : f = fl := hl hf hfl
          simpa [this] using hwin)
      · exact (hR ⟨f, hf⟩).elim
  · by_cases hR : right.Nonempty
    · obtain ⟨fr, hfr⟩ := hR
      refine ⟨fr, fr, ?_⟩
      intro t ht
      have hsub := R.speedBad_subset s l e ht
      simp only [mem_iUnion, mem_union] at hsub
      obtain ⟨f, hf, hwin⟩ := hsub
      rcases hf with hf | hf
      · exact (hL ⟨f, hf⟩).elim
      · exact Or.inl (by
          have : f = fr := hr hf hfr
          simpa [this] using hwin)
    · refine ⟨e, e, ?_⟩
      intro t ht
      have hsub := R.speedBad_subset s l e ht
      simp only [mem_iUnion, mem_union] at hsub
      obtain ⟨f, hf, _⟩ := hsub
      rcases hf with hf | hf
      · exact (hL ⟨f, hf⟩).elim
      · exact (hR ⟨f, hf⟩).elim

/-- Speed exceptions on the positive prefix occupy at most two windows. -/
lemma speed_exception_mass (s : R.Stopped) (a : R.traceSize) (l : R.light)
    (e : Edge A.n) (hw : R.G.w e ≤ R.N ^ R.L.lamStar) :
    (R.G.μ e).real (R.speedBad e ∩ Ioc 0 R.P.s) ≤
      2 * ((2 * A.b ^ blockPow (A := A) * R.N⁻¹ +
        2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
          Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (R.L.lamStar / 2)) * R.G.w e) := by
  obtain ⟨fl, fr, hsub⟩ := R.speed_window_cover s l e
  haveI : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  have hμ : (R.G.μ e).real (R.speedBad e ∩ Ioc 0 R.P.s) ≤
      (R.G.μ e).real (R.positiveWindow fl) +
        (R.G.μ e).real (R.positiveWindow fr) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    exact measureReal_union_le _ _
  have hl := R.spike_mass_ratio s a e fl hw
  have hr := R.spike_mass_ratio s a e fr hw
  have hw0 := R.G.ww e
  have hl' : (R.G.μ e).real (R.positiveWindow fl) ≤
      (2 * A.b ^ blockPow (A := A) * R.N⁻¹ +
        2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
          Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (R.L.lamStar / 2)) * R.G.w e :=
    (div_le_iff₀ hw0).1 hl
  have hr' : (R.G.μ e).real (R.positiveWindow fr) ≤
      (2 * A.b ^ blockPow (A := A) * R.N⁻¹ +
        2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
          Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (R.L.lamStar / 2)) * R.G.w e :=
    (div_le_iff₀ hw0).1 hr
  linarith

lemma speed_exception_small (s : R.Stopped) (a : R.traceSize) (l : R.light)
    (e : Edge A.n) (hw : R.G.w e ≤ R.N ^ R.L.lamStar) {d₂ : ℝ}
    (hsmall :
      2 * (2 * A.b ^ blockPow (A := A) * R.N⁻¹ +
        2 * A.b ^ spikePow (A := A) * (1 + (R.G.path e).L) ^ 2 *
          Real.sqrt (R.G.path e).Z * R.N ^ (-(1 : ℝ) / 6) *
          R.N ^ (R.L.lamStar / 2)) ≤ R.N ^ (-2 * d₂)) :
    (R.G.μ e).real (R.speedBad e ∩ Ioc 0 R.P.s) ≤
      R.N ^ (-2 * d₂) * R.G.w e := by
  have hmass := R.speed_exception_mass s a l e hw
  have hw0 := (R.G.ww e).le
  refine hmass.trans ?_
  have := mul_le_mul_of_nonneg_right hsmall hw0
  convert this using 1
  ring

end
end NewtonI.Physical.Trial
