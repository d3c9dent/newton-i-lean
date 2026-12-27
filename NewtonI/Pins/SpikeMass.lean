import NewtonI.Pins.Spike
import NewtonI.Physical.Local
import NewtonI.Bulk.Trace

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2

variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t : ℝ}

/-- Trace radius used for the spike density. -/
def spikeU (e : Edge A.n) : ℝ :=
  A.b ^ 102 * Real.sqrt (R.N * ((R.G.path e).Z * R.G.w e))

lemma spikeU_nonneg (e : Edge A.n) : 0 ≤ R.spikeU e :=
  mul_nonneg (pow_nonneg A.bp.le _) (Real.sqrt_nonneg _)

lemma spikeU_sq (e : Edge A.n) :
    R.spikeU e ^ 2 = A.b ^ 204 * R.N * (R.G.path e).Z * R.G.w e := by
  have hN : 0 ≤ R.N := R.nn.le
  have hZ : 0 ≤ (R.G.path e).Z := (R.G.path e).ZZ.le
  have hw : 0 ≤ R.G.w e := (R.G.ww e).le
  unfold spikeU
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hN (mul_nonneg hZ hw))]
  ring

lemma inv_le_spikeU (s : R.Stopped) (a : R.traceSize) (ht : t ∈ R.P.J) :
    R.invR e t ≤ R.spikeU e := by
  have h := R.inv_trace (e := e) s a ht
  have hN : 0 ≤ R.N := R.nn.le
  have hZw : 0 ≤ (R.G.path e).Z * R.G.w e :=
    mul_nonneg (R.G.path e).ZZ.le (R.G.ww e).le
  have hdue : (R.G.path e).due (R.G.w e) =
      Real.sqrt R.N * Real.sqrt ((R.G.path e).Z * R.G.w e) := by
    unfold Pulse.due
    exact Real.sqrt_mul hN _
  rw [hdue] at h
  have hsplit : Real.sqrt (R.N * ((R.G.path e).Z * R.G.w e)) =
      Real.sqrt R.N * Real.sqrt ((R.G.path e).Z * R.G.w e) :=
    Real.sqrt_mul hN _
  rw [spikeU, hsplit]
  exact h

/-- Pure real simplification of the raw density after `U²` is substituted. -/
lemma spike_density_algebra {b N Z w U ℓ L : ℝ}
    (hN : 0 < N) (hZ : 0 < Z) (_hw : 0 < w) (_hℓ : 0 < ℓ)
    (hU2 : U ^ 2 = b ^ 204 * N * Z * w) :
    (ℓ⁻¹ * N⁻¹ * U ^ 2 + (1 + L) ^ 2 * N ^ ((1 : ℝ) / 3) * (N⁻¹ * U ^ 3)) / Z =
      b ^ 204 * w * (ℓ⁻¹ + (1 + L) ^ 2 * N ^ ((1 : ℝ) / 3) * U) := by
  have hU3 : U ^ 3 = U ^ 2 * U := by ring
  rw [hU3, hU2]
  field_simp [hN.ne', hZ.ne']

lemma spike_density_bound (s : R.Stopped) (a : R.traceSize) (ht : t ∈ R.P.J) :
    (R.G.path e).raw.f t ≤
      A.b ^ 204 * R.G.w e *
        ((R.G.path e).ℓ⁻¹ +
          (1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) * R.spikeU e) := by
  have hU := R.inv_le_spikeU (e := e) s a ht
  have hraw := R.raw_density_le ht hU (R.spikeU_nonneg e)
  have hlog := (R.G.path e).log_le ht
  have hq := R.scale_inv_le (e := e) ht
  have hL : 0 ≤ (R.G.path e).L := (log_pos_of_three_le R.P.sample).le
  have hlog' : 1 + |Real.log ((R.G.path e).q t)| ≤ 1 + (R.G.path e).L := by
    linarith
  have hsq : (1 + |Real.log ((R.G.path e).q t)|) ^ 2 ≤ (1 + (R.G.path e).L) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlog' 2
  have hU0 := R.spikeU_nonneg e
  have hU3 : 0 ≤ R.spikeU e ^ 3 := pow_nonneg hU0 _
  have hocc :
      (1 + |Real.log ((R.G.path e).q t)|) ^ 2 / (R.G.path e).q t *
          (R.N⁻¹ * R.spikeU e ^ 3) ≤
        (1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) *
          (R.N⁻¹ * R.spikeU e ^ 3) := by
    have hdiv : (1 + |Real.log ((R.G.path e).q t)|) ^ 2 / (R.G.path e).q t ≤
        (1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hsq hq (inv_nonneg.2 ((R.G.path e).qq ht).le) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg (inv_nonneg.2 R.nn.le) hU3)
  have hsum :
      (R.G.path e).ℓ⁻¹ * R.N⁻¹ * R.spikeU e ^ 2 +
          (1 + |Real.log ((R.G.path e).q t)|) ^ 2 / (R.G.path e).q t *
            (R.N⁻¹ * R.spikeU e ^ 3) ≤
        (R.G.path e).ℓ⁻¹ * R.N⁻¹ * R.spikeU e ^ 2 +
          (1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) *
            (R.N⁻¹ * R.spikeU e ^ 3) :=
    add_le_add le_rfl hocc
  have hZ := (R.G.path e).ZZ
  refine hraw.trans ?_
  refine (div_le_div_of_nonneg_right hsum hZ.le).trans_eq ?_
  exact spike_density_algebra R.nn hZ (R.G.ww e) (R.G.path e).length (R.spikeU_sq e)

def positiveWindow (f : Edge A.n) : Set ℝ :=
  R.spikeWindow f ∩ Ioc 0 R.P.s

lemma positiveWindow_meas (f : Edge A.n) : MeasurableSet (R.positiveWindow f) :=
  (R.spikeWindow_meas f).inter measurableSet_Ioc

lemma positiveWindow_length (f : Edge A.n) :
    volume.real (R.positiveWindow f) ≤ 2 * R.N⁻¹ := by
  have hsub : R.positiveWindow f ⊆
      Icc (R.G.τ f - R.N⁻¹) (R.G.τ f + R.N⁻¹) := by
    intro t ht
    have := ht.1
    simp only [spikeWindow, mem_ofPred, mem_Icc] at this ⊢
    constructor <;> linarith [abs_le.1 this]
  have hle := measureReal_mono (μ := volume) hsub measure_Icc_lt_top.ne
  refine hle.trans ?_
  rw [Real.volume_real_Icc]
  have hdiff : R.G.τ f + R.N⁻¹ - (R.G.τ f - R.N⁻¹) = 2 * R.N⁻¹ := by ring
  rw [hdiff]
  have hnn : 0 ≤ 2 * R.N⁻¹ := by
    have := R.nn
    positivity
  rw [max_eq_left hnn]

lemma raw_window_mass (s : R.Stopped) (a : R.traceSize) (e f : Edge A.n) :
    (R.G.path e).raw.μ.real (R.positiveWindow f) ≤
      2 * R.N⁻¹ * A.b ^ 204 * R.G.w e *
        ((R.G.path e).ℓ⁻¹ +
          (1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) * R.spikeU e) := by
  let D := (R.G.path e).raw
  let E := R.positiveWindow f
  let cap := A.b ^ 204 * R.G.w e *
    ((R.G.path e).ℓ⁻¹ +
      (1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) * R.spikeU e)
  have hE : MeasurableSet E := R.positiveWindow_meas f
  have hsub : E ⊆ Ioc 0 R.P.s := inter_subset_right
  have hJ : E ⊆ R.P.J := hsub.trans Ioc_subset_Icc_self
  have happ := D.apply hE (R.G.path e).dd
  have hneg : E ∩ Icc (-(R.G.path e).d) 0 = ∅ := by
    ext x
    constructor
    · intro hx
      exact (not_lt_of_ge hx.2.2 (hsub hx.1).1).elim
    · exact fun hx => hx.elim
  have hpos : E ∩ Ioc 0 (R.G.path e).s = E := by
    apply inter_eq_left.2
    intro x hx
    exact ⟨(hsub hx).1, (hsub hx).2⟩
  have hmass : D.μ.real E = ∫ t in E, D.f t := by
    rw [happ, hneg, hpos, measureReal_empty, mul_zero, zero_add]
  have hcap0 : 0 ≤ cap := by
    have hℓ := (R.G.path e).length
    have hU := R.spikeU_nonneg e
    have hL : 0 ≤ (R.G.path e).L := (log_pos_of_three_le R.P.sample).le
    positivity
  have hint : IntegrableOn D.f E :=
    (D.cont.integrableOn_Icc).mono_set hJ
  have hconst : IntegrableOn (fun _ : ℝ => cap) E :=
    integrableOn_const ((measure_mono hJ).trans_lt measure_Icc_lt_top).ne
  have hle : (∫ t in E, D.f t) ≤ ∫ t in E, cap :=
    setIntegral_mono_on hint hconst hE fun t ht =>
      R.spike_density_bound s a (hJ ht)
  have hvol : (∫ t in E, cap) = cap * volume.real E := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hlen := R.positiveWindow_length f
  have hbound : D.μ.real E ≤ cap * (2 * R.N⁻¹) := by
    rw [hmass]
    exact hle.trans (hvol.trans_le (mul_le_mul_of_nonneg_left hlen hcap0))
  refine hbound.trans_eq ?_
  ring

lemma extra_pow (e : Edge A.n) :
    (R.G.extra e).R ≤ A.b ^ (2 * profilePower A + 3) := by
  have hd : (A.n : ℝ) ^ R.q.D ≤ A.b :=
    (Real.rpow_le_rpow_of_exponent_le R.one R.q.deep).trans R.scale.ge
  exact R.P.extra_bound R.init hd e

/-- Window mass of the enhanced measure, still multiplied by `w_e`. -/
lemma spike_window_mass (s : R.Stopped) (a : R.traceSize) (e f : Edge A.n) :
    (R.G.μ e).real (R.positiveWindow f) ≤
      2 * A.b ^ (204 + (2 * profilePower A + 3)) * R.N⁻¹ * R.G.w e *
        ((R.G.path e).ℓ⁻¹ +
          (1 + (R.G.path e).L) ^ 2 * R.N ^ ((1 : ℝ) / 3) * R.spikeU e) := by
  have hraw := R.raw_window_mass s a e f
  have henh := (R.G.extra e).apply_upper (R.positiveWindow_meas f)
  have hR := R.extra_pow e
  have hraw0 : 0 ≤ (R.G.path e).raw.μ.real (R.positiveWindow f) := measureReal_nonneg
  have hmul := mul_le_mul hR hraw hraw0 (pow_nonneg A.bp.le _)
  refine henh.trans (hmul.trans_eq ?_)
  ring

lemma incident_spike_unique (s : R.Stopped) {i : Fin A.n}
    (hf : f.touch i) (hg : e.touch i) (hdf : R.deep f) (hde : R.deep e) :
    f = e :=
  R.matching_deep s hdf hde hf hg

lemma neighbor_light (s : R.Stopped) (hf : R.deep f) (hne : e ≠ f)
    (htouch : e.touch f.l ∨ e.touch f.r) :
    R.G.w e ≤ R.N ^ R.L.lamStar := by
  have hadj : R.G.adj f e := by
    rw [Prefix.adjacent_graph]
    refine Edge.adj_iff.2 ⟨hne.symm, ?_⟩
    rcases htouch with h | h
    · exact ⟨f.l, Or.inl rfl, h⟩
    · exact ⟨f.r, Or.inr rfl, h⟩
  exact (R.proposition_local s).neighbors f (R.angular hf) e hadj

lemma initial_rel_speed :
    ‖R.P.v e.l e.r 0‖ ≤ 2 * A.M := by
  have hl := R.initial_speed e.l
  have hr := R.initial_speed e.r
  exact (norm_sub_le _ _).trans (by linarith)

lemma mass_le_Cvel : A.M ≤ R.Cvel := by
  rw [← R.vel_cost]
  unfold core
  linarith [A.D.B.hEmax, tidal_nn A, Nat.cast_nonneg (α := ℝ) R.q.K]

lemma initial_below_Csp : ‖R.P.v e.l e.r 0‖ < R.Csp := by
  have h := R.initial_rel_speed (e := e)
  have hM := R.mass_le_Cvel
  unfold Csp
  linarith

/-- Speed is read at the clipped time, so negative pins keep the initial velocity. -/
def speedBad (e : Edge A.n) : Set ℝ :=
  {t | R.Csp < ‖R.P.v e.l e.r (max t 0)‖}

lemma speedBad_subset (s : R.Stopped) (l : R.light) (e : Edge A.n) :
    R.speedBad e ∩ Ioc 0 R.P.s ⊆
      ⋃ f ∈ ({f | f.touch e.l ∧ R.deep f ∧ R.N ^ (-R.q.c) ≤ R.G.Q f} ∪
        {f | f.touch e.r ∧ R.deep f ∧ R.N ^ (-R.q.c) ≤ R.G.Q f}),
        R.positiveWindow f := by
  intro t ht
  have htJ : t ∈ R.P.J := ⟨ht.2.1.le, ht.2.2⟩
  have hclip : max t 0 = t := max_eq_left ht.2.1.le
  have hv : R.Csp < ‖R.P.v e.l e.r t‖ := by
    simpa [speedBad, hclip] using ht.1
  rcases R.speed_excess s l htJ hv with ⟨f, hf, hd, hq, hw⟩ | ⟨f, hf, hd, hq, hw⟩
  · refine mem_iUnion.2 ⟨f, mem_iUnion.2 ⟨?_, ⟨hw, ht.2⟩⟩⟩
    exact Or.inl ⟨hf, hd, hq⟩
  · refine mem_iUnion.2 ⟨f, mem_iUnion.2 ⟨?_, ⟨hw, ht.2⟩⟩⟩
    exact Or.inr ⟨hf, hd, hq⟩

lemma spike_sources_subsingleton (s : R.Stopped) (i : Fin A.n) :
    {f | f.touch i ∧ R.deep f ∧ R.N ^ (-R.q.c) ≤ R.G.Q f}.Subsingleton := by
  intro f hf g hg
  exact R.matching_deep s hf.2.1 hg.2.1 hf.1 hg.1

lemma touch_endpoint (h : f.touch e.l ∨ f.touch e.r) :
    e.touch f.l ∨ e.touch f.r := by
  rcases h with h | h
  · rcases h with h | h
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inr (Or.inl h.symm)
  · rcases h with h | h
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr (Or.inr h.symm)

lemma tested_weight (s : R.Stopped) (l : R.light)
    (hw : R.G.w e ≤ R.N ^ (7 / 10 : ℝ))
    (hN : boostC A * (R.G.path e).Z * R.N ^ (7 / 10 : ℝ) <
      R.N * (R.N ^ (-R.q.c)) ^ 2)
    {t : ℝ} (ht : t ∈ R.P.J) (hv : R.Csp < ‖R.P.v e.l e.r t‖) :
    R.G.w e ≤ R.N ^ R.L.lamStar := by
  rcases R.speed_excess s l ht hv with ⟨f, hf, hd, hq, _⟩ | ⟨f, hf, hd, hq, _⟩
  · have hne : e ≠ f := by
      intro heq
      have := R.deep_weight_large s (f := e) (by simpa [heq] using hd)
        (by simpa [heq] using hq) hN
      linarith
    exact R.neighbor_light s hd hne (touch_endpoint (e := e) (f := f) (Or.inl hf))
  · have hne : e ≠ f := by
      intro heq
      have := R.deep_weight_large s (f := e) (by simpa [heq] using hd)
        (by simpa [heq] using hq) hN
      linarith
    exact R.neighbor_light s hd hne (touch_endpoint (e := e) (f := f) (Or.inr hf))

lemma spike_scale_identity {N Z w : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) (hw : 0 ≤ w) :
    N⁻¹ * N ^ ((1 : ℝ) / 3) * Real.sqrt (N * (Z * w)) =
      N ^ (-(1 : ℝ) / 6) * Real.sqrt (Z * w) := by
  have hsqrt : Real.sqrt (N * (Z * w)) = Real.sqrt N * Real.sqrt (Z * w) :=
    Real.sqrt_mul hN.le _
  rw [hsqrt, Real.sqrt_eq_rpow]
  have hpow : N⁻¹ * N ^ ((1 : ℝ) / 3) * N ^ ((1 : ℝ) / 2) = N ^ (-(1 : ℝ) / 6) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hN, ← Real.rpow_add hN]
    ring_nf
  calc
    N⁻¹ * N ^ ((1 : ℝ) / 3) * (N ^ ((1 : ℝ) / 2) * Real.sqrt (Z * w))
        = (N⁻¹ * N ^ ((1 : ℝ) / 3) * N ^ ((1 : ℝ) / 2)) * Real.sqrt (Z * w) := by ring
    _ = N ^ (-(1 : ℝ) / 6) * Real.sqrt (Z * w) := by rw [hpow]

lemma K_power :
    R.K = 288 * A.b ^ (13 * Settings.power (profilePower A)) := by
  unfold Trial.K Local.Edges.common Trial.C Settings.C
  rw [R.scale, ← pow_mul]
  ring

lemma block_inv_le : (R.G.path e).ℓ⁻¹ ≤ A.b ^ Settings.power (profilePower A) := by
  have h := R.ready.block
  change (blockLen A.T A.n)⁻¹ ≤ R.C at h
  have hC : R.C = A.b ^ Settings.power (profilePower A) := by
    unfold Trial.C Settings.C
    rw [R.scale]
  have hℓ : (R.G.path e).ℓ = blockLen A.T A.n := rfl
  rw [hℓ]
  exact h.trans_eq hC

end
end NewtonI.Physical.Trial
