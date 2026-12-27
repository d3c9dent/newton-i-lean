import CoulombR3.Section3.PinsProfile
import NewtonI.Pins.Uniform
import NewtonI.Pins.Exact

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Trial Cover Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical

/-- Time support of one edge measure. -/
def edgeSupport {A : Cover.Family} (R : Trial A) (e : Edge A.n) : Set ℝ :=
  Icc (-(R.G.path e).d) (R.G.path e).s

/-- Recent-window centre. It depends on the history and the edge only. -/
def recentCentre {A : Cover.Family} (R : Trial A) (e : Edge A.n) : ℝ :=
  CoulombR3.Section3.Pins.firstMin (-(R.G.path e).a) (R.G.path e).T
    (fun z => PrefixMass.mass (R.G.μ e) (PrefixMass.tailSet R.G.Δ z) (R.G.path e).s)

def recentBad {A : Cover.Family} (R : Trial A) (e : Edge A.n) : Set ℝ :=
  {t | R.G.Δ < |t - recentCentre R e|}

lemma recentCentre_spec {A : Cover.Family} (R : Trial A) (e : Edge A.n) :
    recentCentre R e ∈ Icc (-(R.G.path e).a) (R.G.path e).T ∧
      R.G.R e = (R.G.μ e).real {t | R.G.Δ < |t - recentCentre R e|} :=
  by
    let := (R.G.extra e).ω.finite
    let := (R.G.extra e).ω.nonatomic
    have le : -(R.G.path e).a ≤ (R.G.path e).T := by
      linarith [(R.G.path e).time,(R.G.path e).back]
    have c := (PrefixMass.tails (R.G.μ e)
      (show 0 ≤ R.G.Δ from Real.rpow_nonneg R.nn.le _)).comp
      ((continuous_const (y:=(R.G.path e).s)).prodMk (continuous_id (X:=ℝ)))
    have k := (CoulombR3.Section3.Pins.firstMin_spec le c.continuousOn).1
    refine ⟨k.1,?_⟩
    obtain ⟨z,hz,eq,j⟩ := isCompact_Icc.exists_sInf_image_eq_and_le
      (nonempty_Icc.mpr le) c.continuousOn
    exact eq.trans ((le_antisymm (j _ k.1) (k.2 z hz)).trans
      (PrefixMass.at_end ((R.G.extra e).ω.end_time (R.G.path e).origin) _))

lemma recentCentre_mass {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    (hr : R.G.recent R.L e) :
    (R.G.μ e).real (recentBad R e) ≤ R.N ^ (-(1 / 1000 : ℝ)) := by
  have := (recentCentre_spec R e).2
  change (R.G.μ e).real {t | R.G.Δ < |t - recentCentre R e|} ≤ _
  rw [← this]
  exact hr.2

lemma recentCentre_span {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    (hr : R.G.recent R.L e) (hd : R.N ^ (-R.L.a / 2) < R.G.star e) :
    Icc (R.quant e (1 / 10)) (R.quant e (9 / 10)) ⊆
      Icc (recentCentre R e - R.G.Δ) (recentCentre R e + R.G.Δ) := by
  have hspec := recentCentre_spec R e
  refine (R.G.extra e).law.central ?_
  have hl : 0 < Real.log R.N := Real.log_pos R.G.N_one
  have h₁ : R.G.star e ≤ Real.log R.N * R.G.w e := (R.G.extra e).star_le
  have h₂ : 10 ≤ R.N ^ R.L.chi :=
    (show 10 ≤ R.K by linarith [R.sync_large]).trans R.ready.common
  have h₃ := mul_le_mul (mul_le_mul h₂ R.ready.sizes.2.1 hl.le
      (Real.rpow_pos_of_pos R.nn _).le)
    hr.2 (show 0 ≤ R.G.R e by rw [hspec.2]; exact measureReal_nonneg)
    (mul_nonneg (Real.rpow_pos_of_pos R.nn _).le (Real.rpow_pos_of_pos R.nn _).le)
  change 10 * Real.log R.N * R.G.R e ≤
    R.N ^ R.L.chi * R.N ^ R.L.nu * R.N ^ (-(1 / 1000 : ℝ)) at h₃
  rw [← Real.rpow_add R.nn, ← Real.rpow_add R.nn] at h₃
  have h₄ : 10 * Real.log R.N * R.G.R e < Real.log R.N * R.G.w e :=
    (h₃.trans (Real.rpow_le_rpow_of_exponent_le R.one R.sync_small.2)).trans_lt
      (hd.trans_le h₁)
  change (R.G.μ e).real _ < R.G.w e / 10
  rw [← hspec.2]
  apply lt_of_mul_lt_mul_left _ hl.le
  linarith

lemma speedBad_meas_support {A : Cover.Family} (R : Trial A) (e : Edge A.n) :
    MeasurableSet (R.speedBad e ∩ edgeSupport R e) := by
  let P := R.G.path e
  have hclip : Continuous P.clip := by
    unfold Pulse.clip
    fun_prop
  have hcont : Continuous fun t => ‖R.P.v e.l e.r (P.clip t)‖ :=
    ((R.P.cv e.l e.r).comp_continuous hclip P.clip_mem).norm
  have hset : R.speedBad e ∩ edgeSupport R e =
      edgeSupport R e ∩ {t | R.Csp < ‖R.P.v e.l e.r (P.clip t)‖} := by
    ext t
    constructor
    · intro ht
      have ht0 : 0 < t := by
        by_contra hle
        exact R.speedBad_off_positive e (le_of_not_gt hle) ht.1
      have hclip' : P.clip t = t := by
        unfold Pulse.clip
        rw [max_eq_left ht0.le, min_eq_right ht.2.2]
      refine ⟨ht.2, ?_⟩
      simpa [speedBad, max_eq_left ht0.le, hclip'] using ht.1
    · intro ht
      have ht0 : 0 < t := by
        by_contra hle
        have : P.clip t = 0 := by
          unfold Pulse.clip
          rw [max_eq_right (le_of_not_gt hle), min_eq_right P.origin]
        have hbad : R.Csp < ‖R.P.v e.l e.r 0‖ := by
          simpa [this] using ht.2
        exact (not_lt_of_ge hbad.le) (R.initial_below_Csp (e := e))
      have hclip' : P.clip t = t := by
        unfold Pulse.clip
        rw [max_eq_left ht0.le, min_eq_right ht.1.2]
      refine ⟨?_, ht.1⟩
      simpa [speedBad, max_eq_left ht0.le, hclip'] using ht.2
  rw [hset]
  exact measurableSet_Icc.inter (measurableSet_lt measurable_const hcont.measurable)

lemma centreBad_meas {A : Cover.Family} (R : Trial A) (e : Edge A.n) (d₂ : ℝ) :
    MeasurableSet (centreBad R e d₂) :=
  measurableSet_lt measurable_const
    (measurable_id.sub measurable_const).abs

lemma recentBad_meas {A : Cover.Family} (R : Trial A) (e : Edge A.n) :
    MeasurableSet (recentBad R e) :=
  measurableSet_lt measurable_const
    (measurable_id.sub measurable_const).abs

/-- Unified exceptional times on one edge. Conditional pieces are empty
when the paper does not impose that restriction. -/
def edgeException {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    (d₂ : ℝ) : Set ℝ :=
  (edgeSupport R e)ᶜ ∪ R.pointBad e d₂ ∪
    (if R.G.w e ≤ R.N ^ (7 / 10 : ℝ) then R.speedBad e ∩ edgeSupport R e else ∅) ∪
    (if R.G.isolated R.L e ∧ R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e then
      centreBad R e d₂ else ∅) ∪
    (if R.G.recent R.L e ∧ R.N ^ (-R.L.a / 2) < R.G.star e then
      recentBad R e else ∅)

lemma edgeException_meas {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    (d₂ : ℝ) : MeasurableSet (edgeException R e d₂) := by
  refine ((((measurableSet_Icc.compl.union (R.pointBad_meas e d₂)).union ?_).union
    ?_).union ?_)
  · split_ifs
    · exact speedBad_meas_support R e
    · exact MeasurableSet.empty
  · split_ifs
    · exact centreBad_meas R e d₂
    · exact MeasurableSet.empty
  · split_ifs
    · exact recentBad_meas R e
    · exact MeasurableSet.empty

lemma edgeException_time {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    {d₂ t : ℝ} (ht : t ∉ edgeException R e d₂) : t ≤ A.T := by
  have hs : t ∈ edgeSupport R e := by
    by_contra h
    exact ht (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have : t ≤ R.P.s := hs.2
  exact this.trans R.P.duration

lemma edgeException_point {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    {d₂ t : ℝ} (ht : t ∉ edgeException R e d₂) :
    t ∉ R.pointBad e d₂ :=
  fun h => ht (Or.inl (Or.inl (Or.inl (Or.inr h))))

lemma edgeException_speed {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    {d₂ t : ℝ} (hw : R.G.w e ≤ R.N ^ (7 / 10 : ℝ))
    (ht : t ∉ edgeException R e d₂) : t ∉ R.speedBad e := by
  intro h
  have hs : t ∈ edgeSupport R e := by
    by_contra hsupp
    exact ht (Or.inl (Or.inl (Or.inl (Or.inl hsupp))))
  have : t ∈ R.speedBad e ∩ edgeSupport R e := ⟨h, hs⟩
  have hpiece :
      (if R.G.w e ≤ R.N ^ (7 / 10 : ℝ) then R.speedBad e ∩ edgeSupport R e
        else ∅) = R.speedBad e ∩ edgeSupport R e := by
    simp [hw]
  exact ht (Or.inl (Or.inl (Or.inr (by simpa [hpiece] using this))))

lemma edgeException_centre {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    {d₂ t : ℝ} (hi : R.G.isolated R.L e)
    (hw : R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e)
    (ht : t ∉ edgeException R e d₂) : t ∉ centreBad R e d₂ := by
  intro h
  have hpiece :
      (if R.G.isolated R.L e ∧ R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e then
        centreBad R e d₂ else ∅) = centreBad R e d₂ := by
    simp [hi, hw]
  exact ht (Or.inl (Or.inr (by simpa [hpiece] using h)))

lemma edgeException_recent {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    {d₂ t : ℝ} (hr : R.G.recent R.L e)
    (hd : R.N ^ (-R.L.a / 2) < R.G.star e)
    (ht : t ∉ edgeException R e d₂) : t ∉ recentBad R e := by
  intro h
  have hpiece :
      (if R.G.recent R.L e ∧ R.N ^ (-R.L.a / 2) < R.G.star e then
        recentBad R e else ∅) = recentBad R e := by
    simp [hr, hd]
  exact ht (Or.inr (by simpa [hpiece] using h))

lemma edgeException_mass {A : Cover.Family} (R : Trial A) (e : Edge A.n)
    {bg : Background} {err : ℝ}
    (hN : 1 ≤ R.N) (hcard : (4 : ℝ) ≤ R.N ^ (d2 bg / 2))
    (hspeed : R.G.w e ≤ R.N ^ (7 / 10 : ℝ) →
      (R.G.μ e).real (R.speedBad e) ≤
        R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e)
    (hpoint : (R.G.μ e).real (R.pointBad e (d2 bg)) ≤
      R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e)
    (hcentre : R.G.isolated R.L e → R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
      (R.G.μ e).real (centreBad R e (d2 bg)) ≤
        R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e)
    (hrecent : R.G.recent R.L e → R.N ^ (-R.L.a / 2) < R.G.star e →
      (R.G.μ e).real (recentBad R e) ≤
        R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e) :
    (R.G.μ e).real (edgeException R e (d2 bg)) ≤
      R.N ^ (-d2 bg) * R.G.w e := by
  have : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  let piece : Fin 4 → Set ℝ := fun i =>
    if i = 0 then R.pointBad e (d2 bg)
    else if i = 1 then
      (if R.G.w e ≤ R.N ^ (7 / 10 : ℝ) then R.speedBad e ∩ edgeSupport R e else ∅)
    else if i = 2 then
      (if R.G.isolated R.L e ∧ R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e then
        centreBad R e (d2 bg) else ∅)
    else
      (if R.G.recent R.L e ∧ R.N ^ (-R.L.a / 2) < R.G.star e then
        recentBad R e else ∅)
  have hpiece : ∀ i, (R.G.μ e).real (piece i) ≤
      R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w e := by
    intro i
    fin_cases i
    · simpa [piece] using hpoint
    · by_cases hw : R.G.w e ≤ R.N ^ (7 / 10 : ℝ)
      · have hsub : R.speedBad e ∩ edgeSupport R e ⊆ R.speedBad e :=
          inter_subset_left
        haveI : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
        have := (measureReal_mono hsub (measure_ne_top _ _)).trans (hspeed hw)
        simpa [piece, hw] using this
      · simp [piece, hw]
        positivity
    · by_cases hc : R.G.isolated R.L e ∧ R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e
      · simpa [piece, hc] using hcentre hc.1 hc.2
      · simp [piece, hc]
        positivity
    · by_cases hr : R.G.recent R.L e ∧ R.N ^ (-R.L.a / 2) < R.G.star e
      · simpa [piece, hr] using hrecent hr.1 hr.2
      · simp [piece, hr]
        positivity
  have hfin : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  have hunion := @Trial.finite_bad_union (Fin 4) _ (R.G.μ e) hfin piece
    (R.G.w e) (d2 bg) R.N (R.G.extra e).w_pos.le hN (d2_pos bg)
    (by simpa using hcard) hpiece
  have hnull : (R.G.μ e).real (edgeSupport R e)ᶜ = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
    exact R.edge_compl_null e
  have hsub : edgeException R e (d2 bg) ⊆
      (edgeSupport R e)ᶜ ∪ ⋃ i, piece i := by
    intro t ht
    rcases ht with (((h | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨0, by simpa [piece] using h⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨1, by simpa [piece] using h⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨2, by simpa [piece] using h⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨3, by simpa [piece] using h⟩)
  haveI : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  have hmass := measureReal_mono (μ := R.G.μ e) hsub (measure_ne_top _ _)
  have hsum : (R.G.μ e).real ((edgeSupport R e)ᶜ ∪ ⋃ i, piece i) ≤
      R.N ^ (-d2 bg) * R.G.w e := by
    refine (measureReal_union_le (μ := R.G.μ e) _ _).trans ?_
    rw [hnull, zero_add]
    exact hunion
  exact hmass.trans hsum

/-- Pair-coordinate form of the unified exception set. -/
def pairException {A : Cover.Family} (R : Trial A) (d₂ : ℝ) :
    PairId A.n → Set ℝ :=
  fun e => edgeException R (R.label e) d₂

lemma pairException_mass_uniform (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.Stopped → R.traceSize →
        (∀ e : PairId A.n, MeasurableSet (pairException R (d2 bg) e)) ∧
        (∀ e : PairId A.n, ∀ t ∉ pairException R (d2 bg) e, t ≤ A.T) ∧
        (∀ e ∈ (Complete A.n).edgeSet,
          (R.eventμ e).real (pairException R (d2 bg) e) ≤
            R.N ^ (-d2 bg) * R.eventW e) ∧
        (∀ e : Edge A.n, ∀ t ∉ edgeException R e (d2 bg),
          t ∉ R.pointBad e (d2 bg) ∧
          (R.G.w e ≤ R.N ^ (7 / 10 : ℝ) → t ∉ R.speedBad e) ∧
          (R.G.isolated R.L e → R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
            t ∉ centreBad R e (d2 bg)) ∧
          (R.G.recent R.L e → R.N ^ (-R.L.a / 2) < R.G.star e →
            t ∉ recentBad R e)) ∧
        (∀ e : PairId A.n,
          (R.eventμ e).real (pairException R (d2 bg) e) ≤
            R.N ^ (-d2 bg) * R.eventW e) := by
  have hd2 : 0 < d2 bg / 2 := by
    have := d2_pos bg
    positivity
  filter_upwards [pins_exception_with_recent bg herr, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd2).eventually_ge_atTop 4),
    recent_ratio_numeric bg] with n hp hn hcard hratio
  intro A hnA hm R hq hs ht
  have hp' := hp hnA hm R hq hs ht
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hN1 : 1 ≤ R.N := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa [hN] using this
  have hcard' : (4 : ℝ) ≤ R.N ^ (d2 bg / 2) := by simpa [hN] using hcard
  have hspeed := hp'.1
  have hpoint := hp'.2.1
  have hcentre := hp'.2.2.1
  have hmass_one (e : PairId A.n) :
      (R.eventμ e).real (pairException R (d2 bg) e) ≤
        R.N ^ (-d2 bg) * R.eventW e := by
    have hrecentMass :
        R.G.recent R.L (R.label e) →
          R.N ^ (-R.L.a / 2) < R.G.star (R.label e) →
          (R.G.μ (R.label e)).real (recentBad R (R.label e)) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) * R.G.w (R.label e) := by
      intro hr hd
      obtain ⟨z, hz, hmass⟩ := hp'.2.2.2 (R.label e) hr hd
      -- The chosen centre is the tail centre, so the same mass bound applies.
      have hmass' := recentCentre_mass R (R.label e) hr
      have hstar : R.G.star (R.label e) ≤
          Real.log R.N * R.G.w (R.label e) := (R.G.extra _).star_le
      have hlog : 0 < Real.log R.N := Real.log_pos R.G.N_one
      have hw : R.N ^ (-R.L.a / 2) / Real.log R.N < R.G.w (R.label e) := by
        have := hd.trans_le hstar
        exact (div_lt_iff₀ hlog).2 (by simpa [mul_comm] using this)
      have ha : R.L.a = (testParams bg).a := by
        change R.q.test.a = (testParams bg).a
        rw [hq]
        rfl
      have hratio' :
          Real.log R.N * R.N ^ (R.L.a / 2) * R.N ^ (-(1 : ℝ) / 1000) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) := by
        simpa [hN, ha] using hratio
      have hpos : 0 < R.N ^ (-R.L.a / 2) / Real.log R.N :=
        div_pos (Real.rpow_pos_of_pos R.nn _) hlog
      have hdiv :
          R.N ^ (-(1 / 1000 : ℝ)) / (R.N ^ (-R.L.a / 2) / Real.log R.N) ≤
            R.N ^ (-(3 : ℝ) / 2 * d2 bg) := by
        have hrew :
            R.N ^ (-(1 / 1000 : ℝ)) / (R.N ^ (-R.L.a / 2) / Real.log R.N) =
              Real.log R.N * R.N ^ (R.L.a / 2) * R.N ^ (-(1 / 1000 : ℝ)) := by
          have hneg : R.N ^ (-R.L.a / 2) = (R.N ^ (R.L.a / 2))⁻¹ := by
            rw [← Real.rpow_neg R.nn.le]
            congr 1
            ring
          field_simp [hlog.ne', hneg]
          rw [← Real.rpow_add R.nn]
          ring_nf
          exact (Real.rpow_zero _).symm
        rw [hrew]
        convert hratio' using 2
        ring_nf
      have := (div_le_iff₀ hpos).1 hdiv
      exact hmass'.trans (this.trans (mul_le_mul_of_nonneg_left hw.le
        (Real.rpow_nonneg R.nn.le _)))
    have := edgeException_mass (bg := bg) (err := err) R (R.label e) hN1 hcard'
      (hspeed (R.label e)) (hpoint (R.label e))
      (hcentre (R.label e)) hrecentMass
    simpa [pairException, eventμ, eventW] using this
  refine ⟨fun e => edgeException_meas R (R.label e) (d2 bg),
    fun e t ht => edgeException_time R (R.label e) ht,
    fun e _ => hmass_one e, ?_, hmass_one⟩
  intro e t ht
  exact ⟨edgeException_point R e ht, fun hw => edgeException_speed R e hw ht,
    fun hi hw => edgeException_centre R e hi hw ht,
    fun hr hd => edgeException_recent R e hr hd ht⟩

end
end NewtonI.Physical

