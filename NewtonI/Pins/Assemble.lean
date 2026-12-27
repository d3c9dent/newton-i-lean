import NewtonI.Pins.TwoMeasure
import NewtonI.Pins.NewtimeAux
import NewtonI.Pins.Move
import NewtonI.Pins.Goodtimes
import NewtonI.Parameters.Main

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Trial Cover Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open scoped Classical

/-- Arbitrary-move budget: prescribed edges, at most `2G` omitted chords,
each synchronized cycle of length at most `k_max`, and one newtime seed. -/
def Marb (bg : Background) (Mp : ℕ) : ℕ :=
  Mp + 2 * (Gcut bg) * kCyc bg + (Gcut bg) + 1

def Ustar (B : ℝ) (bg : Background) (Mp : ℕ) : ℝ :=
  variationCap B (Marb bg Mp)

def C10 (B : ℝ) (bg : Background) (Mp : ℕ) : ℝ :=
  4 + Ustar B bg Mp + 200

def C9of (B : ℝ) (bg : Background) (Mp : ℕ) : ℝ :=
  C10 B bg Mp + 6

lemma C9of_ge (B : ℝ) (bg : Background) (Mp : ℕ) :
    C10 B bg Mp + 4 ≤ C9of B bg Mp := by
  unfold C9of
  linarith

lemma C9of_one {B : ℝ} (hB : 1 ≤ B) (bg : Background) (Mp : ℕ) :
    1 ≤ C9of B bg Mp := by
  unfold C9of C10 Ustar variationCap
  have : 0 ≤ B := le_trans (by norm_num) hB
  have : 0 ≤ (Marb bg Mp : ℝ) := Nat.cast_nonneg _
  linarith

/-- The scaled newtime measure keeps the edge weight on the traverse. -/
lemma newtime_target_mass {A : Cover.Family} (R : Trial A)
    (s : R.Stopped) {e : Edge A.n} (hd : R.deep e)
    (hmass : 1 ≤ (R.newtimeMeasure s hd).real univ) :
    R.G.w e ≤
      (ENNReal.ofReal (R.G.w e) • R.newtimeMeasure s hd).real
        (R.traverse s hd) := by
  have hw : 0 ≤ R.G.w e := (R.G.extra e).w_pos.le
  have hsupp : (R.newtimeMeasure s hd).real (R.traverse s hd) =
      (R.newtimeMeasure s hd).real univ := by
    have htr : MeasurableSet (R.traverse s hd) := measurableSet_Icc
    simp [newtimeMeasure, measureReal_ennreal_smul_apply, measureReal_restrict_apply htr,
      measureReal_restrict_apply_univ]
  have hscale :
      (ENNReal.ofReal (R.G.w e) • R.newtimeMeasure s hd).real (R.traverse s hd) =
        R.G.w e * (R.newtimeMeasure s hd).real (R.traverse s hd) := by
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hw]
  rw [hscale, hsupp]
  exact le_mul_of_one_le_right hw hmass

/-- Outside the arbitrary-move set, a nontrivial restriction is a heavy or
angular strong-centre edge, and non-exceptional times lie in one block.
Coverage of fused, prescribed, and unsync edges is required only on
`H.edgeSet`, matching `Windows.changes`. -/
lemma good_changes {A : Cover.Family} (R : Trial A) (s : R.Stopped)
    (bg : Background) {Mp : ℕ} (P : Prescribed R Mp) (iq : PairId A.n → Prop)
    (H : (Complete A.n).Subgraph) (move : Finset (PairId A.n))
    (hpres : ∀ e ∈ H.edgeSet, e ∈ P.edges → e ∈ move)
    (hpair : ∀ e ∈ H.edgeSet, R.G.fuse R.L (R.label e) → e ∈ move)
    (hiq : ∀ e ∈ H.edgeSet, iq e → e ∈ move)
    (hshift : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N)
    (hheavyC : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20))
    (hlam : 2 * R.L.lam ≤ (7 : ℝ) / 10)
    (hchi : 3 * R.L.chi ≤ (1 : ℝ) / 20)
    (hnu : 2 * R.L.nu ≤ (9 : ℝ) / 20)
    (e : PairId A.n) (he : e ∈ H.edgeSet) (hnot : e ∉ move)
    (hQ : goodQ R bg P iq e ≠ univ)
    {x y : ℝ}
    (hx : x ∉ pairException R (d2 bg) e)
    (hy : y ∉ pairException R (d2 bg) e) :
    |x - y| < blockLen A.T R.N := by
  have hp : e ∉ P.edges := fun h => hnot (hpres e he h)
  have hiq' : ¬ iq e := fun h => hnot (hiq e he h)
  have hs : strongCentreReq R P e := by
    by_contra hs
    exact hQ (goodQ_eq_univ R bg P iq hp hiq' hs)
  have hiso := hs.1
  have hw := hs.2.1
  have hcase := hs.2.2
  have hwidth : R.G.h (R.label e) ≤ R.N ^ (-(2 : ℝ) * R.L.nu) := by
    rcases hcase with hpres' | hheavy | hθ
    · exact (hp hpres').elim
    · exact heavy_width R s (R.label e) hheavy hheavyC hlam hchi hnu
    · have hnf : ¬ R.G.fuse R.L (R.label e) := fun hf => hnot (hpair e he hf)
      have hQlow : R.N ^ (-(1 / 3 : ℝ) + R.L.nu) ≤ R.G.Q (R.label e) :=
        le_of_lt (lt_of_not_ge hnf)
      exact angle_width R s (R.label e) ⟨hiso, hθ⟩ hQlow
  have hxC : x ∉ centreBad R (R.label e) (d2 bg) :=
    edgeException_centre R (R.label e) hiso hw hx
  have hyC : y ∉ centreBad R (R.label e) (d2 bg) :=
    edgeException_centre R (R.label e) hiso hw hy
  have hdiam := centre_diam R (R.label e) hxC hyC
  have hle : |x - y| ≤ 2 * R.N ^ (d2 bg) * R.N ^ (-(2 : ℝ) * R.L.nu) := by
    refine hdiam.trans ?_
    gcongr
  have hpow : R.N ^ (d2 bg) * R.N ^ (-(2 : ℝ) * R.L.nu) =
      R.N ^ (d2 bg - 2 * R.L.nu) := by
    rw [← Real.rpow_add R.nn]
    congr 1
    ring
  have : |x - y| ≤ 2 * R.N ^ (d2 bg - 2 * R.L.nu) := by
    convert hle using 1
    rw [mul_assoc, hpow]
  exact this.trans_lt hshift

lemma good_windows {A : Cover.Family} (R : Trial A) (s : R.Stopped)
    (bg : Background) {Mp : ℕ} (P : Prescribed R Mp) (iq : PairId A.n → Prop)
    (H : (Complete A.n).Subgraph) (D : Finset (PairId A.n))
    (hcard : D.card ≤ Marb bg Mp)
    (hpres : ∀ e ∈ H.edgeSet, e ∈ P.edges → e ∈ D)
    (hpair : ∀ e ∈ H.edgeSet, R.G.fuse R.L (R.label e) → e ∈ D)
    (hiq : ∀ e ∈ H.edgeSet, iq e → e ∈ D)
    (hshift : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N)
    (hheavyC : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20))
    (hlam : 2 * R.L.lam ≤ (7 : ℝ) / 10)
    (hchi : 3 * R.L.chi ≤ (1 : ℝ) / 20)
    (hnu : 2 * R.L.nu ≤ (9 : ℝ) / 20)
    (hcompat : CompatibleIQ R P iq)
    (hstrong : ∀ e : Edge A.n, R.G.isolated R.L e →
      R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
      (R.G.μ e).real (strongCentreBad R e bg) ≤ (1 : ℝ) / 100 * R.G.w e) :
    Windows H R.eventμ A.T R.N (Marb bg Mp)
      (pairException R (d2 bg)) (goodQ R bg P iq) := by
  refine ⟨fun e _ => goodQ_mass R bg P iq hcompat hstrong e, ⟨D, hcard, ?_⟩⟩
  intro e he hnot hQ x hx y hy
  exact good_changes R s bg P iq H D hpres hpair hiq hshift hheavyC hlam hchi hnu
    e he hnot hQ hy hx

lemma fixed_width_bounds (bg : Background) :
    2 * lam bg ≤ (7 : ℝ) / 10 ∧
    3 * chiMin bg ≤ (1 : ℝ) / 20 ∧
    2 * nu bg ≤ (9 : ℝ) / 20 := by
  have hlam := lam_small bg
  have hnu := nu_small bg
  have hchi : chiMin bg = nu bg / 1000 := rfl
  have hsmall : (10 : ℝ) ^ (-8 : ℤ) < 1 := by norm_num
  constructor
  · have hnum : (2 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) < 7 / 10 := by norm_num
    have h2 : 2 * lam bg < 2 * (10 : ℝ) ^ (-8 : ℤ) :=
      mul_lt_mul_of_pos_left hlam (by norm_num)
    exact (h2.trans hnum).le
  constructor
  · rw [hchi]
    have : nu bg < 1 := by
      have := hnu
      have : lam bg < 1 := lt_trans hlam hsmall
      linarith
    linarith
  · have : nu bg < 1 := by
      have : lam bg < 1 := lt_trans hlam hsmall
      linarith [hnu]
    linarith

lemma eventually_heavy_const (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt 41 * ((n : ℝ) ^ ((qChoice bg err herr).κ *
        (Settings.power bg.p : ℝ))) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  have hκ := kappa_pos bg herr
  have hpow : (0 : ℝ) ≤ Settings.power bg.p := Nat.cast_nonneg _
  have hsmall : 3 * ((qChoice bg err herr).κ * (Settings.power bg.p : ℝ)) <
      (1 : ℝ) / 20 := by
    have hfit := (settings_fits bg herr (C1choice_pos bg)).exponent
    -- `13 * (κ * power) < chi ≤ 1`, hence the cubic exponent is below `1/20`.
    have hchi : (testParams bg).chi < (1 : ℝ) / 1000 := by
      have := nu_small bg
      have := lam_small bg
      rw [test_chi]
      unfold chiMin
      have hsmall : (10 : ℝ) ^ (-8 : ℤ) < 1 := by norm_num
      linarith
    have hκp : (qChoice bg err herr).κ * (Settings.power bg.p : ℝ) <
        (1 : ℝ) / 13000 := by
      have := hfit
      have hp : (settings bg err herr (C1choice bg) (C1choice_pos bg)).test.chi =
          (testParams bg).chi := rfl
      have hκq : (qChoice bg err herr).κ =
          (settings bg err herr (C1choice bg) (C1choice_pos bg)).κ := rfl
      rw [hp] at this
      rw [hκq]
      nlinarith
    nlinarith
  have hgap : 0 < (1 : ℝ) / 20 -
      3 * ((qChoice bg err herr).κ * (Settings.power bg.p : ℝ)) := sub_pos.2 hsmall
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hgap).eventually_ge_atTop (Real.sqrt 41))] with n hn hN
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hC : ((n : ℝ) ^ ((qChoice bg err herr).κ *
      (Settings.power bg.p : ℝ))) ^ 3 =
      (n : ℝ) ^ (3 * ((qChoice bg err herr).κ * (Settings.power bg.p : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    ring_nf
  rw [hC]
  have hmul := mul_le_mul_of_nonneg_right hN
    (Real.rpow_nonneg hnpos.le
      (3 * ((qChoice bg err herr).κ * (Settings.power bg.p : ℝ))))
  refine hmul.trans_eq ?_
  rw [← Real.rpow_add hnpos]
  congr 1
  ring

lemma eventually_exception_rare (bg : Background) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-d2 bg) ≤ (1 : ℝ) / 120 := by
  have hd := d2_pos bg
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hd).eventually_ge_atTop 120)] with n hn hpow
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ d2 bg := Real.rpow_pos_of_pos hN _
  rw [Real.rpow_neg hN.le, inv_le_comm₀ hpos (by norm_num)]
  simpa using hpow

/-- Admissible lists produced by `Windows.pay` carry the stamp budget and
the path variation supplied by `close_times`. -/
lemma admissible_tracks {A : Cover.Family} (R : Trial A)
    {H : (Complete A.n).Subgraph} {B : ℝ} {M : ℕ}
    {E Q : PairId A.n → Set ℝ} {t : PairId A.n → ℝ}
    (_hn : 3 ≤ R.N)
    (ht : t ∈ admissible H A.T R.P.sample B M E Q) :
    stampVariation (restamp H (bins (Fin A.n) A.T R.P.sample) t) ≤
        variationCap B M ∧
      Tracks H A.T t (4 + variationCap B M + 200) :=
  ht.2

/-- Ordinary `l:goodtimes`, without the newtime replacement.
`B` is chosen first, then `C₉ = C₁₀(B) + 6`, then `A₀` and `N₀`.
The witnessing stamps stay those of the original list. New stamps satisfy
the `U_*` budget and every simple path has time variation at most `C₁₀ T`. -/
theorem l_goodtimes_ordinary (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (Mp : ℕ) (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      C10 ch.B bg Mp + 4 ≤ C9of ch.B bg Mp ∧
      1 ≤ C9of ch.B bg Mp ∧
      (∀ n ≥ ch.N0,
        EventualFacts bg err (C9of ch.B bg Mp) herr ch.B ch.c ch.A₀ CdaggerD n) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
        ∀ R : Trial A, R.q = qChoice bg err herr →
        R.rankControl (ranks bg err herr) ch.c ch.B →
        R.Stopped → R.traceSize →
        ∀ (Dseed : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
        R.Cases (ranks bg err herr) ch.c ch.B (alpha bg) (k1 bg err) Dseed a s →
        ∀ (P : (Complete A.n).Subgraph → R.Prescribed Mp)
          (iq : (Complete A.n).Subgraph → PairId A.n → Prop)
          (move : (Complete A.n).Subgraph → Finset (PairId A.n)),
        (∀ H, CompatibleIQ R (P H) (iq H)) →
        (∀ H, (move H).card ≤ Marb bg Mp) →
        (∀ H e, e ∈ (P H).edges → e ∈ move H) →
        (∀ H e, R.G.fuse R.L (R.label e) → e ∈ move H) →
        (∀ H e, iq H e → e ∈ move H) →
        selectionZ (R.marked (ranks bg err herr).ν) Dseed
            (ranks bg err herr).r a
            (R.paperWeight (ranks bg err herr) ch.c ch.B) / 2 ≤
          ∑ H ∈ underlying
              (Witness (ranks bg err herr).K (ranks bg err herr).g
                (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
                (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν)
                R.eventW (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s),
            retainedCost (R.marked (ranks bg err herr).ν) a
                (R.N ^ (ranks bg err herr).ζ) R.eventW H *
              (timeProduct R.eventμ H).real
                (admissible H A.T R.P.sample ch.B (Marb bg Mp)
                  (pairException R (d2 bg)) (goodQ R bg (P H) (iq H))) ∧
        ∀ H t, t ∈ admissible H A.T R.P.sample ch.B (Marb bg Mp)
            (pairException R (d2 bg)) (goodQ R bg (P H) (iq H)) →
          stampVariation (restamp H (bins (Fin A.n) A.T R.P.sample) t) ≤
              Ustar ch.B bg Mp ∧
            Tracks H A.T t (C10 ch.B bg Mp) := by
  obtain ⟨ch, hC9, hev⟩ :=
    simultaneous_selection_after_B bg herr (C9of · bg Mp)
      (fun B hB => C9of_one hB bg Mp) hCd
  refine ⟨ch, C9of_ge ch.B bg Mp, hC9, hev, ?_⟩
  filter_upwards [ch.hPins, pairException_mass_uniform bg herr,
    strong_centre_uniform bg herr, eventually_exception_rare bg,
    eventually_heavy_const bg herr, eventually_shift_lt_block bg,
    eventually_ge_atTop 3] with n hsel hmass hstrong hrare hCbound hshift hn3
  intro A hnA hm R hq hctrl hs ht Dseed a s cases P iq move hcompat hcard
    hpres hpair hiq
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hwin : ∀ H ∈ underlying
      (Witness (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r R.N (ranks bg err herr).δ (alpha bg)
        (eps bg err) ch.c ch.B (R.marked (ranks bg err herr).ν) R.eventW
        (R.paperWeight (ranks bg err herr) ch.c ch.B) Dseed s),
      Windows H R.eventμ A.T R.N (Marb bg Mp)
        (pairException R (d2 bg)) (goodQ R bg (P H) (iq H)) := by
    intro H _
    have hL : R.L = testParams bg := by
      simp [Trial.L, hq, qChoice, settings]
    have hfix := fixed_width_bounds bg
    have hshift' : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N := by
      have hnu : R.L.nu = nu bg := by
        rw [hL]
        rfl
      have hT : A.T = bg.T := hm.2.1
      simpa [hN, hnu, hT] using hshift
    have hCeq : R.C = (n : ℝ) ^ ((qChoice bg err herr).κ *
        (Settings.power bg.p : ℝ)) := by
      have hp : profilePower A = bg.p := matches_profile hm
      simp [Trial.C, hq, hp, Settings.C_eq, hnA]
    refine good_windows R hs bg (P H) (iq H) H (move H) (hcard H)
      (fun e _ hp => hpres H e hp) (fun e _ hf => hpair H e hf)
      (fun e _ hi => hiq H e hi) hshift' ?_ ?_ ?_ ?_ (hcompat H) ?_
    · simpa [hCeq, hN] using hCbound
    · have hlam : R.L.lam = lam bg := by
        rw [hL]
        rfl
      simpa [hlam] using hfix.1
    · have hchi : R.L.chi = chiMin bg := by
        rw [hL]
        exact test_chi bg
      simpa [hchi] using hfix.2.1
    · have hnu : R.L.nu = nu bg := by
        rw [hL]
        rfl
      simpa [hnu] using hfix.2.2
    · intro e hi hw
      exact hstrong hnA hm R hq hs e hi hw
  have hmE := hmass hnA hm R hq hs ht
  have hsum := hsel hnA R hctrl (pairException R (d2 bg))
    (fun e _ t ht => hmE.2.1 e t ht) hmE.1 hmE.2.2.1
    Dseed a s cases (Marb bg Mp) (fun H => goodQ R bg (P H) (iq H)) hwin
  refine ⟨hsum, ?_⟩
  intro H t htadm
  have htr := admissible_tracks R (by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    simpa [hN] using this) htadm
  simpa [Ustar, C10] using htr

end
end NewtonI.Physical
