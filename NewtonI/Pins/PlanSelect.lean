import NewtonI.Pins.PlanWindows

/-! Both of the time laws at the same thresholds, with actual graph-specific
scale lists and forest paths fixed before the prescribed sets. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace PinLedger
variable {A : Cover.Family} {H : (Complete A.n).Subgraph} {R : Trial A}
  {bg : Background} {Mp : ℕ} {err c B : ℝ} {herr : 0 < err}
  {D : (Complete A.n).Subgraph} {a s : ℕ → ℝ}

abbrev clockBudget (bg : Background) (Mp : ℕ) := budget bg Mp + 1
def baseTrack (bg : Background) (Mp : ℕ) (B : ℝ) :=
  4 + variationCap B (clockBudget bg Mp) + 200
def trackCost (bg : Background) (Mp : ℕ) (B : ℝ) :=
  (2*(Gcut bg:ℝ)+1)*(baseTrack bg Mp B+4)

lemma track_le (bg : Background) (Mp : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    baseTrack bg Mp B ≤ trackCost bg Mp B := by
  refine (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  exact le_mul_of_one_le_left
    (by unfold baseTrack variationCap; linarith only [hB,Nat.cast_nonneg (α:=ℝ) (clockBudget bg Mp)])
    (by linarith only [Nat.cast_nonneg (α:=ℝ) (Gcut bg)])

def diagTime (bg : Background) (Mp : ℕ) (B : ℝ) := trackCost bg Mp B + 6

lemma diagTime_one (bg : Background) (Mp : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    1 ≤ diagTime bg Mp B := by
  have u := track_le bg Mp B hB
  unfold baseTrack variationCap at u
  unfold diagTime
  linarith only [u,hB,Nat.cast_nonneg (α:=ℝ) (clockBudget bg Mp)]

abbrev timeCost (R : Trial A) (bg : Background) {err : ℝ} (herr : 0 < err)
    (c B : ℝ) (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ) (Mp : ℕ)
    (μ : PairId A.n → Measure ℝ)
    (Q : (Complete A.n).Subgraph → PairId A.n → Set ℝ) :=
  ∑ H ∈ underlying (Good R bg herr c B D s),
    retainedCost (R.marked (nu bg)) a (R.N ^ (ranks bg err herr).ζ) R.eventW H *
      (timeProduct μ H).real (admissible H A.T R.P.sample B (clockBudget bg Mp)
        (pairException R (d2 bg)) (Q H))

abbrev narrowCost (R : Trial A) (bg : Background) {err : ℝ} (herr : 0 < err)
    (c B : ℝ) (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ) (Mp : ℕ)
    (μ : PairId A.n → Measure ℝ)
    (Q : (Complete A.n).Subgraph → PairId A.n → Set ℝ) :=
  ∑ H ∈ underlying (Good R bg herr c B D s),
    retainedCost (R.marked (nu bg)) a (R.N ^ (ranks bg err herr).ζ) R.eventW H *
      (timeProduct μ H).real (admissible H A.T R.P.sample B (budget bg Mp)
        (pairException R (d2 bg)) (Q H))

abbrev halfZ (R : Trial A) (bg : Background) {err : ℝ} (herr : 0 < err)
    (c B : ℝ) (D : (Complete A.n).Subgraph) (a : ℕ → ℝ) :=
  selectionZ (R.marked (nu bg)) D (ranks bg err herr).r a
    (R.paperWeight (ranks bg err herr) c B) / 2

def Pays (R : Trial A) (hs : R.Stopped) (bg : Background) {err : ℝ} (herr : 0 < err)
    (c B : ℝ) (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ) (Mp : ℕ) (book : Book A.n) :=
  ∀ P : (Complete A.n).Subgraph → R.Prescribed Mp,
    (∀ H ∈ underlying (Good R bg herr c B D s), CompatibleIQ R (P H) ((book H).iq R)) →
    let Q := fun H => goodQ R bg (P H) ((book H).iq R)
    halfZ R bg herr c B D a ≤ timeCost R bg herr c B D a s Mp R.eventμ Q ∧
    (∀ h ∈ D.edgeSet, ∀ hd : R.deep (R.label h),
      R.N ^ (1 / 3 : ℝ) / (R.G.path (R.label h)).L ^ 2 ≤ R.G.w (R.label h) →
      halfZ R bg herr c B D a ≤ timeCost R bg herr c B D a s Mp (R.targetFamily hs hd)
        (fun H e => if e = h then R.traverse hs hd else Q H e)) ∧
    halfZ R bg herr c B D a ≤ narrowCost R bg herr c B D a s Mp R.eventμ Q

def AdmitsBook (R : Trial A) (bg : Background) {err : ℝ} (herr : 0 < err)
    (c B : ℝ) (Mp : ℕ) : Prop :=
  ∀ hs : R.Stopped, R.traceSize → R.pinCycles bg →
    ∀ (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
    R.Cases (ranks bg err herr) c B (alpha bg) (k1 bg err) D a s →
    (∃ book : Book A.n, ∀ H ∈ underlying (Good R bg herr c B D s), (book H).Valid bg R ∧ (book H).Unrooted bg R) ∧
    ∀ book : Book A.n, (∀ H ∈ underlying (Good R bg herr c B D s), (book H).Valid bg R) →
      Pays R hs bg herr c B D a s Mp book

theorem books_eventual (bg : Background) {err : ℝ} (herr : 0 < err) (Mp : ℕ)
    (ch : FixedChoice bg err herr)
    (trees : ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
      R.rankControl (ranks bg err herr) ch.c ch.B →
      R.smallTrees (pinLimits bg).k (dTree bg err)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R : Trial A, R.q = qChoice bg err herr →
        R.rankControl (ranks bg err herr) ch.c ch.B →
        AdmitsBook R bg herr ch.c ch.B Mp := by
  filter_upwards [ch.hPins, ch.hRetains, pairException_mass_uniform bg herr,
    strong_centre_uniform bg herr, eventually_exception_rare bg,
    eventually_heavy_const bg herr, eventually_shift_lt_block bg,
    eventually_ge_atTop 3, newtime_uniform bg herr,
    eventually_deep_scale bg, trees] with
    n hsel hret hmass hstrong hrare hCbound hshift hn3 hnew hdeep htrees
  intro A hnA hm R hq hctrl hs ht hsafe Dseed a s cases
  refine ⟨book_exists hs hq hsafe (htrees hnA R hctrl) _ _ _ _, ?_⟩
  intro book valid P hcompat Q
  have hN : R.N = (n : ℝ) := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hnN : 3 ≤ R.N := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    simpa [hN] using this
  have hmE := hmass hnA hm R hq hs ht
  have hlow := retains_retained bg herr R ch.c ch.B (hret hnA R hctrl)
    (pairException R (d2 bg)) hmE.1 hmE.2.2.2.2 Dseed a s cases hnN
  have hL : R.L = testParams bg := by
    simp [Trial.L, hq, qChoice, settings]
  have hfix := fixed_width_bounds bg
  have hshift' : 2 * R.N ^ (d2 bg - 2 * R.L.nu) < blockLen A.T R.N := by
    have hnu : R.L.nu = nu bg := by rw [hL]; rfl
    have hT : A.T = bg.T := hm.2.1
    simpa [hN, hnu, hT] using hshift
  have hCeq : R.C = (n : ℝ) ^ ((qChoice bg err herr).κ *
      (Settings.power bg.p : ℝ)) := by
    have hp : profilePower A = bg.p := matches_profile hm
    simp [Trial.C, hq, hp, Settings.C_eq, hnA]
  have hheavyC : Real.sqrt 41 * R.C ^ 3 ≤ R.N ^ ((1 : ℝ) / 20) := by
    simpa [hCeq, hN] using hCbound
  have hlam : 2 * R.L.lam ≤ (7 : ℝ) / 10 := by
    have : R.L.lam = lam bg := by rw [hL]; rfl
    simpa [this] using hfix.1
  have hchi : 3 * R.L.chi ≤ (1 : ℝ) / 20 := by
    have : R.L.chi = chiMin bg := by rw [hL]; exact test_chi bg
    simpa [this] using hfix.2.1
  have hnu : 2 * R.L.nu ≤ (9 : ℝ) / 20 := by
    have : R.L.nu = nu bg := by rw [hL]; rfl
    simpa [this] using hfix.2.2
  have hrare' : R.N ^ (-d2 bg) ≤ (1 : ℝ) / 120 := by
    simpa [hN] using hrare
  have hrareE := pairException_rare_of_mass R hmE.2.2.1 hrare'
  have wd : WidthData bg R :=
    ⟨hshift',hheavyC,hlam,hchi,hnu, fun e hi hw => hstrong hnA hm R hq hs e hi hw⟩
  have win (H) (hH : H ∈ underlying (Good R bg herr ch.c ch.B Dseed s)) :
      Windows H R.eventμ A.T R.N (budget bg Mp) (pairException R (d2 bg)) (Q H) :=
    plan_windows hs hq wd (valid H hH) hH (P H) (hcompat H hH)
  refine ⟨hsel hnA R hctrl (pairException R (d2 bg))
    (fun e _ t ht => hmE.2.1 e t ht) hmE.1 hmE.2.2.1 Dseed a s cases
    (clockBudget bg Mp) Q (fun H hH => pad (R:=R) (win H hH)), ?_,
    hsel hnA R hctrl (pairException R (d2 bg))
      (fun e _ t ht => hmE.2.1 e t ht) hmE.1 hmE.2.2.1 Dseed a s cases
      (budget bg Mp) Q win⟩
  intro h hhD hd hw
  have hLpath : (R.G.path (R.label h)).L = Real.log R.N := rfl
  have hL6 : (R.G.path (R.label h)).L ^ 2 ≤ R.N ^ ((1 : ℝ) / 6) := by
    simpa [hLpath, hN] using hdeep.2.1
  have hsig : R.L.sigma = (testParams bg).sigma := by
    have : R.L = testParams bg := by simp [Trial.L, hq, qChoice, settings]
    rw [this]
  have hsc : R.N ^ (4 * R.L.sigma) * (R.G.path (R.label h)).L ^ 2 <
      R.N ^ ((1 : ℝ) / 3) := by
    simpa [hLpath, hN, hsig] using hdeep.2.2
  obtain ⟨hmassNt, htravInfo⟩ := hnew hnA hm R hq hs ht (R.label h) hd hw
  have htrav := traverse_not_pairException R bg hs hd hnN hL6 hsc hw htravInfo
  have ha0 := cases_weight_nonneg R cases
  refine hlow.trans ?_
  apply Finset.sum_le_sum
  intro H hH
  have hOW : 0 ≤ outerWeight (R.marked (ranks bg err herr).ν) a
      (R.N ^ (ranks bg err herr).ζ) R.eventW H :=
    mul_nonneg (ha0 _) (capFactor_pos _ _ _).le
  have hpay := swap_pay R hs bg (win H hH)
    (seed_mem_witness R (ranks bg err herr) hH hhD) hd hmassNt htrav
    A.D.B.hT hnN (lt_of_lt_of_le (by norm_num) ch.hB) ch.hc ch.hc1
    hrareE (fun e _ t ht' => hmE.2.1 e t ht')
    (Good := Good R bg herr ch.c ch.B Dseed s)
    (fun _ hX => witness_size R (ranks bg err herr) hX)
  have hmul := mul_le_mul_of_nonneg_left hpay hOW
  refine hmul.trans_eq ?_
  unfold retainedCost
  ac_rfl

end PinLedger
end
end NewtonI.Physical


