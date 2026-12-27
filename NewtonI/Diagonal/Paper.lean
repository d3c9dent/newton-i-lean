import NewtonI.Parameters.Main
import NewtonI.Diagonal.Eventual
import NewtonI.Outside.Mass
import NewtonI.Outside.Return

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open CoulombR3.Section3.Diagonal Passage Local Cover Series
open NewtonI.Append NewtonI.Words Timing
open Pair Weights Particles Prefix Trial
open scoped Classical Sym2
open SimpleGraph
attribute [local instance] Classical.propDecidable
local instance {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _

variable {A : Cover.Family} (R : Trial A) (S : Trial A)
variable {CdaggerD : ℝ}

lemma two_df_depth (bg : Background) {err : ℝ} (herr : 0 < err) :
    2 * df bg err ≤ Depth bg err := by
  have hsc := scale_depth bg herr
  have hdf := (df_pos bg herr).le
  have hF : (1 : ℝ) ≤ Fpow + 1 := by
    have := Fpow_ge
    linarith
  have : 2 * df bg err ≤ 2 * (Fpow + 1) * df bg err := by
    nlinarith
  exact this.trans hsc

lemma complexity_ge_two (bg : Background) :
    (2 : ℝ) ≤ complexity (Rcut bg) (Mstop bg) (kCyc bg) := by
  unfold complexity Route.cost
  have : (0 : ℝ) ≤ 146 * (Rcut bg : ℝ) + 8 * (Mstop bg : ℝ) +
      4 * (Rcut bg : ℝ) * (kCyc bg : ℝ) := by positivity
  linarith

lemma deep_B_join {B ε : ℝ} {Rnk : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hB : 400 * (48 * (1 + (Rnk : ℝ))) / ε ≤ B) :
    200 * B * (48 * (1 + (Rnk : ℝ))) + (48 * (1 + (Rnk : ℝ))) ^ 2 ≤
      ε * B ^ 2 := by
  let v : ℝ := 48 * (1 + (Rnk : ℝ))
  have hv : 0 < v := by
    unfold v
    positivity
  have hmul : 400 * v ≤ ε * B := by
    have := (div_le_iff₀ hε).1 (by simpa [v] using hB)
    linarith
  have hB0 : 0 ≤ B := by
    have : 0 ≤ 400 * v / ε := by positivity
    exact this.trans (by simpa [v] using hB)
  have hBle : 400 * v ≤ B := by
    have hinv : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
    have : 400 * v / ε = 400 * v * (1 / ε) := by ring
    have : 400 * v ≤ 400 * v / ε := by
      rw [this]
      exact le_mul_of_one_le_right (by positivity) hinv
    exact this.trans (by simpa [v] using hB)
  have hvB : v ≤ 200 * B := by nlinarith
  have hleft : 200 * B * v + v ^ 2 ≤ 400 * v * B := by nlinarith
  have hright : 400 * v * B ≤ ε * B ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmul hB0
    nlinarith
  simpa [v, mul_comm, mul_left_comm, mul_assoc] using hleft.trans hright

lemma N_eq_n {bg : Background} {n : ℕ} (hm : Matches bg A n) :
    R.N = n := by
  change (A.n : ℝ) = n
  exact_mod_cast hm.1

lemma diagSize_of {bg : Background} {err c : ℝ} {herr : 0 < err} {n : ℕ}
    (hm : Matches bg A n) (hqR : R.q = qChoice bg err herr)
    (hDiag : DiagSize (qChoice bg err herr) bg.p bg.pDiag c (xi bg err) bg.diagC n) :
    R.diagSize c (xi bg err) := by
  have hNeq := N_eq_n R hm
  have hnA : A.n = n := hm.1
  simpa [diagSize, hqR, matches_profile hm, matches_diagPower hm,
    matches_diagCost hm, hnA, hNeq] using hDiag

lemma bags_of {bg : Background} {err C9 : ℝ} {herr : 0 < err}
    {B c A₀ : ℝ} {n : ℕ}
    (ev : EventualFacts bg err C9 herr B c A₀ CdaggerD n)
    (hm : Matches bg A n) :
    ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected (ranks bg err herr).K (ranks bg err herr).g
        (ranks bg err herr).r (ranks bg err herr).δ (alpha bg) (eps bg err)
        (ranks bg err herr).ζ c B R.N F H w wl →
      let r : Rules U :=
        ⟨H, F, ∅, ⌈c * Real.log R.N⌉₊, 0, (ranks bg err herr).K,
          (ranks bg err herr).g, (ranks bg err herr).δ⟩
      RangeData r (ranks bg err herr).r ∧
        ∀ (J : Family U) {x y : U} {Q : (⊤ : SimpleGraph U).Walk x y},
          Along r J Q →
            BagBound r J (ranks bg err herr).r R.N c (eps bg err) (alpha bg) w := by
  intro U _ m F H w hw wl hwl mass sel
  have hNeq := N_eq_n R hm
  simpa [hNeq] using ev.bags F H w hw wl hwl mass (by simpa [hNeq] using sel)

lemma pack_of {bg : Background} {err C9 ν : ℝ} {herr : 0 < err}
    {n : ℕ} (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD n)
    (hm : Matches bg A n) (hb : A.b = (qChoice bg err herr).b n)
    (hqR : R.q = qChoice bg err herr) (hqS : S.q = qChoice bg err herr)
    (hA0R : R.P.a.A₀ = ch.A₀) :
    Factorials ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).r R.P.a.A₀ ch.c
        (Tdiag C9 bg.T) stepK (R.diagMass S stepK CdaggerD) R.N (eps bg err) ∧
      Factorials ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).r R.P.a.A₀ ch.c
        (Tdiag C9 bg.T) (2 * stepK) (R.diagMass S stepK CdaggerD) R.N
        (eps bg err) ∧
      (freeCost (Tdiag C9 bg.T)) ^ 2 *
        (1 + overhead ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).r stepK
          (R.jointU S stepK ν) (Tdiag C9 bg.T)) ≤ R.N ^ eps bg err ∧
      (freeCost (Tdiag C9 bg.T)) ^ 2 *
        (1 + overhead ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).r (2 * stepK)
          (R.jointU S stepK ν) (Tdiag C9 bg.T)) ≤ R.N ^ eps bg err ∧
      2 ≤ R.N ∧ 2 ≤ R.N ^ eps bg err := by
  have pack := (ev.family.bounds hm hb R S hqR hqS hA0R).2.2.2
  have hU : R.jointU S stepK ν = R.jointU S stepK (nu bg) :=
    R.jointU_eq S stepK ν (nu bg)
  have hn : 2 ≤ R.N := by
    have : 3 ≤ R.N := R.G.sample
    linarith
  refine ⟨?_, ?_, ?_, ?_, hn, ?_⟩
  · simpa [hA0R] using pack.fact
  · simpa [hA0R] using pack.factJ
  · simpa [hU] using pack.count
  · simpa [hU] using pack.countJ
  · have hNeq := N_eq_n R hm
    simpa [hNeq] using ev.powTwo

/-- Numerical form of Proposition 5.5 after simultaneous selection. -/
lemma diag_ready_paper
    (bg : Background) {err C9 ν : ℝ} (herr : 0 < err)
    (hCd : 2 ≤ CdaggerD)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hνn : ν ≤ nu bg)
    (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD A.n)
    {H : (Complete A.n).Subgraph}
    (hm : Matches bg A A.n) (hb : A.b = (qChoice bg err herr).b A.n)
    (hqR : R.q = qChoice bg err herr) (hqS : S.q = qChoice bg err herr)
    (hA0R : R.P.a.A₀ = ch.A₀)
    (wrd : R.WordData S stepK CdaggerD (dg bg err))
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hcl : R.CrossLight S H (eps bg err))
    (stR : R.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err))
    (stS : S.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err)) :
    let P := ranks bg err herr
    let T := Tdiag C9 bg.T
    (Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B R.N
        (R.marked P.ν) H R.eventW R.partW →
      Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B S.N
        (S.marked P.ν) H S.eventW S.partW →
      Propagation H (R.commonTime S) T R.N (eps bg err) ν (R.diagKernel S stepK)
        (R.markedPassage S ν) ∧
      (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i, j) →
        R.SameCell S (R.label s(i, j)) →
        ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
          let e := R.label s(i, j)
          ‖(R.pairSystem S e (exteriorArms H e.l e.r)
              (exteriorArms H e.r e.l)).transfer t s‖ ≤
            R.N ^ (6 * eps bg err + 3 * ν) ∧
          ‖(R.pairSystem S e (exteriorArms H e.l e.r)
              (exteriorArms H e.r e.l)).response t s‖ ≤
            R.N ^ (6 * eps bg err + 3 * ν) * |t - s|)) ∧
    (R.DeepSet H → S.DeepSet H →
      R.q.c ≤ 1 / 10 → S.q.c ≤ 1 / 10 →
      4 * R.q.c ≤ eps bg err → 4 * S.q.c ≤ eps bg err →
      R.smallTrees 2 (dTree bg err) → S.smallTrees 2 (dTree bg err) →
      dTree bg err ≤ 3 * eps bg err / 2 →
      boostC A * Real.log R.N ≤ R.N ^ (eps bg err / 2 - 2 * R.q.c) →
      boostC A * Real.log S.N ≤ S.N ^ (eps bg err / 2 - 2 * S.q.c) →
      Pairs H (R.marked P.ν) (R.N ^ P.ζ) (R.N ^ (1 - eps bg err)) R.eventW →
      Pairs H (S.marked P.ν) (S.N ^ P.ζ) (S.N ^ (1 - eps bg err)) S.eventW →
      R.rankControl P ch.c ch.B → S.rankControl P ch.c ch.B →
      P.ν = R.L.nu → P.ν = S.L.nu →
      P.ζ < 1 / 3 - 5 * R.L.nu → P.ζ < 1 / 3 - 5 * S.L.nu →
      0 < ch.c → 0 < ch.B → 0 < blockCount R.N →
      200 * ch.B * (48 * (1 + (P.r : ℝ))) + (48 * (1 + (P.r : ℝ))) ^ 2 ≤
        eps bg err * ch.B ^ 2 →
      (∀ n ≤ ⌈ch.c * Real.log R.N⌉₊, (n : ℝ) ≤ 2 * ch.c * Real.log R.N) →
      (1 : ℝ) ≤ 100 * ch.c * Real.log R.N →
      (2 : ℝ) ≤ 100 * ch.B →
      (∀ n ≤ ⌈ch.c * Real.log R.N⌉₊, 1 + n ≤ ⌊300 * ch.c * Real.log R.N⌋₊) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
        (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
        Real.exp (penaltyS ch.c ch.B (Real.log R.N) (R.pairStamp hadj l)) *
          (blockCount R.N : ℝ) * R.N ^ (1 + P.δ - eps bg err) ≤ R.eventW s(a, a')) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount S.N)},
        (∀ l', S.partW s(a, a') l' ≤ S.partW s(a, a') l) →
        Real.exp (penaltyS ch.c ch.B (Real.log S.N) (S.pairStamp hadj l)) *
          (blockCount S.N : ℝ) * S.N ^ (1 + P.δ - eps bg err) ≤ S.eventW s(a, a')) →
      ∀ i ∈ H.verts,
        (∀ (I : Fin A.n → Trip (R.commonTime S)),
          totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
          ∀ Af : Fin A.n → Field (Fin A.n) R3,
          (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
            Raw (R.diagKernel S stepK) (R.commonTime S) (cross H v) (Af v)) →
          ∃ Rf : Fin A.n → Op (R3 × R3),
            (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
              Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
            ∀ Rf : Fin A.n → Op (R3 × R3),
              (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                Transfer (I v) (cross H v) (Af v) (Rf v)) →
              (ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det =
                1 ∧
              ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
                R.N ^ (6 * eps bg err)) ∧
        (Scale P.K P.r (⌈ch.c * Real.log R.N⌉₊) P.δ R.N ch.c ch.B
            (complexity (Rcut bg) (Mstop bg) (kCyc bg)) (alpha bg) (eps bg err / 2) →
          Scale P.K P.r (⌈ch.c * Real.log S.N⌉₊) P.δ S.N ch.c ch.B
            (complexity (Rcut bg) (Mstop bg) (kCyc bg)) (alpha bg) (eps bg err / 2) →
          Pairs H (R.marked P.ν) (R.N ^ P.ζ) (R.N ^ (1 - eps bg err / 2)) R.eventW →
          Pairs H (S.marked P.ν) (S.N ^ P.ζ) (S.N ^ (1 - eps bg err / 2)) S.eventW →
          2 ≤ complexity (Rcut bg) (Mstop bg) (kCyc bg) →
          1 ≤ ⌈ch.c * Real.log R.N⌉₊ →
          R.q.c ≤ 1 / 10 → S.q.c ≤ 1 / 10 →
          4 * R.q.c ≤ eps bg err → 4 * S.q.c ≤ eps bg err →
          R.smallTrees 2 (dTree bg err) → S.smallTrees 2 (dTree bg err) →
          dTree bg err ≤ 3 * eps bg err / 2 →
          boostC A * Real.log R.N ≤ R.N ^ (eps bg err / 2 - 2 * R.q.c) →
          boostC A * Real.log S.N ≤ S.N ^ (eps bg err / 2 - 2 * S.q.c) →
          2 * eps bg err < 1 / 3 - 5 * R.L.nu →
          2 * eps bg err < 1 / 3 - 5 * S.L.nu →
          R.secantC S * (1 + CdaggerD) * R.Z * Real.exp (203 / ch.c) ≤
            R.N ^ (3 * eps bg err / 2) →
          (∑ j : Fin A.n, if j ∈ H.verts then 0 else
            ∫ t in R.commonSet S, R.kernel S (R.label s(i, j)) (S.label s(i, j)) t) ≤
            R.N ^ (4 * eps bg err))) := by
  intro P T
  have hNeq := N_eq_n R hm
  have hnu : S.L.nu = R.L.nu := by simp [Trial.L, hqR, hqS]
  have ht : R.commonTime S ≤ T := (R.common_short S).trans Tdiag_ge_one
  have hang : 2 * eps bg err < 1 / 3 - 3 * R.L.chi := by
    have : R.L.chi = chiMin bg := by simp [Trial.L, hqR, qChoice, settings, test_chi]
    simpa [this] using eps_hang bg herr
  have hbinR : 2 * eps bg err < 1 / 3 - 5 * R.L.nu := by
    have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
    simpa [this] using eps_nu bg herr
  have hbinS : 2 * eps bg err < 1 / 3 - 5 * S.L.nu := by
    have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
    simpa [this] using eps_nu bg herr
  have hνP : P.ν = R.L.nu := by
    simp [P, ranks, Trial.L, hqR, qChoice, settings, testParams]
  have hνR : ν ≤ R.L.nu := by
    have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
    linarith
  have hνS : ν ≤ S.L.nu := by
    have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
    linarith
  have hdfR : 2 * R.q.df ≤ R.q.D := by
    simpa [hqR, qChoice, settings] using two_df_depth bg herr
  have hdfS : 2 * S.q.df ≤ S.q.D := by
    simpa [hqS, qChoice, settings] using two_df_depth bg herr
  have hexp : 2 * eps bg err + R.L.chi + 2 * R.q.c ≤ 1 := by
    have hχ : R.L.chi = chiMin bg := by simp [Trial.L, hqR, qChoice, settings, test_chi]
    have hc : R.q.c = cf bg err := by simp [hqR, qChoice, settings]
    simpa [hχ, hc] using hexp_cf bg herr
  have hexpS : 2 * eps bg err + S.L.chi + 2 * S.q.c ≤ 1 := by
    have hχ : S.L.chi = chiMin bg := by simp [Trial.L, hqS, qChoice, settings, test_chi]
    have hc : S.q.c = cf bg err := by simp [hqS, qChoice, settings]
    simpa [hχ, hc] using hexp_cf bg herr
  have szR := diagSize_of R hm hqR ev.diagSize
  have szS := diagSize_of S hm hqS ev.diagSize
  have adR : Admits ch.c (xi bg err) (diagCost A * R.P.a.A₀) := by
    simpa [hA0R, matches_diagCost hm] using ch.hAd
  have adS : Admits ch.c (xi bg err) (diagCost A * S.P.a.A₀) := by
    have : S.P.a.A₀ = ch.A₀ := hz.symm.trans hA0R
    simpa [this, matches_diagCost hm] using ch.hAd
  have pack := (ev.family.bounds hm hb R S hqR hqS hA0R).2.2.2
  have hUeq : R.jointU S stepK ν = R.jointU S stepK (nu bg) :=
    R.jointU_eq S stepK ν (nu bg)
  have hn : 2 ≤ R.N := by
    have : 3 ≤ R.N := R.G.sample
    linarith
  have hnum :
      Factorials ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).r R.P.a.A₀ ch.c
          (Tdiag C9 bg.T) stepK (R.diagMass S stepK CdaggerD) R.N (eps bg err) ∧
        Factorials ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).r R.P.a.A₀ ch.c
          (Tdiag C9 bg.T) (2 * stepK) (R.diagMass S stepK CdaggerD) R.N
          (eps bg err) ∧
        (freeCost (Tdiag C9 bg.T)) ^ 2 *
          (1 + overhead ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).r stepK
            (R.jointU S stepK ν) (Tdiag C9 bg.T)) ≤ R.N ^ eps bg err ∧
        (freeCost (Tdiag C9 bg.T)) ^ 2 *
          (1 + overhead ⌈ch.c * Real.log R.N⌉₊ (ranks bg err herr).r (2 * stepK)
            (R.jointU S stepK ν) (Tdiag C9 bg.T)) ≤ R.N ^ eps bg err ∧
        2 ≤ R.N ∧ 2 ≤ R.N ^ eps bg err := by
    refine ⟨?_, ?_, ?_, ?_, hn, ?_⟩
    · simpa [hA0R] using pack.fact
    · simpa [hA0R] using pack.factJ
    · simpa [hUeq] using pack.count
    · simpa [hUeq] using pack.countJ
    · have hNeq := N_eq_n R hm
      simpa [hNeq] using ev.powTwo
  have prep :
      ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
        (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
        (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
        Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B R.N
          F H w wl →
        let r : Rules U := ⟨H, F, ∅, ⌈ch.c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
        RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
          {Q : (⊤ : SimpleGraph U).Walk x y},
          Along r J Q → BagBound r J P.r R.N ch.c (eps bg err) (alpha bg) w :=
    bags_of (bg := bg) (err := err) (C9 := C9) (herr := herr) (B := ch.B)
      (c := ch.c) (A₀ := ch.A₀) (n := A.n) R ev hm
  exact R.proposition_diag_of_numeric (P := P) (H := H) (c := ch.c) (B := ch.B)
    (C := complexity (Rcut bg) (Mstop bg) (kCyc bg)) (α := alpha bg) (ε := eps bg err)
    (k := stepK) (T := T) (ν := ν) (d₀ := dg bg err) (Cdagger := CdaggerD)
    (ξ := xi bg err) (δtree := dTree bg err)
    S wrd stepK_nn sR sS tR tS hz hcl hang hCd hdfR hdfS hexp hexpS
    prep hnum (eps_pos bg herr) (eps_le_one bg herr) (alpha_pos bg) hnu ht
    hν hν1 hνR hνS (xi_le_eps bg herr) hνP
    (by
      have hPr : P.r = (Rcut bg) := ranks_r bg err herr
      simpa [hPr] using alpha_R bg)
    stR stS adR adS szR szS
    hbinR hbinS

/-- Selected singleton paths of `p:diag`. Physical time is `commonTime`;
elapsed concatenations use `Tdiag C9 T`. -/
theorem p_diag_selected_path
    (bg : Background) {err C9 ν : ℝ} (herr : 0 < err)
    (hCd : 2 ≤ CdaggerD)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hνn : ν ≤ nu bg)
    (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD A.n)
    {H : (Complete A.n).Subgraph}
    (hm : Matches bg A A.n) (hb : A.b = (qChoice bg err herr).b A.n)
    (hqR : R.q = qChoice bg err herr) (hqS : S.q = qChoice bg err herr)
    (hA0R : R.P.a.A₀ = ch.A₀)
    (wrd : R.WordData S stepK CdaggerD (dg bg err))
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (stR : R.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err))
    (stS : S.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err))
    (selR : Selected (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r (ranks bg err herr).δ (alpha bg) (eps bg err)
      (ranks bg err herr).ζ ch.c ch.B R.N (R.marked (ranks bg err herr).ν) H
      R.eventW R.partW)
    (selS : Selected (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r (ranks bg err herr).δ (alpha bg) (eps bg err)
      (ranks bg err herr).ζ ch.c ch.B S.N (S.marked (ranks bg err herr).ν) H
      S.eventW S.partW)
    (HR HS : Chart A) (hHR : HR.1.sub = H) (hHS : HS.1.sub = H)
    (hBR : R.Boundary (ranks bg err herr) ch.c ch.B (alpha bg) (eps bg err) HR)
    (hBS : S.Boundary (ranks bg err herr) ch.c ch.B (alpha bg) (eps bg err) HS) :
    Propagation H (R.commonTime S) (Tdiag C9 bg.T) R.N (eps bg err) ν
      (R.diagKernel S stepK) (R.markedPassage S ν) := by
  have hbinR : 2 * eps bg err < 1 / 3 - 5 * R.L.nu := by
    have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
    simpa [this] using eps_nu bg herr
  have hbinS : 2 * eps bg err < 1 / 3 - 5 * S.L.nu := by
    have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
    simpa [this] using eps_nu bg herr
  have hcl := R.crossLight_of_boundary S (P := ranks bg err herr) (c := ch.c)
    (B := ch.B) (α := alpha bg) (ε := eps bg err) HR HS hHR hHS hBR hBS hbinR hbinS
  exact ((diag_ready_paper R S bg herr hCd hν hν1 hνn ch ev hm hb hqR hqS hA0R
    wrd sR sS tR tS hz hcl  stR stS).1 selR selS).1

/-- Distinguished joint edges of `p:diag`. The four tiny cases are split by
`JointCompatible`: both copies non-tiny, or a common binary chart. -/
theorem p_diag_selected_joint
    (bg : Background) {err C9 ν : ℝ} (herr : 0 < err)
    (hCd : 2 ≤ CdaggerD)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hνn : ν ≤ nu bg)
    (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD A.n)
    {H : (Complete A.n).Subgraph}
    (hm : Matches bg A A.n) (hb : A.b = (qChoice bg err herr).b A.n)
    (hqR : R.q = qChoice bg err herr) (hqS : S.q = qChoice bg err herr)
    (hA0R : R.P.a.A₀ = ch.A₀)
    (wrd : R.WordData S stepK CdaggerD (dg bg err))
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (stR : R.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err))
    (stS : S.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err))
    (selR : Selected (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r (ranks bg err herr).δ (alpha bg) (eps bg err)
      (ranks bg err herr).ζ ch.c ch.B R.N (R.marked (ranks bg err herr).ν) H
      R.eventW R.partW)
    (selS : Selected (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r (ranks bg err herr).δ (alpha bg) (eps bg err)
      (ranks bg err herr).ζ ch.c ch.B S.N (S.marked (ranks bg err herr).ν) H
      S.eventW S.partW)
    (HR HS : Chart A) (hHR : HR.1.sub = H) (hHS : HS.1.sub = H)
    (hBR : R.Boundary (ranks bg err herr) ch.c ch.B (alpha bg) (eps bg err) HR)
    (hBS : S.Boundary (ranks bg err herr) ch.c ch.B (alpha bg) (eps bg err) HS)
    {i j : Fin A.n} (hadj : H.Adj i j)
    (hjnt : R.markedJoint S ν s(i, j))
    (hcomp : R.JointCompatible S s(i, j)) :
    (R.nonTiny s(i, j) ∧ S.nonTiny s(i, j) →
      ∀ (I : Trip (R.commonTime S)) (Af Bf : Field (Fin A.n) R3),
        Raw (R.diagKernel S stepK) (R.commonTime S)
          (insert s(i, j) (cross H i)) Af →
        Raw (R.diagKernel S stepK) (R.commonTime S)
          (insert s(j, i) (cross H j)) Bf →
        (∃! Rf, Transfer I (jointSet H i j) (jointField H i j Af Bf) Rf) ∧
          ∀ Rf, Transfer I (jointSet H i j) (jointField H i j Af Bf) Rf →
            Rf.det = 1 ∧ ‖Rf‖ ≤ R.N ^ (6 * eps bg err + 3 * ν)) ∧
    (R.SameCell S (R.label s(i, j)) →
      ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
        let e := R.label s(i, j)
        ‖(R.pairSystem S e (exteriorArms H e.l e.r)
            (exteriorArms H e.r e.l)).transfer t s‖ ≤
          R.N ^ (6 * eps bg err + 3 * ν) ∧
        ‖(R.pairSystem S e (exteriorArms H e.l e.r)
            (exteriorArms H e.r e.l)).response t s‖ ≤
          R.N ^ (6 * eps bg err + 3 * ν) * |t - s|) := by
  have hbinR : 2 * eps bg err < 1 / 3 - 5 * R.L.nu := by
    have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
    simpa [this] using eps_nu bg herr
  have hbinS : 2 * eps bg err < 1 / 3 - 5 * S.L.nu := by
    have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
    simpa [this] using eps_nu bg herr
  have hcl := R.crossLight_of_boundary S (P := ranks bg err herr) (c := ch.c)
    (B := ch.B) (α := alpha bg) (ε := eps bg err) HR HS hHR hHS hBR hBS hbinR hbinS
  have hready := diag_ready_paper R S bg herr hCd hν hν1 hνn ch ev hm hb hqR hqS hA0R
    wrd sR sS tR tS hz hcl  stR stS
  obtain ⟨hprop, hbin⟩ := hready.1 selR selS
  refine ⟨?_, ?_⟩
  · intro ⟨hb, hb'⟩ I Af Bf cfg cfg'
    have hpass : R.markedPassage S ν s(i, j) := ⟨hjnt, hb, hb'⟩
    exact hprop.pair i j hadj hpass I Af Bf cfg cfg'
  · intro hcell s t hs ht
    exact hbin i j hadj hjnt hcell hs ht

lemma ceil_log_pos {c : ℝ} (hc : 0 < c) {N : ℝ} (hN : 3 ≤ N) :
    1 ≤ ⌈c * Real.log N⌉₊ := by
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have : 0 < c * Real.log N := mul_pos hc hlog
  exact Nat.ceil_pos.mpr this

lemma boost_half_of {bg : Background} {err C9 : ℝ} {herr : 0 < err}
    {B c A₀ : ℝ} {n : ℕ}
    (ev : EventualFacts bg err C9 herr B c A₀ CdaggerD n)
    (hm : Matches bg A n) (hqR : R.q = qChoice bg err herr) :
    boostC A * Real.log R.N ≤ R.N ^ (eps bg err / 2 - 2 * R.q.c) := by
  have hNeq := N_eq_n R hm
  have hc : R.q.c = cf bg err := by simp [hqR, qChoice, settings]
  have hb := boostC_eq (A := A) hm
  simpa [hNeq, hc, hb] using ev.boostHalf

lemma boost_zeta_of {bg : Background} {err C9 : ℝ} {herr : 0 < err}
    {B c A₀ : ℝ} {n : ℕ}
    (ev : EventualFacts bg err C9 herr B c A₀ CdaggerD n)
    (hm : Matches bg A n) (hqR : R.q = qChoice bg err herr) :
    boostC A * Real.log R.N ≤
      R.N ^ ((ranks bg err herr).ζ - R.L.deltaStar - 2 * R.q.c) := by
  have hNeq := N_eq_n R hm
  have hc : R.q.c = cf bg err := by simp [hqR, qChoice, settings]
  have hδ : R.L.deltaStar = deltaStar bg := by
    simp [Trial.L, hqR, qChoice, settings, testParams]
  have hb := boostC_eq (A := A) hm
  have hζ : (ranks bg err herr).ζ = zeta bg := rfl
  simpa [hNeq, hc, hδ, hb, hζ] using ev.boostZeta

lemma scaleHalf_of {bg : Background} {err C9 : ℝ} {herr : 0 < err}
    {B c A₀ : ℝ} {n : ℕ}
    (ev : EventualFacts bg err C9 herr B c A₀ CdaggerD n)
    (hm : Matches bg A n) :
    Scale (ranks bg err herr).K (ranks bg err herr).r
      ⌈c * Real.log R.N⌉₊ (ranks bg err herr).δ R.N c B
      (complexity (Rcut bg) (Mstop bg) (kCyc bg)) (alpha bg) (eps bg err / 2) := by
  have hNeq := N_eq_n R hm
  simpa [hNeq] using ev.scaleHalf

lemma eventW_ge_deep {bg : Background} {err C9 : ℝ} {herr : 0 < err}
    {B c A₀ : ℝ}
    (ev : EventualFacts bg err C9 herr B c A₀ CdaggerD A.n)
    (hm : Matches bg A A.n) (hqR : R.q = qChoice bg err herr)
    (sR : R.Stopped) (tR : R.traceSize)
    {H : (Complete A.n).Subgraph} (hdR : R.DeepSet H)
    {a a' : Fin A.n} (hadj : H.Adj a a') :
    R.N ^ (1 - eps bg err / 2) ≤ R.eventW s(a, a') := by
  have hc : R.q.c ≤ 1 / 10 := by
    simpa [hqR, qChoice, settings] using cf_tenth bg herr
  have hhigh := R.deep_high sR tR hc hdR hadj
  have hboost := boost_half_of R ev hm hqR
  have hN1 : 1 < R.N := by
    have : 3 ≤ R.N := R.G.sample
    linarith
  have hpow : 0 < R.N := by linarith
  have hmul : R.N ^ (1 - 2 * R.q.c) ≤
      R.N ^ (eps bg err / 2 - 2 * R.q.c) * R.eventW s(a, a') :=
    hhigh.trans (mul_le_mul_of_nonneg_right hboost (R.event_pos _).le)
  have hdiv : R.N ^ (1 - 2 * R.q.c) / R.N ^ (eps bg err / 2 - 2 * R.q.c) ≤
      R.eventW s(a, a') :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hpow _)).2 (by
      simpa [mul_comm] using hmul)
  have hrew : R.N ^ (1 - 2 * R.q.c) / R.N ^ (eps bg err / 2 - 2 * R.q.c) =
      R.N ^ (1 - eps bg err / 2) := by
    rw [← Real.rpow_sub hpow]
    congr 1
    have hcEq : R.q.c = cf bg err := by simp [hqR, qChoice, settings]
    rw [hcEq]
    ring
  rwa [hrew] at hdiv

lemma high_of_deep {bg : Background} {err C9 : ℝ} {herr : 0 < err}
    (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD A.n)
    (hm : Matches bg A A.n) (hqR : R.q = qChoice bg err herr)
    (sR : R.Stopped) (tR : R.traceSize)
    {H : (Complete A.n).Subgraph} (hdR : R.DeepSet H) :
    ∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
      (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
      Real.exp (penaltyS ch.c ch.B (Real.log R.N) (R.pairStamp hadj l)) *
        (blockCount R.N : ℝ) *
          R.N ^ (1 + (ranks bg err herr).δ - eps bg err) ≤ R.eventW s(a, a') := by
  intro a a' hadj l _hl
  have hN3 : 3 ≤ R.N := R.G.sample
  have hpen := pair_penalty_le R ch.hc (lt_of_lt_of_le (by norm_num) ch.hB) 
    (by linarith) hadj (l := l)
  have hNeq := N_eq_n R hm
  have hstamp := exp_penalty_block (N := R.N) (c := ch.c) (B := ch.B)
    (ε := eps bg err) hN3 ch.hc ch.hB (eps_pos bg herr) ch.hBeps
    (by simpa [hNeq] using ev.expSmall)
    (by simpa [hNeq] using ev.ceilLog) hpen
  have hδ : (ranks bg err herr).δ ≤ eps bg err / 4 := (dRank_eps bg herr).le
  have hw := eventW_ge_deep (R := R) ev hm hqR sR tR hdR hadj
  exact stamp_implies_deep (by linarith) hδ hstamp hw

lemma cost_of_eventual {bg : Background} {err C9 : ℝ} {herr : 0 < err}
    (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD A.n)
    (hm : Matches bg A A.n)
    (hqR : R.q = qChoice bg err herr) (hqS : S.q = qChoice bg err herr)
    (hA0R : R.P.a.A₀ = ch.A₀) :
    R.secantC S * (1 + CdaggerD) * R.Z * Real.exp (203 / ch.c) ≤
      R.N ^ (3 * eps bg err / 2) := by
  have hsec : R.secantC S = refSecant (K0 bg err) bg := by
    have h := R.secant_ref S (qChoice bg err herr) bg.H bg.M bg.E
      hqR hqS hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1
    have hK : (qChoice bg err herr).K = K0 bg err := rfl
    rw [h, hK]
    unfold refSecant
    ring
  have hZ : R.Z = ch.A₀ * Real.log R.N := by
    simp [Trial.Z, hA0R]
  have hNeq := N_eq_n R hm
  rw [hsec, hZ]
  simpa [hNeq, mul_assoc, mul_left_comm, mul_comm] using ev.deepCost

/-- Deep singleton transfers and the kernel integral of `p:diag`. -/
theorem p_diag_deep
    (bg : Background) {err C9 : ℝ} (herr : 0 < err)
    (hCd : 2 ≤ CdaggerD)
    (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD A.n)
    {H : (Complete A.n).Subgraph}
    (hm : Matches bg A A.n) (hb : A.b = (qChoice bg err herr).b A.n)
    (hqR : R.q = qChoice bg err herr) (hqS : S.q = qChoice bg err herr)
    (hA0R : R.P.a.A₀ = ch.A₀)
    (wrd : R.WordData S stepK CdaggerD (dg bg err))
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (stR : R.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err))
    (stS : S.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err))
    (hdR : R.DeepSet H) (hdS : S.DeepSet H)
    (htreeR : R.smallTrees 2 (dTree bg err))
    (htreeS : S.smallTrees 2 (dTree bg err))
    (hrR : R.rankControl (ranks bg err herr) ch.c ch.B)
    (hrS : S.rankControl (ranks bg err herr) ch.c ch.B) :
    let P := ranks bg err herr
    let T := Tdiag C9 bg.T
    ∀ i ∈ H.verts,
      (∀ (I : Fin A.n → Trip (R.commonTime S)),
        totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
        ∀ Af : Fin A.n → Field (Fin A.n) R3,
        (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
          Raw (R.diagKernel S stepK) (R.commonTime S) (cross H v) (Af v)) →
        ∃ Rf : Fin A.n → Op (R3 × R3),
          (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
            Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
          ∀ Rf : Fin A.n → Op (R3 × R3),
            (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
              Transfer (I v) (cross H v) (Af v) (Rf v)) →
            (ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det =
              1 ∧
            ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
              R.N ^ (6 * eps bg err)) ∧
      (∑ j : Fin A.n, if j ∈ H.verts then 0 else
        ∫ t in R.commonSet S, R.kernel S (R.label s(i, j)) (S.label s(i, j)) t) ≤
        R.N ^ (4 * eps bg err) := by
  intro P T i hi
  have hNeq := N_eq_n R hm
  have hbinR : 2 * eps bg err < 1 / 3 - 5 * R.L.nu := by
    have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
    simpa [this] using eps_nu bg herr
  have hbinS : 2 * eps bg err < 1 / 3 - 5 * S.L.nu := by
    have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
    simpa [this] using eps_nu bg herr
  have hcR : R.q.c ≤ 1 / 10 := by
    simpa [hqR, qChoice, settings] using cf_tenth bg herr
  have hcS : S.q.c ≤ 1 / 10 := by
    simpa [hqS, qChoice, settings] using cf_tenth bg herr
  have hεcR : 4 * R.q.c ≤ eps bg err := by
    simpa [hqR, qChoice, settings] using four_cf bg herr
  have hεcS : 4 * S.q.c ≤ eps bg err := by
    simpa [hqS, qChoice, settings] using four_cf bg herr
  have hδ : dTree bg err ≤ 3 * eps bg err / 2 := dTree_eps bg herr
  have hboostR := boost_half_of R ev hm hqR
  have hboostS := boost_half_of S ev hm hqS
  have htreeStarR : R.smallTrees 2 R.L.deltaStar := by
    have hδs : R.L.deltaStar = deltaStar bg := by
      simp [Trial.L, hqR, qChoice, settings, testParams]
    have : dTree bg err ≤ R.L.deltaStar := by
      have := ch.hTreeStar
      simpa [hδs, qChoice, settings, testParams] using this
    exact smallTrees_mono R this htreeR
  have htreeStarS : S.smallTrees 2 S.L.deltaStar := by
    have hδs : S.L.deltaStar = deltaStar bg := by
      simp [Trial.L, hqS, qChoice, settings, testParams]
    have : dTree bg err ≤ S.L.deltaStar := by
      have := ch.hTreeStar
      simpa [hδs, qChoice, settings, testParams] using this
    exact smallTrees_mono S this htreeS
  have hνR : P.ν = R.L.nu := by
    simp [P, ranks, Trial.L, hqR, qChoice, settings, testParams]
  have hνS : P.ν = S.L.nu := by
    simp [P, ranks, Trial.L, hqS, qChoice, settings, testParams]
  have hζR : P.ζ < 1 / 3 - 5 * R.L.nu := by
    have : R.L.nu = nu bg := by simp [Trial.L, hqR, qChoice, settings, testParams]
    simpa [P, ranks, this] using zeta_nu bg
  have hζS : P.ζ < 1 / 3 - 5 * S.L.nu := by
    have : S.L.nu = nu bg := by simp [Trial.L, hqS, qChoice, settings, testParams]
    simpa [P, ranks, this] using zeta_nu bg
  have h2cR : 2 * R.q.c ≤ eps bg err := by
    simpa [hqR, qChoice, settings] using two_cf bg herr
  have h2cS : 2 * S.q.c ≤ eps bg err := by
    simpa [hqS, qChoice, settings] using two_cf bg herr
  have hboostεR : boostC A * Real.log R.N ≤ R.N ^ (eps bg err - 2 * R.q.c) := by
    have hN1 : 1 ≤ R.N := R.one
    have : R.N ^ (eps bg err / 2 - 2 * R.q.c) ≤ R.N ^ (eps bg err - 2 * R.q.c) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [eps_pos bg herr])
    exact hboostR.trans this
  have hboostεS : boostC A * Real.log S.N ≤ S.N ^ (eps bg err - 2 * S.q.c) := by
    have hN1 : 1 ≤ S.N := S.one
    have : S.N ^ (eps bg err / 2 - 2 * S.q.c) ≤ S.N ^ (eps bg err - 2 * S.q.c) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [eps_pos bg herr])
    exact hboostS.trans this
  have hpR := R.pairs_of_deep (P := P) sR tR hcR hνR htreeStarR h2cR hboostεR
    (boost_zeta_of R ev hm hqR) hdR
  have hpS := S.pairs_of_deep (P := P) sS tS hcS hνS htreeStarS h2cS hboostεS
    (boost_zeta_of S ev hm hqS) hdS
  have h2cHalfR : 2 * R.q.c ≤ eps bg err / 2 := by
    have : 4 * R.q.c ≤ eps bg err := hεcR
    linarith
  have h2cHalfS : 2 * S.q.c ≤ eps bg err / 2 := by
    have : 4 * S.q.c ≤ eps bg err := hεcS
    linarith
  have hpR2 := R.pairs_of_deep (P := P) (ε := eps bg err / 2) sR tR hcR hνR
    htreeStarR h2cHalfR hboostR (boost_zeta_of R ev hm hqR) hdR
  have hpS2 := S.pairs_of_deep (P := P) (ε := eps bg err / 2) sS tS hcS hνS
    htreeStarS h2cHalfS hboostS (boost_zeta_of S ev hm hqS) hdS
  have hcl : R.CrossLight S H (eps bg err) :=
    R.crossLight_of_deep S sR sS tR tS hcR hcS hdR hdS hεcR hεcS htreeR htreeS
      hδ hboostR hboostS hbinR hbinS
  have hready := diag_ready_paper R S bg herr hCd (ν := nu bg) (nu_pos bg).le
    (by
      have := nu_small bg
      have := lam_small bg
      have : lam bg < 1 := this.trans (by norm_num)
      have : nu bg < 1 := by
        unfold nu
        have : (0 : ℝ) < 2 * 10 ^ 8 := by positivity
        exact (div_lt_one this).2 (by linarith)
      exact this.le)
    le_rfl ch ev hm hb hqR hqS hA0R wrd sR sS tR tS hz hcl  stR stS
  have hBpos : 0 < ch.B := lt_of_lt_of_le (by norm_num) ch.hB
  have hblock : 0 < blockCount R.N := by
    simpa [hNeq] using ev.blocks
  have hPr : P.r = (Rcut bg) := ranks_r bg err herr
  have hjoin :
      200 * ch.B * (48 * (1 + (P.r : ℝ))) + (48 * (1 + (P.r : ℝ))) ^ 2 ≤
        eps bg err * ch.B ^ 2 := by
    simpa [hPr] using deep_B_join (eps_pos bg herr) (eps_le_one bg herr) ch.hB400
  have hsmall : ∀ n ≤ ⌈ch.c * Real.log R.N⌉₊, (n : ℝ) ≤ 2 * ch.c * Real.log R.N := by
    intro n hn
    have := (ev.ceilSmall n (by simpa [hNeq] using hn)).1
    simpa [hNeq] using this
  have hinv : (1 : ℝ) ≤ 100 * ch.c * Real.log R.N := by
    simpa [hNeq] using ev.invLog
  have hlim : ∀ n ≤ ⌈ch.c * Real.log R.N⌉₊,
      1 + n ≤ ⌊300 * ch.c * Real.log R.N⌋₊ := by
    intro n hn
    have := (ev.ceilSmall n (by simpa [hNeq] using hn)).2
    simpa [hNeq] using this
  have hN3 : 3 ≤ R.N := R.G.sample
  have hceil := ceil_log_pos ch.hc hN3
  have hscR := scaleHalf_of R ev hm
  have hscS := scaleHalf_of S ev hm
  have hhighR :
      ∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
        (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
        Real.exp (penaltyS ch.c ch.B (Real.log R.N) (R.pairStamp hadj l)) *
          (blockCount R.N : ℝ) *
            R.N ^ (1 + (ranks bg err herr).δ - eps bg err) ≤ R.eventW s(a, a') :=
    high_of_deep (R := R) ch ev hm hqR sR tR hdR
  have hhighS :
      ∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount S.N)},
        (∀ l', S.partW s(a, a') l' ≤ S.partW s(a, a') l) →
        Real.exp (penaltyS ch.c ch.B (Real.log S.N) (S.pairStamp hadj l)) *
          (blockCount S.N : ℝ) *
            S.N ^ (1 + (ranks bg err herr).δ - eps bg err) ≤ S.eventW s(a, a') :=
    high_of_deep (R := S) ch ev hm hqS sS tS hdS
  have hcost := cost_of_eventual (R := R) (S := S) ch ev hm hqR hqS hA0R
  have hdeep := hready.2 hdR hdS hcR hcS hεcR hεcS htreeR htreeS hδ hboostR hboostS
    hpR hpS hrR hrS hνR hνS hζR hζS ch.hc hBpos hblock hjoin hsmall hinv ch.hB100
    hlim hhighR hhighS i hi
  refine ⟨hdeep.1, ?_⟩
  exact hdeep.2 hscR hscS hpR2 hpS2 (complexity_ge_two bg) hceil hcR hcS hεcR hεcS
    htreeR htreeS hδ hboostR hboostS hbinR hbinS hcost

/-- Combined selected and deep conclusions of `p:diag`. -/
theorem p_diag
    (bg : Background) {err C9 ν : ℝ} (herr : 0 < err)
    (hCd : 2 ≤ CdaggerD)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hνn : ν ≤ nu bg)
    (ch : FixedChoice bg err herr)
    (ev : EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD A.n)
    {H : (Complete A.n).Subgraph}
    (hm : Matches bg A A.n) (hb : A.b = (qChoice bg err herr).b A.n)
    (hqR : R.q = qChoice bg err herr) (hqS : S.q = qChoice bg err herr)
    (hA0R : R.P.a.A₀ = ch.A₀)
    (wrd : R.WordData S stepK CdaggerD (dg bg err))
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (stR : R.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err))
    (stS : S.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err)) :
    let P := ranks bg err herr
    let T := Tdiag C9 bg.T
    (Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B R.N
        (R.marked P.ν) H R.eventW R.partW →
      Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B S.N
        (S.marked P.ν) H S.eventW S.partW →
      ∀ (HR HS : Chart A), HR.1.sub = H → HS.1.sub = H →
        R.Boundary P ch.c ch.B (alpha bg) (eps bg err) HR →
        S.Boundary P ch.c ch.B (alpha bg) (eps bg err) HS →
        Propagation H (R.commonTime S) T R.N (eps bg err) ν (R.diagKernel S stepK)
          (R.markedPassage S ν) ∧
        (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i, j) →
          R.JointCompatible S s(i, j) →
          (R.nonTiny s(i, j) ∧ S.nonTiny s(i, j) →
            ∀ (I : Trip (R.commonTime S)) (Af Bf : Field (Fin A.n) R3),
              Raw (R.diagKernel S stepK) (R.commonTime S)
                (insert s(i, j) (cross H i)) Af →
              Raw (R.diagKernel S stepK) (R.commonTime S)
                (insert s(j, i) (cross H j)) Bf →
              (∃! Rf, Transfer I (jointSet H i j) (jointField H i j Af Bf) Rf) ∧
                ∀ Rf, Transfer I (jointSet H i j) (jointField H i j Af Bf) Rf →
                  Rf.det = 1 ∧ ‖Rf‖ ≤ R.N ^ (6 * eps bg err + 3 * ν)) ∧
          (R.SameCell S (R.label s(i, j)) →
            ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
              let e := R.label s(i, j)
              ‖(R.pairSystem S e (exteriorArms H e.l e.r)
                  (exteriorArms H e.r e.l)).transfer t s‖ ≤
                R.N ^ (6 * eps bg err + 3 * ν) ∧
              ‖(R.pairSystem S e (exteriorArms H e.l e.r)
                  (exteriorArms H e.r e.l)).response t s‖ ≤
                R.N ^ (6 * eps bg err + 3 * ν) * |t - s|))) ∧
    (R.DeepSet H → S.DeepSet H →
      R.smallTrees 2 (dTree bg err) → S.smallTrees 2 (dTree bg err) →
      R.rankControl P ch.c ch.B → S.rankControl P ch.c ch.B →
      ∀ i ∈ H.verts,
        (∀ (I : Fin A.n → Trip (R.commonTime S)),
          totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
          ∀ Af : Fin A.n → Field (Fin A.n) R3,
          (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
            Raw (R.diagKernel S stepK) (R.commonTime S) (cross H v) (Af v)) →
          ∃ Rf : Fin A.n → Op (R3 × R3),
            (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
              Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
            ∀ Rf : Fin A.n → Op (R3 × R3),
              (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                Transfer (I v) (cross H v) (Af v) (Rf v)) →
              (ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det =
                1 ∧
              ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
                R.N ^ (6 * eps bg err)) ∧
        (∑ j : Fin A.n, if j ∈ H.verts then 0 else
          ∫ t in R.commonSet S, R.kernel S (R.label s(i, j)) (S.label s(i, j)) t) ≤
          R.N ^ (4 * eps bg err)) := by
  intro P T
  refine ⟨?_, ?_⟩
  · intro selR selS HR HS hHR hHS hBR hBS
    refine ⟨p_diag_selected_path R S bg herr hCd hν hν1 hνn ch ev hm hb hqR hqS hA0R
      wrd sR sS tR tS hz  stR stS selR selS HR HS hHR hHS hBR hBS, ?_⟩
    intro i j hadj hjnt hcomp
    exact p_diag_selected_joint R S bg herr hCd hν hν1 hνn ch ev hm hb hqR hqS hA0R
      wrd sR sS tR tS hz  stR stS selR selS HR HS hHR hHS hBR hBS hadj hjnt
      hcomp
  · intro hdR hdS htreeR htreeS hrR hrS
    exact p_diag_deep R S bg herr hCd ch ev hm hb hqR hqS hA0R wrd sR sS tR tS hz
       stR stS hdR hdS htreeR htreeS hrR hrS

/-- Closed form of `p:diag` for one listed exponent `ν`. -/
theorem p_diag_closed (bg : Background) {err C9 ν : ℝ} (herr : 0 < err)
    (hC9 : 1 ≤ C9) (hCd : 2 ≤ CdaggerD)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hνn : ν ≤ nu bg) :
    ∃ ch : FixedChoice bg err herr,
      ∀ n ≥ ch.N0, EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD n ∧
        ∀ {A : Cover.Family} (R S : Trial A) {H : (Complete A.n).Subgraph},
          A.n = n →
          Matches bg A A.n →
          A.b = (qChoice bg err herr).b A.n →
          R.q = qChoice bg err herr →
          S.q = qChoice bg err herr →
          R.P.a.A₀ = ch.A₀ →
          R.WordData S stepK CdaggerD (dg bg err) →
          R.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err) →
          S.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err) →
          let P := ranks bg err herr
          let T := Tdiag C9 bg.T
          (Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B R.N
              (R.marked P.ν) H R.eventW R.partW →
            Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B S.N
              (S.marked P.ν) H S.eventW S.partW →
            ∀ (HR HS : Chart A), HR.1.sub = H → HS.1.sub = H →
              R.Boundary P ch.c ch.B (alpha bg) (eps bg err) HR →
              S.Boundary P ch.c ch.B (alpha bg) (eps bg err) HS →
              Propagation H (R.commonTime S) T R.N (eps bg err) ν
                (R.diagKernel S stepK) (R.markedPassage S ν) ∧
              (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i, j) →
                R.JointCompatible S s(i, j) →
                (R.nonTiny s(i, j) ∧ S.nonTiny s(i, j) →
                  ∀ (I : Trip (R.commonTime S)) (Af Bf : Field (Fin A.n) R3),
                    Raw (R.diagKernel S stepK) (R.commonTime S)
                      (insert s(i, j) (cross H i)) Af →
                    Raw (R.diagKernel S stepK) (R.commonTime S)
                      (insert s(j, i) (cross H j)) Bf →
                    (∃! Rf, Transfer I (jointSet H i j)
                      (jointField H i j Af Bf) Rf) ∧
                      ∀ Rf, Transfer I (jointSet H i j)
                        (jointField H i j Af Bf) Rf →
                        Rf.det = 1 ∧ ‖Rf‖ ≤ R.N ^ (6 * eps bg err + 3 * ν)) ∧
                (R.SameCell S (R.label s(i, j)) →
                  ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
                    let e := R.label s(i, j)
                    ‖(R.pairSystem S e (exteriorArms H e.l e.r)
                        (exteriorArms H e.r e.l)).transfer t s‖ ≤
                      R.N ^ (6 * eps bg err + 3 * ν) ∧
                    ‖(R.pairSystem S e (exteriorArms H e.l e.r)
                        (exteriorArms H e.r e.l)).response t s‖ ≤
                      R.N ^ (6 * eps bg err + 3 * ν) * |t - s|))) ∧
          (R.DeepSet H → S.DeepSet H →
            R.rankControl P ch.c ch.B → S.rankControl P ch.c ch.B →
            ∀ i ∈ H.verts,
              (∀ (I : Fin A.n → Trip (R.commonTime S)),
                totalTime I
                  (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
                ∀ Af : Fin A.n → Field (Fin A.n) R3,
                (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                  Raw (R.diagKernel S stepK) (R.commonTime S) (cross H v) (Af v)) →
                ∃ Rf : Fin A.n → Op (R3 × R3),
                  (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                    Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
                  ∀ Rf : Fin A.n → Op (R3 × R3),
                    (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                      Transfer (I v) (cross H v) (Af v) (Rf v)) →
                    (ordered Rf
                      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det =
                      1 ∧
                    ‖ordered Rf
                      (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
                      R.N ^ (6 * eps bg err)) ∧
              (∑ j : Fin A.n, if j ∈ H.verts then 0 else
                ∫ t in R.commonSet S,
                  R.kernel S (R.label s(i, j)) (S.label s(i, j)) t) ≤
                R.N ^ (4 * eps bg err)) := by
  obtain ⟨ch, hch⟩ := simultaneous_selection bg herr hC9 hCd
  refine ⟨ch, ?_⟩
  intro n hn
  refine ⟨hch n hn, ?_⟩
  intro A R S H hnA hm hb hqR hqS hA0R wrd stR stS
  subst hnA
  have hev := hch A.n hn
  have hmain := p_diag R S (H := H) bg herr hCd hν hν1 hνn ch hev hm hb hqR hqS hA0R
    wrd wrd.left wrd.right wrd.tl wrd.tr wrd.cost stR stS
  refine ⟨hmain.1, ?_⟩
  intro hdR hdS hrR hrS
  exact hmain.2 hdR hdS
    ((hev.graphs (A := A) rfl R hrR).2.1)
    ((hev.graphs (A := A) rfl S hrS).2.1) hrR hrS

/-- Uniform closed form of `p:diag`. The exponent `ν` is quantified after the
fixed choice and the threshold `N₀`, so one pair `(ch, N₀)` serves every
listed exponent. -/
theorem p_diag_uniform_closed (bg : Background) {err C9 : ℝ} (herr : 0 < err)
    (hC9 : 1 ≤ C9) (hCd : 2 ≤ CdaggerD) :
    ∃ ch : FixedChoice bg err herr,
      ∀ n ≥ ch.N0, EventualFacts bg err C9 herr ch.B ch.c ch.A₀ CdaggerD n ∧
        ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 → ν ≤ nu bg →
          ∀ {A : Cover.Family} (R S : Trial A) {H : (Complete A.n).Subgraph},
            A.n = n →
            Matches bg A A.n →
            A.b = (qChoice bg err herr).b A.n →
            R.q = qChoice bg err herr →
            S.q = qChoice bg err herr →
            R.P.a.A₀ = ch.A₀ →
            R.WordData S stepK CdaggerD (dg bg err) →
            R.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err) →
            S.starStop (ranks bg err herr) ch.c ch.B (alpha bg) (xi bg err) →
            let P := ranks bg err herr
            let T := Tdiag C9 bg.T
            (Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B R.N
                (R.marked P.ν) H R.eventW R.partW →
              Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ ch.c ch.B S.N
                (S.marked P.ν) H S.eventW S.partW →
              ∀ (HR HS : Chart A), HR.1.sub = H → HS.1.sub = H →
                R.Boundary P ch.c ch.B (alpha bg) (eps bg err) HR →
                S.Boundary P ch.c ch.B (alpha bg) (eps bg err) HS →
                Propagation H (R.commonTime S) T R.N (eps bg err) ν
                  (R.diagKernel S stepK) (R.markedPassage S ν) ∧
                (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i, j) →
                  R.JointCompatible S s(i, j) →
                  (R.nonTiny s(i, j) ∧ S.nonTiny s(i, j) →
                    ∀ (I : Trip (R.commonTime S)) (Af Bf : Field (Fin A.n) R3),
                      Raw (R.diagKernel S stepK) (R.commonTime S)
                        (insert s(i, j) (cross H i)) Af →
                      Raw (R.diagKernel S stepK) (R.commonTime S)
                        (insert s(j, i) (cross H j)) Bf →
                      (∃! Rf, Transfer I (jointSet H i j)
                        (jointField H i j Af Bf) Rf) ∧
                        ∀ Rf, Transfer I (jointSet H i j)
                          (jointField H i j Af Bf) Rf →
                          Rf.det = 1 ∧ ‖Rf‖ ≤ R.N ^ (6 * eps bg err + 3 * ν)) ∧
                  (R.SameCell S (R.label s(i, j)) →
                    ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
                      let e := R.label s(i, j)
                      ‖(R.pairSystem S e (exteriorArms H e.l e.r)
                          (exteriorArms H e.r e.l)).transfer t s‖ ≤
                        R.N ^ (6 * eps bg err + 3 * ν) ∧
                      ‖(R.pairSystem S e (exteriorArms H e.l e.r)
                          (exteriorArms H e.r e.l)).response t s‖ ≤
                        R.N ^ (6 * eps bg err + 3 * ν) * |t - s|))) ∧
            (R.DeepSet H → S.DeepSet H →
              R.rankControl P ch.c ch.B → S.rankControl P ch.c ch.B →
              ∀ i ∈ H.verts,
                (∀ (I : Fin A.n → Trip (R.commonTime S)),
                  totalTime I
                    (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
                  ∀ Af : Fin A.n → Field (Fin A.n) R3,
                  (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                    Raw (R.diagKernel S stepK) (R.commonTime S) (cross H v) (Af v)) →
                  ∃ Rf : Fin A.n → Op (R3 × R3),
                    (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                      Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
                    ∀ Rf : Fin A.n → Op (R3 × R3),
                      (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                        Transfer (I v) (cross H v) (Af v) (Rf v)) →
                      (ordered Rf
                        (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det =
                        1 ∧
                      ‖ordered Rf
                        (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
                        R.N ^ (6 * eps bg err)) ∧
                (∑ j : Fin A.n, if j ∈ H.verts then 0 else
                  ∫ t in R.commonSet S,
                    R.kernel S (R.label s(i, j)) (S.label s(i, j)) t) ≤
                  R.N ^ (4 * eps bg err)) := by
  obtain ⟨ch, hch⟩ := simultaneous_selection bg herr hC9 hCd
  refine ⟨ch, ?_⟩
  intro n hn
  refine ⟨hch n hn, ?_⟩
  intro ν hν hν1 hνn A R S H hnA hm hb hqR hqS hA0R wrd stR stS
  subst hnA
  have hev := hch A.n hn
  have hmain := p_diag R S (H := H) bg herr hCd hν hν1 hνn ch hev hm hb hqR hqS hA0R
    wrd wrd.left wrd.right wrd.tl wrd.tr wrd.cost stR stS
  refine ⟨hmain.1, ?_⟩
  intro hdR hdS hrR hrS
  exact hmain.2 hdR hdS
    ((hev.graphs (A := A) rfl R hrR).2.1)
    ((hev.graphs (A := A) rfl S hrS).2.1) hrR hrS

end
end NewtonI.Physical
