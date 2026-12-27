import NewtonI.Diagonal.Star
import NewtonI.Diagonal.Bags
import NewtonI.Dressed.Size
import NewtonI.Dressed.Chart
import NewtonI.Selection.Boundary
import NewtonI.Occupation.Distribution
import NewtonI.Speed.Regular
import NewtonI.Focus.Exponent
import NewtonI.Cycles.Mix
import NewtonI.Mixed.Bounds

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Append Cover Series
set_option maxRecDepth 8000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {P : Ranks} {H : (Complete A.n).Subgraph}
variable {c B C α ε k T Lmass A₀ U ν d₀ Cdagger ξ δtree : ℝ}

lemma binarySet_of_init (hinit : ∀ i, R.P.x i = S.P.x i) :
    R.binarySet = S.binarySet := by
  ext l
  simp only [binarySet, Set.mem_ofPred_eq]
  have hl : (R.label l).l = (S.label l).l := rfl
  have hr : (R.label l).r = (S.label l).r := rfl
  have ht := R.tiny_iff_of_init S (e := R.label l)
    (by simpa [hl] using hinit (R.label l).l)
    (by simpa [hr] using hinit (R.label l).r)
  constructor
  · intro hb
    have : S.P.tiny (R.label l) := ht.1 hb
    simpa [hl, hr] using this
  · intro hb
    have hb' : S.P.tiny (R.label l) := by simpa [hl, hr] using hb
    exact ht.2 hb'

lemma sameCell_of_all_init (hinit : ∀ i, R.P.x i = S.P.x i)
    {e : Edge A.n} (hb : R.P.tiny e) : R.SameCell S e :=
  R.sameCell_of_init S (hinit e.l) (hinit e.r) hb

lemma N_eq : R.N = S.N := rfl

/-- First-moment comparison length for the two-history secant. -/
def diagMass (k Cdagger : ℝ) :=
  max 1 (k * R.secantC S * (1 + Cdagger) / 2)

lemma diagMass_pos (k Cdagger : ℝ) : 0 < R.diagMass S k Cdagger :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

lemma diagMass_cmp (hk : 0 ≤ k) (hCd : 2 ≤ Cdagger) :
    k * (R.secantC S * (1 + Cdagger)) ≤ 2 * R.diagMass S k Cdagger := by
  have hsec := R.secantC_nn S
  have hpos : 0 ≤ k * R.secantC S * (1 + Cdagger) := by
    have : 0 ≤ 1 + Cdagger := by linarith
    positivity
  have hle : k * R.secantC S * (1 + Cdagger) / 2 ≤ R.diagMass S k Cdagger :=
    le_max_right _ _
  have : k * (R.secantC S * (1 + Cdagger)) =
      2 * (k * R.secantC S * (1 + Cdagger) / 2) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

/-- Fusion mass of a marked joint at a listed scale `ν`, before the two-centre fee. -/
def jointMass (k ν : ℝ) :=
  k * 4 * (R.N^(3 * ν) * R.K^3 + S.N^(3 * ν) * S.K^3)

/-- Joint allowance that pays the two-centre fee once. -/
def jointU (k ν : ℝ) :=
  max 1 (jointFee (A := A) k * R.jointMass S k ν / R.N^(3 * ν))

lemma jointU_nn (k ν : ℝ) : 0 ≤ R.jointU S k ν :=
  (zero_le_one.trans (le_max_left _ _))

lemma jointU_pay (hk : 0 ≤ k) :
    jointFee (A := A) k * R.jointMass S k ν ≤
      R.jointU S k ν * R.N^(3 * ν) := by
  have hN : 0 < R.N := R.nn
  have hpow : 0 < R.N^(3 * ν) := Real.rpow_pos_of_pos hN _
  have hfee := jointFee_nn (A := A) hk
  have hmass : 0 ≤ R.jointMass S k ν := by
    unfold jointMass
    have hKR : 0 ≤ R.K := by
      unfold Trial.K Local.Edges.common
      positivity
    have hKS : 0 ≤ S.K := by
      unfold Trial.K Local.Edges.common
      positivity
    have h1 : 0 ≤ R.N ^ (3 * ν) := Real.rpow_nonneg R.nn.le _
    have h2 : 0 ≤ S.N ^ (3 * ν) := Real.rpow_nonneg S.nn.le _
    positivity
  have hdiv : jointFee (A := A) k * R.jointMass S k ν / R.N^(3 * ν) ≤
      R.jointU S k ν := le_max_right _ _
  have := mul_le_mul_of_nonneg_right hdiv hpow.le
  rwa [div_mul_cancel₀ _ hpow.ne'] at this

/-- Small first-moment strength making the factorial and overhead bounds
of `p:diag` hold for every large particle number. -/
theorem diag_strength_eventual {T Lmass c ε k : ℝ} {Rnk : ℕ}
    (ht : 0 < T) (hL : 0 < Lmass) (hc : 0 < c) (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ Amax : ℝ, 0 < Amax ∧ ∀ A₀ : ℝ, 0 < A₀ → A₀ ≤ Amax →
      ∀ U : ℝ, 0 ≤ U → ∀ᶠ N : ℝ in atTop,
        Factorials ⌈c * Real.log N⌉₊ Rnk A₀ c T k Lmass N ε ∧
        Factorials ⌈c * Real.log N⌉₊ Rnk A₀ c T (2 * k) Lmass N ε ∧
        (freeCost T)^2 * (1 + overhead ⌈c * Real.log N⌉₊ Rnk k U T) ≤ N^ε ∧
        (freeCost T)^2 *
          (1 + overhead ⌈c * Real.log N⌉₊ Rnk (2 * k) U T) ≤ N^ε ∧
        2 ≤ N ∧ 2 ≤ N^ε := by
  obtain ⟨A₁, hA₁, fac⟩ := choose_strength ht hL hc he he1 Rnk k
  obtain ⟨A₂, hA₂, facJ⟩ := choose_strength ht hL hc he he1 Rnk (2 * k)
  refine ⟨min A₁ A₂, lt_min hA₁ hA₂, ?_⟩
  intro A₀ hA hcap U hu
  have hcap1 : A₀ ≤ A₁ := hcap.trans (min_le_left _ _)
  have hcap2 : A₀ ≤ A₂ := hcap.trans (min_le_right _ _)
  have b : 1 ≤ freeCost T := by unfold freeCost; linarith
  have bigN : ∀ᶠ N : ℝ in atTop, 2 ≤ N := eventually_ge_atTop 2
  have bigε := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2)
  filter_upwards [fac A₀ hA hcap1, facJ A₀ hA hcap2,
    log_overhead Rnk k hu ht.le b he hc,
    log_overhead Rnk (2 * k) hu ht.le b he hc, bigN, bigε] with
    N hf hfJ hc1 hc2 hn hnε
  exact ⟨hf, hfJ, hc1, hc2, hn, hnε⟩

/-- Crossing weights of a selected chart give `CrossLight`. -/
lemma crossLight_of_selected_boundary
    (HR HS : Chart A) (hR : HR.1.sub = H) (hS : HS.1.sub = H)
    (hBR : R.Boundary P c B α ε HR) (hBS : S.Boundary P c B α ε HS)
    (hbinR : 2 * ε < 1/3 - 5 * R.L.nu) (hbinS : 2 * ε < 1/3 - 5 * S.L.nu) :
    R.CrossLight S H ε :=
  R.crossLight_of_boundary S HR HS hR hS hBR hBS hbinR hbinS

/-- Proposition 5.5 after the numerical parameters of the elapsed-time
expansion have been chosen. -/
theorem proposition_diag_filled
    (wrd : R.WordData S k Cdagger d₀)
    (hk : 0 ≤ k)
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hcl : R.CrossLight S H ε)
    (hang : 2 * ε < 1/3 - 3 * R.L.chi)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2 * ε + R.L.chi + 2 * R.q.c ≤ 1)
    (hexpS : 2 * ε + S.L.chi + 2 * S.q.c ≤ 1)
    (prep : ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected P.K P.g P.r P.δ α ε P.ζ c B R.N F H w wl →
      let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
      RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
        {Q : (⊤ : SimpleGraph U).Walk x y},
        Along r J Q → BagBound r J P.r R.N c ε α w)
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r R.P.a.A₀ c T k
      (R.diagMass S k Cdagger) R.N ε)
    (factJ : Factorials ⌈c * Real.log R.N⌉₊ P.r R.P.a.A₀ c T (2 * k)
      (R.diagMass S k Cdagger) R.N ε)
    (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε)
    (hnu : S.L.nu = R.L.nu)
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k (R.jointU S k ν) T) ≤ R.N^ε)
    (countJ : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) (R.jointU S k ν) T) ≤
        R.N^ε)
    (ht : R.commonTime S ≤ T)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    (hξε : ξ ≤ ε)
    (hνP : P.ν = R.L.nu) (hαR : α * (P.r : ℝ) < 1)
    (stR : R.starStop P c B α ξ) (stS : S.starStop P c B α ξ)
    (adR : Admits c ξ (diagCost A * R.P.a.A₀))
    (adS : Admits c ξ (diagCost A * S.P.a.A₀))
    (szR : R.diagSize c ξ) (szS : S.diagSize c ξ)
    (hbinR : 2 * ε < 1/3 - 5 * R.L.nu) (hbinS : 2 * ε < 1/3 - 5 * S.L.nu) :
    (Selected P.K P.g P.r P.δ α ε P.ζ c B R.N (R.marked P.ν) H R.eventW R.partW →
      Selected P.K P.g P.r P.δ α ε P.ζ c B S.N (S.marked P.ν) H S.eventW S.partW →
      Propagation H (R.commonTime S) T R.N ε ν (R.diagKernel S k)
        (R.markedPassage S ν) ∧
      (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i,j) →
        R.SameCell S (R.label s(i,j)) →
        ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
          let e := R.label s(i,j)
          ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).transfer t s‖ ≤
            R.N^(6*ε+3*ν) ∧
          ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).response t s‖ ≤
            R.N^(6*ε+3*ν) * |t-s|)) ∧
    (R.DeepSet H → S.DeepSet H →
      R.q.c ≤ 1/10 → S.q.c ≤ 1/10 →
      4 * R.q.c ≤ ε → 4 * S.q.c ≤ ε →
      R.smallTrees 2 δtree → S.smallTrees 2 δtree →
      δtree ≤ 3 * ε / 2 →
      boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c) →
      boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c) →
      Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW →
      Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε)) S.eventW →
      R.rankControl P c B → S.rankControl P c B →
      P.ν = R.L.nu → P.ν = S.L.nu →
      P.ζ < 1/3 - 5 * R.L.nu → P.ζ < 1/3 - 5 * S.L.nu →
      0 < c → 0 < B → 0 < blockCount R.N →
      200 * B * (48 * (1 + (P.r : ℝ))) + (48 * (1 + (P.r : ℝ)))^2 ≤ ε * B^2 →
      (∀ n ≤ ⌈c * Real.log R.N⌉₊, (n : ℝ) ≤ 2 * c * Real.log R.N) →
      (1 : ℝ) ≤ 100 * c * Real.log R.N →
      (2 : ℝ) ≤ 100 * B →
      (∀ n ≤ ⌈c * Real.log R.N⌉₊, 1 + n ≤ ⌊300 * c * Real.log R.N⌋₊) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
        (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
        Real.exp (penaltyS c B (Real.log R.N) (R.pairStamp hadj l)) *
          (blockCount R.N : ℝ) * R.N^(1 + P.δ - ε) ≤ R.eventW s(a, a')) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount S.N)},
        (∀ l', S.partW s(a, a') l' ≤ S.partW s(a, a') l) →
        Real.exp (penaltyS c B (Real.log S.N) (S.pairStamp hadj l)) *
          (blockCount S.N : ℝ) * S.N^(1 + P.δ - ε) ≤ S.eventW s(a, a')) →
      ∀ i ∈ H.verts,
        (∀ (I : Fin A.n → Trip (R.commonTime S)),
          totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
          ∀ Af : Fin A.n → Field (Fin A.n) R3,
          (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
            Raw (R.diagKernel S k) (R.commonTime S) (cross H v) (Af v)) →
          ∃ Rf : Fin A.n → Op (R3 × R3),
            (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
              Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
            ∀ Rf : Fin A.n → Op (R3 × R3),
              (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                Transfer (I v) (cross H v) (Af v) (Rf v)) →
              (ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det = 1 ∧
              ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
                R.N^(6*ε)) ∧
        (Scale P.K P.r (⌈c * Real.log R.N⌉₊) P.δ R.N c B C α (ε/2) →
          Scale P.K P.r (⌈c * Real.log S.N⌉₊) P.δ S.N c B C α (ε/2) →
          Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε/2)) R.eventW →
          Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε/2)) S.eventW →
          2 ≤ C → 1 ≤ ⌈c * Real.log R.N⌉₊ →
          R.q.c ≤ 1/10 → S.q.c ≤ 1/10 →
          4 * R.q.c ≤ ε → 4 * S.q.c ≤ ε →
          R.smallTrees 2 δtree → S.smallTrees 2 δtree →
      δtree ≤ 3 * ε / 2 →
          boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c) →
          boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c) →
          2*ε < 1/3 - 5*R.L.nu → 2*ε < 1/3 - 5*S.L.nu →
          R.secantC S * (1+Cdagger) * R.Z * Real.exp (203 / c) ≤ R.N^(3*ε/2) →
          (∑ j : Fin A.n, if j ∈ H.verts then 0 else
            ∫ t in R.commonSet S, R.kernel S (R.label s(i,j)) (S.label s(i,j)) t) ≤
            R.N^(4*ε))) := by
  have hL := R.diagMass_pos S k Cdagger
  have hcmp := R.diagMass_cmp S hk hCd
  have hA : 0 < R.P.a.A₀ := R.P.a.cost
  have hn : 2 ≤ R.N := by
    have : 3 ≤ R.N := R.G.sample
    linarith
  have hνSnu : R.L.nu = S.L.nu := hnu.symm
  have hu := R.jointU_nn S k ν
  have hU := R.jointU_pay S (ν := ν) hk
  have readyR := R.diag_ready (P := P) sR hνP stR adR szR
  have readyS := S.diag_ready (P := P) sS (hνP.trans hνSnu) stS adS szS
  have hAllow : Allowance R.N c ξ := szR.1
  have hpow := R.diag_power szR
  have hN : R.N = S.N := R.N_eq S
  exact R.proposition_diag S wrd hk sR sS tR tS hz rfl hcmp hcl hang hCd
    hdfR hdfS hexp hexpS hL hA prep fact factJ hk hu hn he he1 ha hnε hν hν1
    hνR hνS (by simpa [jointMass] using hU) count countJ ht hN hνP
    (hνP.trans hνSnu) hαR
    readyR readyS hAllow hpow hξε hbinR hbinS

/-- Same-initial-phase corollary of `proposition_diag_filled`. -/
theorem proposition_diag_filled_of_init
    (wrd : R.WordData S k Cdagger d₀)
    (hinit : ∀ i, R.P.x i = S.P.x i)
    (hk : 0 ≤ k)
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hcl : R.CrossLight S H ε)
    (hang : 2 * ε < 1/3 - 3 * R.L.chi)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2 * ε + R.L.chi + 2 * R.q.c ≤ 1)
    (hexpS : 2 * ε + S.L.chi + 2 * S.q.c ≤ 1)
    (prep : ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected P.K P.g P.r P.δ α ε P.ζ c B R.N F H w wl →
      let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
      RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
        {Q : (⊤ : SimpleGraph U).Walk x y},
        Along r J Q → BagBound r J P.r R.N c ε α w)
    (fact : Factorials ⌈c * Real.log R.N⌉₊ P.r R.P.a.A₀ c T k
      (R.diagMass S k Cdagger) R.N ε)
    (factJ : Factorials ⌈c * Real.log R.N⌉₊ P.r R.P.a.A₀ c T (2 * k)
      (R.diagMass S k Cdagger) R.N ε)
    (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ R.N^ε)
    (hnu : S.L.nu = R.L.nu)
    (count : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k (R.jointU S k ν) T) ≤ R.N^ε)
    (countJ : (freeCost T)^2 *
      (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) (R.jointU S k ν) T) ≤
        R.N^ε)
    (ht : R.commonTime S ≤ T)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    (hξε : ξ ≤ ε)
    (hνP : P.ν = R.L.nu) (hαR : α * (P.r : ℝ) < 1)
    (stR : R.starStop P c B α ξ) (stS : S.starStop P c B α ξ)
    (adR : Admits c ξ (diagCost A * R.P.a.A₀))
    (adS : Admits c ξ (diagCost A * S.P.a.A₀))
    (szR : R.diagSize c ξ) (szS : S.diagSize c ξ)
    (hbinR : 2 * ε < 1/3 - 5 * R.L.nu) (hbinS : 2 * ε < 1/3 - 5 * S.L.nu) :
    (Selected P.K P.g P.r P.δ α ε P.ζ c B R.N (R.marked P.ν) H R.eventW R.partW →
      Selected P.K P.g P.r P.δ α ε P.ζ c B S.N (S.marked P.ν) H S.eventW S.partW →
      Propagation H (R.commonTime S) T R.N ε ν (R.diagKernel S k)
        (R.markedPassage S ν) ∧
      (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i,j) →
        R.SameCell S (R.label s(i,j)) →
        ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
          let e := R.label s(i,j)
          ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).transfer t s‖ ≤
            R.N^(6*ε+3*ν) ∧
          ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).response t s‖ ≤
            R.N^(6*ε+3*ν) * |t-s|)) ∧
    (R.DeepSet H → S.DeepSet H →
      R.q.c ≤ 1/10 → S.q.c ≤ 1/10 →
      4 * R.q.c ≤ ε → 4 * S.q.c ≤ ε →
      R.smallTrees 2 δtree → S.smallTrees 2 δtree →
      δtree ≤ 3 * ε / 2 →
      boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c) →
      boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c) →
      Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW →
      Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε)) S.eventW →
      R.rankControl P c B → S.rankControl P c B →
      P.ν = R.L.nu → P.ν = S.L.nu →
      P.ζ < 1/3 - 5 * R.L.nu → P.ζ < 1/3 - 5 * S.L.nu →
      0 < c → 0 < B → 0 < blockCount R.N →
      200 * B * (48 * (1 + (P.r : ℝ))) + (48 * (1 + (P.r : ℝ)))^2 ≤ ε * B^2 →
      (∀ n ≤ ⌈c * Real.log R.N⌉₊, (n : ℝ) ≤ 2 * c * Real.log R.N) →
      (1 : ℝ) ≤ 100 * c * Real.log R.N →
      (2 : ℝ) ≤ 100 * B →
      (∀ n ≤ ⌈c * Real.log R.N⌉₊, 1 + n ≤ ⌊300 * c * Real.log R.N⌋₊) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
        (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
        Real.exp (penaltyS c B (Real.log R.N) (R.pairStamp hadj l)) *
          (blockCount R.N : ℝ) * R.N^(1 + P.δ - ε) ≤ R.eventW s(a, a')) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount S.N)},
        (∀ l', S.partW s(a, a') l' ≤ S.partW s(a, a') l) →
        Real.exp (penaltyS c B (Real.log S.N) (S.pairStamp hadj l)) *
          (blockCount S.N : ℝ) * S.N^(1 + P.δ - ε) ≤ S.eventW s(a, a')) →
      ∀ i ∈ H.verts,
        (∀ (I : Fin A.n → Trip (R.commonTime S)),
          totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
          ∀ Af : Fin A.n → Field (Fin A.n) R3,
          (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
            Raw (R.diagKernel S k) (R.commonTime S) (cross H v) (Af v)) →
          ∃ Rf : Fin A.n → Op (R3 × R3),
            (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
              Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
            ∀ Rf : Fin A.n → Op (R3 × R3),
              (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                Transfer (I v) (cross H v) (Af v) (Rf v)) →
              (ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det = 1 ∧
              ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
                R.N^(6*ε)) ∧
        (Scale P.K P.r (⌈c * Real.log R.N⌉₊) P.δ R.N c B C α (ε/2) →
          Scale P.K P.r (⌈c * Real.log S.N⌉₊) P.δ S.N c B C α (ε/2) →
          Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε/2)) R.eventW →
          Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε/2)) S.eventW →
          2 ≤ C → 1 ≤ ⌈c * Real.log R.N⌉₊ →
          R.q.c ≤ 1/10 → S.q.c ≤ 1/10 →
          4 * R.q.c ≤ ε → 4 * S.q.c ≤ ε →
          R.smallTrees 2 δtree → S.smallTrees 2 δtree →
      δtree ≤ 3 * ε / 2 →
          boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c) →
          boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c) →
          2*ε < 1/3 - 5*R.L.nu → 2*ε < 1/3 - 5*S.L.nu →
          R.secantC S * (1+Cdagger) * R.Z * Real.exp (203 / c) ≤ R.N^(3*ε/2) →
          (∑ j : Fin A.n, if j ∈ H.verts then 0 else
            ∫ t in R.commonSet S, R.kernel S (R.label s(i,j)) (S.label s(i,j)) t) ≤
            R.N^(4*ε))) :=
  R.proposition_diag_filled S wrd hk sR sS tR tS hz hcl hang hCd
    hdfR hdfS hexp hexpS prep fact factJ he he1 ha hnε hnu count countJ
    ht hν hν1 hνR hνS hξε hνP hαR stR stS adR adS szR szS hbinR hbinS

/-- Power of `b` controlling the two-centre joint allowance. -/
def jointPower (p : ℕ) := 1 + 45 * Settings.power p

lemma K_le_C : R.K ≤ R.C ^ 15 := R.K_cost

lemma K_cube_le : R.K ^ 3 ≤ A.b ^ (45 * Settings.power (profilePower A)) := by
  have hK : R.K ≤ R.C ^ 15 := R.K_le_C
  have hC0 : 0 ≤ R.C := R.pos_C.le
  have hK0 : 0 ≤ R.K := by
    unfold Trial.K Local.Edges.common
    positivity
  have h3 : R.K ^ 3 ≤ (R.C ^ 15) ^ 3 := pow_le_pow_left₀ hK0 hK 3
  have hpow : (R.C ^ 15) ^ 3 = R.C ^ 45 := by ring
  have hC : R.C = A.b ^ Settings.power (profilePower A) := R.C_eq
  have hb : 0 ≤ A.b := A.bp.le
  refine (h3.trans_eq hpow).trans_eq ?_
  rw [hC, ← pow_mul, mul_comm]

lemma joint_fee_mass (hk : 0 ≤ k) (hnu : S.L.nu = R.L.nu) :
    A.b * (R.K ^ 3 + S.K ^ 3) ≤
      2 * A.b ^ jointPower (profilePower A) := by
  have hb1 : 1 ≤ A.b := A.b1
  have hR := R.K_cube_le
  have hS : S.K ^ 3 ≤ A.b ^ (45 * Settings.power (profilePower A)) := S.K_cube_le
  have hsum : R.K ^ 3 + S.K ^ 3 ≤
      2 * A.b ^ (45 * Settings.power (profilePower A)) := by
    linarith
  have := mul_le_mul_of_nonneg_left hsum A.bp.le
  refine this.trans_eq ?_
  unfold jointPower
  rw [pow_add, pow_one]
  ring

lemma jointMass_div (k ν : ℝ) :
    R.jointMass S k ν / R.N^(3 * ν) = 4 * k * (R.K^3 + S.K^3) := by
  have hN : 0 < R.N := R.nn
  have hpow : 0 < R.N^(3 * ν) := Real.rpow_pos_of_pos hN _
  have hNS : S.N = R.N := (R.N_eq S).symm
  unfold jointMass
  rw [hNS]
  field_simp [hpow.ne']

lemma jointMass_ratio (hk : 0 ≤ k) (ν : ℝ) :
    R.jointMass S k ν / R.N^(3 * ν) ≤ 4 * k * (R.K^3 + S.K^3) := by
  have := hk
  exact (R.jointMass_div S k ν).le

/-- The joint allowance depends on the two histories, not on the listed scale. -/
lemma jointU_eq (k ν ν' : ℝ) : R.jointU S k ν = R.jointU S k ν' := by
  unfold jointU
  rw [mul_div_assoc, mul_div_assoc, R.jointMass_div S k ν, R.jointMass_div S k ν']

lemma jointU_le (hk : 0 ≤ k) (ν : ℝ) :
    R.jointU S k ν ≤
      max 1 (jointFee (A := A) k * (4 * k * (R.K^3 + S.K^3))) := by
  unfold jointU
  refine max_le_max le_rfl ?_
  have hfee := jointFee_nn (A := A) hk
  have hratio := R.jointMass_ratio S hk ν
  have hN : 0 < R.N := R.nn
  have hpow : 0 < R.N^(3 * ν) := Real.rpow_pos_of_pos hN _
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hratio hfee

/-- Overhead bound when the joint allowance grows at most like `N^{ε/2}`. -/
lemma log_overhead_half (Rnk : ℕ) (C : ℝ) {T : ℝ}
    (ht : 0 ≤ T) (hb : 1 ≤ freeCost T) (he : 0 < ε) (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, ∀ U : ℝ, 0 ≤ U → U ≤ N^(ε/2) →
      (freeCost T)^2 * (1 + overhead ⌈c * Real.log N⌉₊ Rnk C U T) ≤ N^ε := by
  have bp : 0 < freeCost T := by linarith
  let a := ((Rnk : ℝ) + 1) * (4 * (max 1 T)^(Rnk + 1) *
    (1 + 2 * Real.exp (4 * C)))
  have ap : 0 ≤ a := by unfold a; positivity
  let K := (freeCost T)^2 * (1 + (c + 2) * a)
  have kp : 0 < K := by unfold K; positivity
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hε2).bound (inv_pos.mpr kp),
    (tendsto_rpow_atTop hε2).eventually (eventually_ge_atTop 1)] with
    N hn hlog hsmall hhalf U hu hU
  have lp := Real.log_pos hn
  have np : 0 < N := by linarith
  have hNhalf : 0 ≤ N^(ε/2) := Real.rpow_nonneg np.le _
  have hfront : front C U T Rnk ≤
      2 * (max 1 T)^(Rnk + 1) * (1 + 2 * Real.exp (4 * C)) * N^(ε/2) := by
    unfold front
    have hmax : 0 ≤ 2 * (max 1 T)^(Rnk + 1) := by positivity
    have hexp : 0 ≤ 2 * Real.exp (4 * C) := by positivity
    have hU' : 1 + 2 * Real.exp (4 * C) * U ≤
        (1 + 2 * Real.exp (4 * C)) * N^(ε/2) := by
      have h1 : 1 ≤ N^(ε/2) := hhalf
      have : 2 * Real.exp (4 * C) * U ≤ 2 * Real.exp (4 * C) * N^(ε/2) :=
        mul_le_mul_of_nonneg_left hU hexp
      nlinarith
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hU' hmax
  have hsz : (⌈c * Real.log N⌉₊ : ℝ) + 1 ≤ (c + 2) * Real.log N := by
    linarith [Nat.ceil_lt_add_one (mul_pos hc lp).le]
  have hlogε : Real.log N ≤ N^(ε/2) / K := by
    have := hsmall
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos lp,
      abs_of_pos (Real.rpow_pos_of_pos np _)] at this
    have hmul : K * Real.log N ≤ N^(ε/2) := (le_inv_mul_iff₀ kp).1 this
    exact (le_div_iff₀ kp).2 (by rwa [mul_comm] at hmul)
  have hsq : N^(ε/2) * N^(ε/2) = N^ε := by
    rw [← Real.rpow_add np, show ε / 2 + ε / 2 = ε by ring]
  have hfrontU : front C U T Rnk ≤
      (2 * (max 1 T)^(Rnk + 1) * (1 + 2 * Real.exp (4 * C))) * N^(ε/2) :=
    hfront
  have hov :
      overhead ⌈c * Real.log N⌉₊ Rnk C U T ≤
        ((c + 2) * Real.log N) * ((Rnk : ℝ) + 1) *
          (2 * ((2 * (max 1 T)^(Rnk + 1) * (1 + 2 * Real.exp (4 * C))) *
            N^(ε/2))) := by
    unfold overhead
    have hm : 0 ≤ ((Rnk : ℝ) + 1) := by positivity
    have hf : 0 ≤ 2 * front C U T Rnk := by
      have := front_nn C T Rnk hu
      positivity
    gcongr
  have hsimp :
      ((c + 2) * Real.log N) * ((Rnk : ℝ) + 1) *
          (2 * ((2 * (max 1 T)^(Rnk + 1) * (1 + 2 * Real.exp (4 * C))) *
            N^(ε/2))) =
        (c + 2) * a * Real.log N * N^(ε/2) := by
    unfold a
    ring
  have hbound :
      (freeCost T)^2 * (1 + overhead ⌈c * Real.log N⌉₊ Rnk C U T) ≤
        K * Real.log N * N^(ε/2) := by
    have h1 : 1 + overhead ⌈c * Real.log N⌉₊ Rnk C U T ≤
        (1 + (c + 2) * a) * Real.log N * N^(ε/2) := by
      have hlog1 : 1 ≤ Real.log N := hlog
      have : 1 ≤ Real.log N * N^(ε/2) := by
        have := mul_le_mul hlog1 hhalf (by norm_num) (by linarith)
        simpa using this
      have hov' := hov.trans_eq hsimp
      nlinarith [hov', this, ap]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (freeCost T))
    convert this using 1
    unfold K
    ring
  refine hbound.trans ?_
  have hmul : K * Real.log N ≤ N^(ε/2) := by
    have := (le_div_iff₀ kp).1 hlogε
    rwa [mul_comm] at this
  have := mul_le_mul_of_nonneg_right hmul hNhalf
  exact this.trans_eq hsq

def feeConst (k : ℝ) := Focus.base k * (((2 : ℝ) ^ Focus.power k) ^ 2)

lemma feeConst_nn (k : ℝ) : 0 ≤ feeConst k := by
  unfold feeConst
  positivity [Focus.base_pos k]

lemma jointFee_eq (k : ℝ) : jointFee (A := A) k = feeConst k * A.b := by
  unfold jointFee feeConst
  ring

lemma jointU_le_poly (hk : 0 ≤ k) (ν : ℝ) (hnu : S.L.nu = R.L.nu) :
    R.jointU S k ν ≤
      max 1 (feeConst k * (8 * k) *
        A.b ^ jointPower (profilePower A)) := by
  refine (R.jointU_le S hk ν).trans ?_
  refine max_le_max le_rfl ?_
  have hfee := jointFee_nn (A := A) hk
  have hmass := R.joint_fee_mass S hk hnu
  have : jointFee (A := A) k * (4 * k * (R.K^3 + S.K^3)) =
      feeConst k * (4 * k) * (A.b * (R.K^3 + S.K^3)) := by
    rw [jointFee_eq]
    ring
  rw [this]
  have h4 : 0 ≤ feeConst k * (4 * k) := by
    positivity [feeConst_nn k]
  have := mul_le_mul_of_nonneg_left hmass h4
  refine this.trans_eq ?_
  ring

lemma eventually_jointU_half (q : Settings) {ε k ν : ℝ} {p : ℕ}
    (hk : 0 ≤ k) (he : 0 < ε)
    (hdeg : q.κ * (jointPower p : ℝ) < ε / 4) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.b = q.b n →
        profilePower A = p →
        ∀ R S : Trial A, R.q = q → S.q = q →
          R.jointU S k ν ≤ R.N^(ε/2) := by
  let C := feeConst k * (8 * k)
  have hC : 0 ≤ C := by
    unfold C
    positivity [feeConst_nn k]
  have hgap : 0 < ε / 4 - q.κ * (jointPower p : ℝ) := by linarith
  have hlim := (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (max 1 C)),
    eventually_ge_atTop 3] with n hn h3
  intro A hnA hb hp R S hq hqS
  have hN : R.N = n := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hnu : S.L.nu = R.L.nu := by simp [Trial.L, hq, hqS]
  have hU := R.jointU_le_poly S hk ν hnu
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 3) h3)
  have hnpos : 0 < (n : ℝ) := by linarith
  have hbpow : A.b = (n : ℝ)^q.κ := by
    rw [hb, Settings.b]
  have hpoly :
      feeConst k * (8 * k) * A.b ^ jointPower (profilePower A) =
        C * (n : ℝ)^(q.κ * (jointPower p : ℝ)) := by
    unfold C
    rw [hbpow, hp, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
  have hmax : max 1 (feeConst k * (8 * k) *
      A.b ^ jointPower (profilePower A)) ≤ (n : ℝ)^(ε/2) := by
    rw [hpoly, max_le_iff]
    constructor
    · exact Real.one_le_rpow hn1 (by linarith)
    · have hCn : C ≤ (n : ℝ)^(ε / 4 - q.κ * (jointPower p : ℝ)) :=
        (le_max_right (1 : ℝ) C).trans hn
      have hmul := mul_le_mul_of_nonneg_right hCn
        (Real.rpow_nonneg hnpos.le (q.κ * (jointPower p : ℝ)))
      have hexp :
          ε / 4 - q.κ * (jointPower p : ℝ) + q.κ * (jointPower p : ℝ) = ε / 4 := by
        ring
      have hadd :
          (n : ℝ)^(ε / 4 - q.κ * (jointPower p : ℝ)) *
            (n : ℝ)^(q.κ * (jointPower p : ℝ)) = (n : ℝ)^(ε / 4) := by
        rw [← Real.rpow_add hnpos, hexp]
      exact (hmul.trans_eq hadd).trans
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  exact hU.trans (by simpa [hN] using hmax)

lemma secant_ref (q : Settings) (H M E : ℝ)
    (hq : R.q = q) (hqS : S.q = q)
    (hH : A.H = H) (hM : A.M = M) (hE : A.D.B.Emax = E) :
    R.secantC S =
      2 * ((2 * (1 + 2 * speedLimit q.K M H E * Real.sqrt (64 * distCost q.K H M))) *
        Real.sqrt (64 * distCost q.K H M) +
        (2 * (1 + 2 * speedLimit q.K M H E * Real.sqrt (64 * distCost q.K H M))) *
        Real.sqrt (64 * distCost q.K H M)) := by
  simp [Trial.secantC, Trial.RC, Trial.IC, Trial.Cvel, Trial.Cdist,
    hq, hqS, hH, hM, hE]

lemma diagMass_ref (q : Settings) (H M E : ℝ) {k Cdagger : ℝ}
    (hq : R.q = q) (hqS : S.q = q)
    (hH : A.H = H) (hM : A.M = M) (hE : A.D.B.Emax = E) :
    R.diagMass S k Cdagger =
      max 1 (k * R.secantC S * (1 + Cdagger) / 2) := rfl

/-- Eventual numerical bounds for `p:diag` on families of size `n`. -/
theorem proposition_diag_eventual (P : Ranks) (q : Settings)
    {Hbg Mbg Ebg Tbg Tdiag : ℝ} {c ε k Cdagger ν : ℝ}
    (hc : 0 < c) (he : 0 < ε) (he1 : ε ≤ 1)
    (hk : 0 ≤ k) (hCd : 2 ≤ Cdagger) (hT : 0 < Tdiag)
    (hdeg : q.κ * (jointPower (Binary.responsePower Tbg Hbg 0) : ℝ) < ε / 4) :
    let sec :=
      2 * ((2 * (1 + 2 * speedLimit q.K Mbg Hbg Ebg *
          Real.sqrt (64 * distCost q.K Hbg Mbg))) *
        Real.sqrt (64 * distCost q.K Hbg Mbg) +
        (2 * (1 + 2 * speedLimit q.K Mbg Hbg Ebg *
          Real.sqrt (64 * distCost q.K Hbg Mbg))) *
        Real.sqrt (64 * distCost q.K Hbg Mbg))
    let Lmass := max 1 (k * sec * (1 + Cdagger) / 2)
    ∃ Amax : ℝ, 0 < Amax ∧ ∀ A₀ : ℝ, 0 < A₀ → A₀ ≤ Amax →
      ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → A.H = Hbg → A.M = Mbg →
          A.D.B.Emax = Ebg → A.T = Tbg →
        ∀ R S : Trial A, R.q = q → S.q = q →
          R.P.a.A₀ = A₀ →
          Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c Tdiag k
            (R.diagMass S k Cdagger) R.N ε ∧
          Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c Tdiag (2 * k)
            (R.diagMass S k Cdagger) R.N ε ∧
          (freeCost Tdiag)^2 *
            (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k (R.jointU S k ν) Tdiag) ≤
              R.N^ε ∧
          (freeCost Tdiag)^2 *
            (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k)
              (R.jointU S k ν) Tdiag) ≤ R.N^ε ∧
          2 ≤ R.N ∧ 2 ≤ R.N^ε := by
  intro sec Lmass
  have hL : 0 < Lmass := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨Amax, hAmax, hnum⟩ :=
    diag_strength_eventual (T := Tdiag) (Lmass := Lmass) (c := c) (ε := ε) (k := k)
      (Rnk := P.r) hT hL hc he he1
  refine ⟨Amax, hAmax, ?_⟩
  intro A₀ hA hcap
  have hnumN := hnum A₀ hA hcap
  have b : 1 ≤ freeCost Tdiag := by unfold freeCost; linarith
  have hhalfk := tendsto_natCast_atTop_atTop.eventually
    (log_overhead_half (ε := ε) (c := c) P.r k (T := Tdiag) hT.le b he hc)
  have hhalfJ := tendsto_natCast_atTop_atTop.eventually
    (log_overhead_half (ε := ε) (c := c) P.r (2 * k) (T := Tdiag) hT.le b he hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hnumN 0 (by norm_num)),
    eventually_jointU_half (ν := ν) (p := Binary.responsePower Tbg Hbg 0) q hk he hdeg,
    hhalfk, hhalfJ, eventually_ge_atTop 3] with n hfact hU hkU hkUJ hn
  intro A hnA hH hM hE hT R S hq hqS hA0
  have hmass : R.diagMass S k Cdagger = Lmass := by
    have hsec := R.secant_ref S q Hbg Mbg Ebg hq hqS hH hM hE
    simp [Trial.diagMass, hsec, Lmass, sec]
  have hN : R.N = n := by
    change (A.n : ℝ) = n
    exact_mod_cast hnA
  have hf := hfact.1
  have hfJ := hfact.2.1
  -- Factorials were obtained for the reference length `Lmass`.
  have hf' : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c Tdiag k
      (R.diagMass S k Cdagger) R.N ε := by
    simpa [hN, hmass] using hf
  have hfJ' : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c Tdiag (2 * k)
      (R.diagMass S k Cdagger) R.N ε := by
    simpa [hN, hmass] using hfJ
  have hb : A.b = q.b n := by rw [R.scale, hq, hnA]
  have hp : profilePower A = Binary.responsePower Tbg Hbg 0 := by
    simp [profilePower, hT, hH]
  have hUle := hU hnA hb hp R S hq hqS
  have hu := R.jointU_nn S k ν
  have hc1 := hkU (R.jointU S k ν) hu (by simpa [hN] using hUle)
  have hc2 := hkUJ (R.jointU S k ν) hu (by simpa [hN] using hUle)
  refine ⟨hf', hfJ', ?_, ?_, ?_, ?_⟩
  · simpa [hN] using hc1
  · simpa [hN] using hc2
  · have : 3 ≤ R.N := R.G.sample
    linarith
  · simpa [hN] using hfact.2.2.2.2.2

/-- Diagonal factorial and overhead bounds at one elapsed budget. -/
structure DiagPack (P : Ranks) (c T k Cdagger ε A₀ ν : ℝ) : Prop where
  fact : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T k
    (R.diagMass S k Cdagger) R.N ε
  factJ : Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T (2 * k)
    (R.diagMass S k Cdagger) R.N ε
  count : (freeCost T) ^ 2 *
    (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k (R.jointU S k ν) T) ≤ R.N ^ ε
  countJ : (freeCost T) ^ 2 *
    (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) (R.jointU S k ν) T) ≤
      R.N ^ ε

lemma diagPack_of {P : Ranks} {c T k Cdagger ε A₀ ν : ℝ}
    (h :
      Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T k
        (R.diagMass S k Cdagger) R.N ε ∧
      Factorials ⌈c * Real.log R.N⌉₊ P.r A₀ c T (2 * k)
        (R.diagMass S k Cdagger) R.N ε ∧
      (freeCost T) ^ 2 *
        (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k (R.jointU S k ν) T) ≤
          R.N ^ ε ∧
      (freeCost T) ^ 2 *
        (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) (R.jointU S k ν) T) ≤
          R.N ^ ε ∧
      2 ≤ R.N ∧ 2 ≤ R.N ^ ε) :
    DiagPack R S P c T k Cdagger ε A₀ ν :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Apply `p:diag` once the eventual numerical bounds of
`proposition_diag_eventual` are available. -/
theorem proposition_diag_of_numeric
    (wrd : R.WordData S k Cdagger d₀)
    (hk : 0 ≤ k)
    (sR : R.Stopped) (sS : S.Stopped)
    (tR : R.traceSize) (tS : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀)
    (hcl : R.CrossLight S H ε)
    (hang : 2 * ε < 1/3 - 3 * R.L.chi)
    (hCd : 2 ≤ Cdagger)
    (hdfR : 2 * R.q.df ≤ R.q.D) (hdfS : 2 * S.q.df ≤ S.q.D)
    (hexp : 2 * ε + R.L.chi + 2 * R.q.c ≤ 1)
    (hexpS : 2 * ε + S.L.chi + 2 * S.q.c ≤ 1)
    (prep : ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected P.K P.g P.r P.δ α ε P.ζ c B R.N F H w wl →
      let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log R.N⌉₊, 0, P.K, P.g, P.δ⟩
      RangeData r P.r ∧ ∀ (J : Family U) {x y : U}
        {Q : (⊤ : SimpleGraph U).Walk x y},
        Along r J Q → BagBound r J P.r R.N c ε α w)
    (hnum :
      Factorials ⌈c * Real.log R.N⌉₊ P.r R.P.a.A₀ c T k
        (R.diagMass S k Cdagger) R.N ε ∧
      Factorials ⌈c * Real.log R.N⌉₊ P.r R.P.a.A₀ c T (2 * k)
        (R.diagMass S k Cdagger) R.N ε ∧
      (freeCost T)^2 *
        (1 + overhead ⌈c * Real.log R.N⌉₊ P.r k (R.jointU S k ν) T) ≤
          R.N^ε ∧
      (freeCost T)^2 *
        (1 + overhead ⌈c * Real.log R.N⌉₊ P.r (2 * k) (R.jointU S k ν) T) ≤
          R.N^ε ∧
      2 ≤ R.N ∧ 2 ≤ R.N^ε)
    (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnu : S.L.nu = R.L.nu)
    (ht : R.commonTime S ≤ T)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνR : ν ≤ R.L.nu) (hνS : ν ≤ S.L.nu)
    (hξε : ξ ≤ ε)
    (hνP : P.ν = R.L.nu) (hαR : α * (P.r : ℝ) < 1)
    (stR : R.starStop P c B α ξ) (stS : S.starStop P c B α ξ)
    (adR : Admits c ξ (diagCost A * R.P.a.A₀))
    (adS : Admits c ξ (diagCost A * S.P.a.A₀))
    (szR : R.diagSize c ξ) (szS : S.diagSize c ξ)
    (hbinR : 2 * ε < 1/3 - 5 * R.L.nu) (hbinS : 2 * ε < 1/3 - 5 * S.L.nu) :
    (Selected P.K P.g P.r P.δ α ε P.ζ c B R.N (R.marked P.ν) H R.eventW R.partW →
      Selected P.K P.g P.r P.δ α ε P.ζ c B S.N (S.marked P.ν) H S.eventW S.partW →
      Propagation H (R.commonTime S) T R.N ε ν (R.diagKernel S k)
        (R.markedPassage S ν) ∧
      (∀ i j : Fin A.n, H.Adj i j → R.markedJoint S ν s(i,j) →
        R.SameCell S (R.label s(i,j)) →
        ∀ {s t : ℝ}, s ∈ R.commonSet S → t ∈ R.commonSet S →
          let e := R.label s(i,j)
          ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).transfer t s‖ ≤
            R.N^(6*ε+3*ν) ∧
          ‖(R.pairSystem S e (exteriorArms H e.l e.r) (exteriorArms H e.r e.l)).response t s‖ ≤
            R.N^(6*ε+3*ν) * |t-s|)) ∧
    (R.DeepSet H → S.DeepSet H →
      R.q.c ≤ 1/10 → S.q.c ≤ 1/10 →
      4 * R.q.c ≤ ε → 4 * S.q.c ≤ ε →
      R.smallTrees 2 δtree → S.smallTrees 2 δtree →
      δtree ≤ 3 * ε / 2 →
      boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c) →
      boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c) →
      Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε)) R.eventW →
      Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε)) S.eventW →
      R.rankControl P c B → S.rankControl P c B →
      P.ν = R.L.nu → P.ν = S.L.nu →
      P.ζ < 1/3 - 5 * R.L.nu → P.ζ < 1/3 - 5 * S.L.nu →
      0 < c → 0 < B → 0 < blockCount R.N →
      200 * B * (48 * (1 + (P.r : ℝ))) + (48 * (1 + (P.r : ℝ)))^2 ≤ ε * B^2 →
      (∀ n ≤ ⌈c * Real.log R.N⌉₊, (n : ℝ) ≤ 2 * c * Real.log R.N) →
      (1 : ℝ) ≤ 100 * c * Real.log R.N →
      (2 : ℝ) ≤ 100 * B →
      (∀ n ≤ ⌈c * Real.log R.N⌉₊, 1 + n ≤ ⌊300 * c * Real.log R.N⌋₊) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount R.N)},
        (∀ l', R.partW s(a, a') l' ≤ R.partW s(a, a') l) →
        Real.exp (penaltyS c B (Real.log R.N) (R.pairStamp hadj l)) *
          (blockCount R.N : ℝ) * R.N^(1 + P.δ - ε) ≤ R.eventW s(a, a')) →
      (∀ {a a' : Fin A.n} (hadj : H.Adj a a') {l : Fin (blockCount S.N)},
        (∀ l', S.partW s(a, a') l' ≤ S.partW s(a, a') l) →
        Real.exp (penaltyS c B (Real.log S.N) (S.pairStamp hadj l)) *
          (blockCount S.N : ℝ) * S.N^(1 + P.δ - ε) ≤ S.eventW s(a, a')) →
      ∀ i ∈ H.verts,
        (∀ (I : Fin A.n → Trip (R.commonTime S)),
          totalTime I (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support ≤ T →
          ∀ Af : Fin A.n → Field (Fin A.n) R3,
          (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
            Raw (R.diagKernel S k) (R.commonTime S) (cross H v) (Af v)) →
          ∃ Rf : Fin A.n → Op (R3 × R3),
            (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
              Transfer (I v) (cross H v) (Af v) (Rf v)) ∧
            ∀ Rf : Fin A.n → Op (R3 × R3),
              (∀ v ∈ (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support,
                Transfer (I v) (cross H v) (Af v) (Rf v)) →
              (ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support).det = 1 ∧
              ‖ordered Rf (Walk.nil : (⊤ : SimpleGraph (Fin A.n)).Walk i i).support‖ ≤
                R.N^(6*ε)) ∧
        (Scale P.K P.r (⌈c * Real.log R.N⌉₊) P.δ R.N c B C α (ε/2) →
          Scale P.K P.r (⌈c * Real.log S.N⌉₊) P.δ S.N c B C α (ε/2) →
          Pairs H (R.marked P.ν) (R.N^P.ζ) (R.N^(1-ε/2)) R.eventW →
          Pairs H (S.marked P.ν) (S.N^P.ζ) (S.N^(1-ε/2)) S.eventW →
          2 ≤ C → 1 ≤ ⌈c * Real.log R.N⌉₊ →
          R.q.c ≤ 1/10 → S.q.c ≤ 1/10 →
          4 * R.q.c ≤ ε → 4 * S.q.c ≤ ε →
          R.smallTrees 2 δtree → S.smallTrees 2 δtree →
      δtree ≤ 3 * ε / 2 →
          boostC A * Real.log R.N ≤ R.N^(ε / 2 - 2 * R.q.c) →
          boostC A * Real.log S.N ≤ S.N^(ε / 2 - 2 * S.q.c) →
          2*ε < 1/3 - 5*R.L.nu → 2*ε < 1/3 - 5*S.L.nu →
          R.secantC S * (1+Cdagger) * R.Z * Real.exp (203 / c) ≤ R.N^(3*ε/2) →
          (∑ j : Fin A.n, if j ∈ H.verts then 0 else
            ∫ t in R.commonSet S, R.kernel S (R.label s(i,j)) (S.label s(i,j)) t) ≤
            R.N^(4*ε))) :=
  R.proposition_diag_filled S wrd hk sR sS tR tS hz hcl hang hCd
    hdfR hdfS hexp hexpS prep hnum.1 hnum.2.1 he he1 ha hnum.2.2.2.2.2 hnu
    hnum.2.2.1 hnum.2.2.2.1 ht hν hν1 hνR hνS hξε hνP hαR stR stS adR adS
    szR szS hbinR hbinS

end
end NewtonI.Physical.Trial
