import NewtonI.Parameters.Select
import NewtonI.Diagonal.Eventual

open Filter
open scoped Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Pins CoulombR3.Section3.Exterior
open Timing
open CoulombR3.Section3.Diagonal Passage Local Trial Cover Series
open NewtonI.Append NewtonI.Words Timing

/-- Elapsed-time budget of `p:diag`. Physical time remains `commonTime ≤ T`. -/
def Tdiag (C9 T : ℝ) : ℝ := max 1 (C9 * T)

lemma Tdiag_eq (C9 T : ℝ) : Tdiag C9 T = max 1 (C9 * T) := rfl

lemma Tdiag_pos {C9 T : ℝ} : 0 < Tdiag C9 T := by
  rw [Tdiag_eq]
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

lemma Tdiag_ge_one {C9 T : ℝ} : 1 ≤ Tdiag C9 T := by
  rw [Tdiag_eq]
  exact le_max_left _ _

/-- Fixed numerical data chosen before the particle number. -/
structure FixedChoice (bg : Background) (err : ℝ) (herr : 0 < err) where
  B : ℝ
  c : ℝ
  A₀ : ℝ
  N0 : ℕ
  hB : 1 ≤ B
  hc : 0 < c
  hc1 : c ≤ 1
  hA : 0 < A₀
  hA1 : A₀ ≤ 1
  hRank : 0 < dRank bg err
  hRankTree : dRank bg err < dTree bg err
  hTreeStar : dTree bg err ≤ (qChoice bg err herr).test.deltaStar
  hTree : dTree bg err < 1 / 10
  hEpsZeta : 2 * eps bg err < zeta bg
  hTilt : (ranks bg err herr).Tilt (alpha bg)
  hFits : (qChoice bg err herr).Fits bg.p bg.pTube
  hJoint : kappa bg err * (jointPower bg.p : ℝ) < eps bg err / 4
  hDepth : 2 * (Fpow + 1) * df bg err ≤ Depth bg err
  hBeps : 4 / B ^ 2 < eps bg err / 16
  hBk1 : 4 * (k1 bg err : ℝ) ^ 2 / B ^ 2 < (dTree bg err - dRank bg err) / 2
  hB400 : 400 * (48 * (1 + (Rcut bg : ℝ))) / eps bg err ≤ B
  hB100 : (2 : ℝ) ≤ 100 * B
  hAd : Admits c (xi bg err) (bg.diagC * A₀)
  hTen : 10 * eps bg err ≤ 1
  hTwenty : 20 * eps bg err ≤ mu bg
  hMu : mu bg ≤ 1
  hM : 0 < Mstop bg
  hMbd : 40 ≤ (Mstop bg : ℝ) * (chiMin bg / 5)
  hPrice : priceFits (qChoice bg err herr) bg.p stepK (dg bg err) (xi bg err)
    (eps bg err) (Rcut bg) (Mstop bg) (kCyc bg)
  hComp : complexity (ranks bg err herr).r (Mstop bg)
      (Sync.size (ranks bg err herr).g (bCyc bg)) ≤
    complexity (Rcut bg) (Mstop bg) (kCyc bg)
  hCut : c < CoulombR3.Section2.selectionCut29 (eps bg err)
  hRetains :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
      R.rankControl (ranks bg err herr) c B →
        R.Retains (ranks bg err herr) c B (alpha bg) (eps bg err)
          (k1 bg err) (d2 bg)
  hPins :
    ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
      R.rankControl (ranks bg err herr) c B →
      ∀ E : PairId A.n → Set ℝ,
      (∀ e ∈ (Complete A.n).edgeSet, ∀ t ∉ E e, t ≤ A.T) →
      (∀ e, MeasurableSet (E e)) →
      (∀ e ∈ (Complete A.n).edgeSet,
        (R.eventμ e).real (E e) ≤ R.N ^ (-d2 bg) * R.eventW e) →
      ∀ (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
      R.Cases (ranks bg err herr) c B (alpha bg) (k1 bg err) D a s →
      ∀ (M₀ : ℕ) (Q : (Complete A.n).Subgraph → PairId A.n → Set ℝ),
      (∀ H ∈ underlying
          (Witness (ranks bg err herr).K
            (ranks bg err herr).g (ranks bg err herr).r R.N
            (ranks bg err herr).δ (alpha bg) (eps bg err) c B
            (R.marked (ranks bg err herr).ν) R.eventW
            (R.paperWeight (ranks bg err herr) c B) D s),
        Windows H R.eventμ A.T R.N M₀ E (Q H)) →
      selectionZ (R.marked (ranks bg err herr).ν) D
          (ranks bg err herr).r a
          (R.paperWeight (ranks bg err herr) c B) / 2 ≤
        ∑ H ∈ underlying
            (Witness (ranks bg err herr).K
              (ranks bg err herr).g (ranks bg err herr).r R.N
              (ranks bg err herr).δ (alpha bg) (eps bg err) c B
              (R.marked (ranks bg err herr).ν) R.eventW
              (R.paperWeight (ranks bg err herr) c B) D s),
          retainedCost (R.marked (ranks bg err herr).ν) a
              (R.N ^ (ranks bg err herr).ζ) R.eventW H *
            (timeProduct R.eventμ H).real
              (admissible H A.T R.P.sample B M₀ E (Q H))

/-- Family-level numerical bounds used by `p:diag` and `p:outside`.
`CdaggerD` is fixed before `C8`, `A₀` and `N₀`. -/
structure FamilyFacts (bg : Background) (err C9 : ℝ) (herr : 0 < err)
    (B c A₀ CdaggerD : ℝ) (n : ℕ) : Prop where
  bounds : ∀ {A : Cover.Family}, Matches bg A n →
    A.b = (qChoice bg err herr).b n →
    ∀ R S : Trial A, R.q = qChoice bg err herr →
      S.q = qChoice bg err herr → R.P.a.A₀ = A₀ →
      R.lagCost (aCyc bg) ∧
      R.wordC S stepK CdaggerD ≤ C8of bg err CdaggerD ∧
      (∀ m ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
        R.factWeight (ranks bg err herr) c (C8of bg err CdaggerD) m ≤
          R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ m then (-40 : ℝ) else eps bg err)) ∧
      DiagPack R S (ranks bg err herr) c (Tdiag C9 bg.T) stepK CdaggerD
        (eps bg err) A₀ (nu bg)

/-- Eventual numerical bounds at a single particle number. -/
structure EventualFacts (bg : Background) (err C9 : ℝ) (herr : 0 < err)
    (B c A₀ CdaggerD : ℝ) (n : ℕ) : Prop where
  ready : ∃ a : Arc.Parameters, a.A₀ = A₀ ∧
    (qChoice bg err herr).Ready bg.T bg.H bg.M bg.L0 a bg.p bg.pTube n
  diagSize : DiagSize (qChoice bg err herr) bg.p bg.pDiag c (xi bg err) bg.diagC n
  lag : validCost (qChoice bg err herr) n bg.p (aCyc bg)
  extra : extraConst stepK ≤ (n : ℝ) ^ kappa bg err
  boostHalf : bg.boost * Real.log n ≤ (n : ℝ) ^ (eps bg err / 2 - 2 * cf bg err)
  boostZeta : bg.boost * Real.log n ≤
    (n : ℝ) ^ (zeta bg - deltaStar bg - 2 * cf bg err)
  powTwo : (2 : ℝ) ≤ (n : ℝ) ^ eps bg err
  blocks : 0 < blockCount (n : ℝ)
  invLog : (1 : ℝ) ≤ 100 * c * Real.log n
  ceilSmall : ∀ m ≤ Nat.ceil (c * Real.log n),
    (m : ℝ) ≤ 2 * c * Real.log n ∧ 1 + m ≤ Nat.floor (300 * c * Real.log n)
  expSmall : Real.exp (1 / (c ^ 2 * Real.log n)) ≤ (n : ℝ) ^ (eps bg err / 16)
  ceilLog : (Nat.ceil (Real.log n) : ℝ) ≤ (n : ℝ) ^ (eps bg err / 16)
  absorbPos : 1 + (n : ℝ) ^ (1 + dRank bg err + 3 * eps bg err) ≤
    (n : ℝ) ^ (2 : ℝ) / 2
  absorbRet : (n : ℝ) ^ (4 * eps bg err - mu bg) + (n : ℝ) ^ (-13 : ℝ) ≤
    (n : ℝ) ^ (-mu bg / 2)
  count : (4 : ℝ) * (Nat.ceil (c * Real.log n) : ℝ) ≤ (n : ℝ) ^ eps bg err
  size : Nat.ceil (c * Real.log n) + (Rcut bg) ≤ 200 * blockCount (n : ℝ)
  scale : Scale (ranks bg err herr).K (ranks bg err herr).r
    ⌈c * Real.log n⌉₊ (ranks bg err herr).δ (n : ℝ) c B
    (complexity (Rcut bg) (Mstop bg) (kCyc bg)) (alpha bg) (eps bg err)
  scaleHalf : Scale (ranks bg err herr).K (ranks bg err herr).r
    ⌈c * Real.log n⌉₊ (ranks bg err herr).δ (n : ℝ) c B
    (complexity (Rcut bg) (Mstop bg) (kCyc bg)) (alpha bg) (eps bg err / 2)
  deepCost :
    refSecant (K0 bg err) bg * (1 + CdaggerD) * A₀ * Real.log n *
      Real.exp (203 / c) ≤ (n : ℝ) ^ (3 * eps bg err / 2)
  graphs : ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
    R.rankControl (ranks bg err herr) c B →
      R.smallTrees (k1 bg err) (dTree bg err) ∧
        R.smallTrees 2 (dTree bg err) ∧
          R.shortArms c ∧
            R.bounded (ranks bg err herr) (k1 bg err)
  bags : ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
    (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    Selected (ranks bg err herr).K (ranks bg err herr).g
      (ranks bg err herr).r (ranks bg err herr).δ (alpha bg) (eps bg err)
      (ranks bg err herr).ζ c B (n : ℝ) F H w wl →
    let r : Rules U :=
      ⟨H, F, ∅, ⌈c * Real.log n⌉₊, 0, (ranks bg err herr).K,
        (ranks bg err herr).g, (ranks bg err herr).δ⟩
    RangeData r (ranks bg err herr).r ∧
      ∀ (J : Diagonal.Family U) {x y : U}
        {Q : (⊤ : SimpleGraph U).Walk x y},
        Along r J Q →
          BagBound r J (ranks bg err herr).r (n : ℝ) c (eps bg err) (alpha bg) w
  boundary : ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
    ∀ (H : Chart A) (D : (Complete A.n).Subgraph) (s : ℕ → ℝ),
      0 < R.paperWeight (ranks bg err herr) c B H →
      R.Chosen (ranks bg err herr) c B (alpha bg) (eps bg err) D s H →
        R.Boundary (ranks bg err herr) c B (alpha bg) (eps bg err) H
  family : FamilyFacts bg err C9 herr B c A₀ CdaggerD n

end
end NewtonI.Physical

