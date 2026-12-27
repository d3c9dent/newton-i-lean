import NewtonI.Fan.Proposition
import CoulombR3.Section2.Remainder
import CoulombR3.Section2.ReduceMove
import NewtonI.Parameters.UniformRanks
import NewtonI.Physical.Settings
import NewtonI.Diagonal.Eventual
import NewtonI.Cycles.Payment
import NewtonI.Dressed.Kernel
import NewtonI.Physical.Neighbors
import NewtonI.Focus.Exponent
import NewtonI.Focus.Factor
import NewtonI.Fan.Scales
import NewtonI.Words.KeepBound
import NewtonI.Cover.Family
import NewtonI.Tube.Model
import NewtonI.Speed.Regular
import NewtonI.Occupation.Distribution
import NewtonI.Occupation.Cover
import NewtonI.Series.Lists
import NewtonI.Series.Tail
import NewtonI.Selection.Families
import CoulombR3.Section2.SyncLags
import CoulombR3.Section2.Paths
import CoulombR3.Section3.PinsPowers

open scoped Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open CoulombR3.Section2 Passage Local Trial Cover NewtonI Occupation Tube

/-- Paper-admissible background, fixed before any fine parameter. -/
structure Background where
  T : ℝ
  H : ℝ
  M : ℝ
  E : ℝ
  Rcov : ℝ
  L0 : ℝ
  hT : 0 < T
  hTshort : T < 0.089
  hH : 0 ≤ H
  hM : 1 ≤ M
  hE : 0 ≤ E
  hRcov : 0 ≤ Rcov
  hL0 : 0 < L0
  hquad : H * T ^ 2 ≤ 1 / 64
  /-- Optional fixed graph-size requirement, set before choosing B. -/
  extraTrees : ℕ := 0
  /-- Prefactor for the mask. It may be chosen after c and the probe costs. -/
  maskCost : ℝ := 3

namespace Background
variable (bg : Background)
def withCost (v : ℝ) : Background := { bg with maskCost := v }

def p : ℕ := Binary.responsePower bg.T bg.H 0
def pDiag : ℕ := Binary.responsePower bg.T bg.H (bg.H + 2)
def pTube : ℕ := tubePower bg.T bg.H bg.Rcov bg.L0
def diagC : ℝ := 64 * Binary.responseConstant bg.T bg.H (bg.H + 2)
def boost : ℝ := 32 * ((6 + 2 * bg.H) * (2 * bg.M)) ^ 2

lemma pTube_ge : 100 ≤ bg.pTube := by
  unfold pTube tubePower
  omega

lemma diagC_pos : 0 < bg.diagC := by
  unfold diagC
  have := Binary.constant_one bg.T bg.H (bg.H + 2)
  positivity

lemma boost_pos : 0 < bg.boost := by
  unfold boost
  have : 0 < (6 + 2 * bg.H) * (2 * bg.M) := by
    have := bg.hH
    have := bg.hM
    positivity
  positivity

end Background

def d0 : ℝ := 10 ^ (-5 : ℤ)

/-- Choose the exact directory constant used in the disjoint-path estimate.
Only the coarse background has been fixed at this point. -/
def fanCost (bg : Background) :=
  (Net.uniform (bulkK0 beta0) bg.L0 bg.M bg.E bg.hL0.le
    (zero_lt_one.trans_le bg.hM) bg.hE).choose

lemma fanCost_ok (bg : Background) :
    Net.Uniform (bulkK0 beta0) bg.L0 bg.M bg.E (fanCost bg) :=
  (Net.uniform (bulkK0 beta0) bg.L0 bg.M bg.E bg.hL0.le
    (zero_lt_one.trans_le bg.hM) bg.hE).choose_spec

def fanM (bg : Background) : ℕ := fanM0_80 (Fan.C₄ (fanCost bg))
def rStar : ℕ := 4000000
def Kh (bg : Background) : ℕ := 100 + packK (2 * rStar) (fanM bg)

lemma rank_size_exists (bg : Background) :
    ∃ k : ℕ, 10 ≤ k ∧ 10^4 * (Kh bg : ℝ) / d0 < (k : ℝ) ∧ 4 / (k : ℝ) < alpha0 := by
  obtain ⟨k,h⟩ := exists_nat_gt (max 10 (max (10^4 * (Kh bg : ℝ) / d0) (4 / alpha0)))
  have f := (le_max_left _ _).trans_lt h
  have g := (le_max_right _ _).trans_lt h
  have p : 0 < (k : ℝ) := (by norm_num : (0:ℝ) < 10).trans f
  have b : 0 < alpha0 := by norm_num [alpha0,beta0,gamma0]
  refine ⟨k,by exact_mod_cast f.le,(le_max_left _ _).trans_lt g,?_⟩
  rw [div_lt_iff₀ p,mul_comm]
  exact (div_lt_iff₀ b).mp ((le_max_right _ _).trans_lt g)

def Kstar (bg : Background) : ℕ := (rank_size_exists bg).choose
lemma Kstar_ge (bg : Background) : 10 ≤ Kstar bg := (rank_size_exists bg).choose_spec.1
lemma Kstar_large (bg : Background) :
    10^4 * (Kh bg : ℝ) / d0 < (Kstar bg : ℝ) ∧ 4 / (Kstar bg : ℝ) < alpha0 :=
  (rank_size_exists bg).choose_spec.2

def Gcut (bg : Background) : ℕ := coarseG (Kstar bg) (Kstar_ge bg)
def Rcut (bg : Background) : ℕ := coarseR (Kstar bg) (Kstar_ge bg)

lemma Gcut_pos (bg : Background) : 0 < (Gcut bg : ℝ) :=
  Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (coarse_range (Kstar_ge bg)).1)
lemma Rcut_pos (bg : Background) : 0 < (Rcut bg : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (coarseR_two (Kstar_ge bg)))
lemma Rcut_ge (bg : Background) : 100 ≤ Rcut bg := (coarse_range (Kstar_ge bg)).2.1

/-- Half of a positive number. -/
def halfPos (x : ℝ) : ℝ := x / 2

lemma halfPos_pos {x : ℝ} (hx : 0 < x) : 0 < halfPos x := half_pos hx
lemma halfPos_lt {x : ℝ} (hx : 0 < x) : halfPos x < x := half_lt_self hx

/-- Reference two-history secant constant, depending only on background and `K₀`. -/
def refSecant (K : ℕ) (bg : Background) : ℝ :=
  let Cvel := speedLimit K bg.M bg.H bg.E
  let Cdist := distCost K bg.H bg.M
  let IC := Real.sqrt (64 * Cdist)
  let RC := 2 * (1 + 2 * Cvel * IC)
  2 * (RC * IC + RC * IC)

lemma distCost_pos (K : ℕ) (bg : Background) : 0 < distCost K bg.H bg.M := by
  unfold distCost
  have hHM : 0 < (6 + 2 * bg.H) * (2 * bg.M) := by
    have := bg.hH
    have := bg.hM
    positivity
  have := Curve.fastCost_nn K
  positivity

lemma refSecant_pos (K : ℕ) (bg : Background) : 0 < refSecant K bg := by
  unfold refSecant
  have hC := distCost_pos K bg
  have hIC : 0 < Real.sqrt (64 * distCost K bg.H bg.M) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) hC)
  have hvel : 0 ≤ speedLimit K bg.M bg.H bg.E := by
    unfold speedLimit
    have := bg.hH
    have := bg.hM
    have := bg.hE
    positivity
  positivity

/-! ### Step B: `λ`, `λ_*`, `ζ`, `α` -/

def lamCap (bg : Background) : ℝ :=
  min (10 ^ (-8 : ℤ) / 2)
    (min (10 ^ (-7 : ℤ) / 2)
      (min (beta0 / 1000)
        (min (1 / 1000)
          (min (d0 / (200 * 34 * (Gcut bg : ℝ)))
            (min ((1 / 6 : ℝ) / 200) (1 / 100))))))

lemma lamCap_pos (bg : Background) : 0 < lamCap bg := by
  have _ := bg.hT
  have hG := (Gcut_pos bg)
  have hd0 : 0 < d0 := by unfold d0; positivity
  have hb : 0 < beta0 := beta0_pos
  unfold lamCap
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min ?_ (lt_min (by positivity) (by positivity))))))
  positivity

/-- The two absolute losses in §8.4 must be paid before selecting the pin list. -/
def seedLamCap (bg : Background) : ℝ :=
  min (lamCap bg) (min (10^(-12:ℤ)) alpha0 / (10^8 * ((Gcut bg:ℝ)+1)^2))

lemma seedLamCap_pos (bg : Background) : 0 < seedLamCap bg :=
  lt_min (lamCap_pos bg) (div_pos (lt_min (by positivity) alpha0_pos) (by positivity))

def lam (bg : Background) : ℝ := halfPos (seedLamCap bg)
def lamStar (bg : Background) : ℝ := 100 * lam bg
def zeta (bg : Background) : ℝ := 10 * lam bg

lemma lam_pos (bg : Background) : 0 < lam bg := halfPos_pos (seedLamCap_pos bg)
lemma lamStar_pos (bg : Background) : 0 < lamStar bg := by
  unfold lamStar; linarith [lam_pos bg]
lemma zeta_pos (bg : Background) : 0 < zeta bg := by
  unfold zeta; linarith [lam_pos bg]

lemma lam_lt_cap (bg : Background) : lam bg < lamCap bg :=
  (halfPos_lt (seedLamCap_pos bg)).trans_le (min_le_left _ _)

lemma lam_seed (bg : Background) :
    lam bg < min (10^(-12:ℤ)) alpha0 / (10^8 * ((Gcut bg:ℝ)+1)^2) :=
  (halfPos_lt (seedLamCap_pos bg)).trans_le (min_le_right _ _)

lemma lamCap_le_left (bg : Background) : lamCap bg ≤ 10 ^ (-8 : ℤ) / 2 :=
  min_le_left _ _
lemma lam_small (bg : Background) : lam bg < 10 ^ (-8 : ℤ) :=
  (lam_lt_cap bg).trans_le ((lamCap_le_left bg).trans (by norm_num))
lemma lamStar_small (bg : Background) : lamStar bg < 10 ^ (-5 : ℤ) := by
  have hcap : lamCap bg ≤ 10 ^ (-7 : ℤ) / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have : lam bg < 10 ^ (-7 : ℤ) / 2 := (lam_lt_cap bg).trans_le hcap
  unfold lamStar
  have h1 : 100 * lam bg < 100 * (10 ^ (-7 : ℤ) / 2) :=
    mul_lt_mul_of_pos_left this (by norm_num)
  have h2 : (100 : ℝ) * (10 ^ (-7 : ℤ) / 2) = 5 / 10 ^ 6 := by norm_num
  have h3 : (5 : ℝ) / 10 ^ 6 < (1 : ℝ) / 10 ^ 5 := by norm_num
  have h4 : (10 : ℝ) ^ (-5 : ℤ) = 1 / 10 ^ 5 := by norm_num
  have hlt : lamStar bg < 5 / 10 ^ 6 := by
    unfold lamStar
    linarith [h1, h2]
  exact (hlt.trans h3).trans_eq h4.symm
lemma lamStar_beta (bg : Background) : lamStar bg < beta0 / 10 := by
  have hcap : lamCap bg ≤ beta0 / 1000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have : lam bg < beta0 / 1000 := (lam_lt_cap bg).trans_le hcap
  unfold lamStar
  have hb := beta0_pos
  have : 100 * lam bg < 100 * (beta0 / 1000) :=
    mul_lt_mul_of_pos_left this (by norm_num)
  have : (100 : ℝ) * (beta0 / 1000) = beta0 / 10 := by ring
  linarith
lemma zeta_small (bg : Background) : zeta bg < 1 / 100 := by
  have hcap : lamCap bg ≤ 1 / 1000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have : lam bg < 1 / 1000 := (lam_lt_cap bg).trans_le hcap
  unfold zeta
  linarith
lemma lam_coarse (bg : Background) :
    (Gcut bg : ℝ) * (zeta bg + 24 * lam bg) < d0 / 200 := by
  have hG := (Gcut_pos bg)
  have hcap : lamCap bg ≤ d0 / (200 * 34 * (Gcut bg : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hlam : lam bg < d0 / (200 * 34 * (Gcut bg : ℝ)) :=
    (lam_lt_cap bg).trans_le hcap
  have hmul : 34 * (Gcut bg : ℝ) * lam bg < d0 / 200 := by
    have hden : 0 < 200 * 34 * (Gcut bg : ℝ) := by positivity
    have := (lt_div_iff₀ hden).mp hlam
    have : 200 * (34 * (Gcut bg : ℝ) * lam bg) < d0 := by linarith
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 200)).mpr (by linarith)
  unfold zeta
  convert hmul using 1
  ring
lemma lamStar_tube (bg : Background) : lamStar bg < 1 / 6 := by
  have hcap : lamCap bg ≤ (1 / 6 : ℝ) / 200 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have : lam bg < (1 / 6 : ℝ) / 200 := (lam_lt_cap bg).trans_le hcap
  unfold lamStar
  have : 100 * lam bg < 100 * ((1 / 6 : ℝ) / 200) :=
    mul_lt_mul_of_pos_left this (by norm_num)
  have : (100 : ℝ) * ((1 / 6 : ℝ) / 200) = 1 / 12 := by ring
  linarith

def alphaCap (bg : Background) : ℝ :=
  min (uniformDrop (Kstar bg) (Rcut bg))
    (min (1 / (2 * (Rcut bg : ℝ)))
      (min 1
        (min ((d0 / 50) / (Gcut bg : ℝ) - zeta bg - 24 * lam bg)
          (1 / (10 ^ 7 * ((Gcut bg : ℝ) + 1) ^ 4)))))

lemma alpha_room (bg : Background) :
    0 < (d0 / 50) / (Gcut bg : ℝ) - zeta bg - 24 * lam bg := by
  have hG := (Gcut_pos bg)
  have h := lam_coarse bg
  unfold zeta
  have : 34 * lam bg < (d0 / 200) / (Gcut bg : ℝ) := by
    rw [lt_div_iff₀ hG]
    have := h
    unfold zeta at this
    convert this using 1
    ring
  have hd0 : 0 < d0 := by unfold d0; positivity
  have : (d0 / 200) / (Gcut bg : ℝ) ≤ (d0 / 50) / (Gcut bg : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hG.le
  linarith

lemma alphaCap_pos (bg : Background) : 0 < alphaCap bg := by
  have hdrop := uniformDrop_pos (K := (Kstar bg)) (R := (Rcut bg)) ((by decide : 1 ≤ 10).trans (Kstar_ge bg)) (coarseR_two (Kstar_ge bg))
  have hR := (Rcut_pos bg)
  have hG := (Gcut_pos bg)
  have hroom := alpha_room bg
  unfold alphaCap
  exact lt_min hdrop (lt_min (by positivity) (lt_min (by positivity)
    (lt_min hroom (by positivity))))

def seedAlphaCap (bg : Background) : ℝ :=
  min (alphaCap bg) ((lam bg/1000000)/(10^8*((Gcut bg:ℝ)+1)^4))

lemma seedAlphaCap_pos (bg : Background) : 0 < seedAlphaCap bg :=
  lt_min (alphaCap_pos bg) (by have := lam_pos bg; positivity)

def alpha (bg : Background) : ℝ := halfPos (seedAlphaCap bg)

lemma alpha_pos (bg : Background) : 0 < alpha bg := halfPos_pos (seedAlphaCap_pos bg)
lemma alpha_lt_cap (bg : Background) : alpha bg < alphaCap bg :=
  (halfPos_lt (seedAlphaCap_pos bg)).trans_le (min_le_left _ _)

lemma alpha_seed (bg : Background) :
    alpha bg < (lam bg/1000000)/(10^8*((Gcut bg:ℝ)+1)^4) :=
  (halfPos_lt (seedAlphaCap_pos bg)).trans_le (min_le_right _ _)

lemma alpha_drop (bg : Background) : alpha bg < uniformDrop (Kstar bg) (Rcut bg) :=
  (alpha_lt_cap bg).trans_le (min_le_left _ _)
lemma alpha_R (bg : Background) : alpha bg * (Rcut bg : ℝ) < 1 := by
  have : alpha bg < 1 / (2 * (Rcut bg : ℝ)) :=
    (alpha_lt_cap bg).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hR := (Rcut_pos bg)
  have := (lt_div_iff₀ (by positivity : 0 < 2 * (Rcut bg : ℝ))).mp this
  linarith
lemma alpha_le_one (bg : Background) : alpha bg ≤ 1 :=
  ((alpha_lt_cap bg).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
lemma alpha_coarse (bg : Background) :
    (alpha bg + zeta bg + 24 * lam bg) * (Gcut bg : ℝ) < d0 / 50 := by
  have hG := (Gcut_pos bg)
  have : alpha bg < (d0 / 50) / (Gcut bg : ℝ) - zeta bg - 24 * lam bg :=
    (alpha_lt_cap bg).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
  have := (lt_div_iff₀ hG).mp (show alpha bg + zeta bg + 24 * lam bg <
      (d0 / 50) / (Gcut bg : ℝ) by linarith)
  linarith

/-! ### Step C: local scales, cycle windows, `χ_min`, `M` -/

def nu (bg : Background) : ℝ := lam bg / (2 * 10 ^ 8)
def deltaStar (bg : Background) : ℝ := lam bg / (2 * 10 ^ 8)
def chiMin (bg : Background) : ℝ := nu bg / 1000

lemma nu_pos (bg : Background) : 0 < nu bg := by
  unfold nu; have := lam_pos bg; positivity
lemma deltaStar_pos (bg : Background) : 0 < deltaStar bg := by
  unfold deltaStar; have := lam_pos bg; positivity
lemma chiMin_pos (bg : Background) : 0 < chiMin bg := by
  unfold chiMin; have := nu_pos bg; positivity

/-- First §6 scale. Defined before `κ`, and independent of `κ`, `df`, and `dg`. -/
def nuPin (bg : Background) : ℝ := min (nu bg) (alpha bg / 20000)

lemma nuPin_pos (bg : Background) : 0 < nuPin bg :=
  lt_min (nu_pos bg) (div_pos (alpha_pos bg) (by norm_num))

/-- Successive pin scales. Index `0` is `nuPin`. -/
def pinLevels (bg : Background) : ℕ → ℝ :=
  CoulombR3.Section3.Pins.Powers.levels (Gcut bg) (alpha bg) (nuPin bg)

lemma pinLevels_pos (bg : Background) (i : ℕ) : 0 < pinLevels bg i :=
  CoulombR3.Section3.Pins.Powers.levels_pos (alpha_pos bg) (nuPin_pos bg) (Gcut bg) i

lemma pinLevels_strictAnti (bg : Background) : StrictAnti (pinLevels bg) :=
  CoulombR3.Section3.Pins.Powers.decrease (alpha_pos bg) (nuPin_pos bg) (Gcut bg)

lemma pinLevels_zero (bg : Background) : pinLevels bg 0 = nuPin bg := rfl

lemma nuPin_lt_alpha (bg : Background) : nuPin bg < alpha bg / 100 := by
  have h : nuPin bg ≤ alpha bg / 20000 := min_le_right _ _
  have hα := alpha_pos bg
  linarith

/-- A common lower scale and upper cycle size, prior to the time and rank budgets. -/
def seedB (bg : Background) := pinLevels bg (Gcut bg + 2)
def seedK (bg : Background) := Sync.size (Gcut bg) (seedB bg)
def seedTau (bg : Background) := seedB bg / 10^6
def seedEta (bg : Background) := seedTau bg / 1000
def seedLimit (bg : Background) := Reduction.lim (Gcut bg) (seedK bg) (seedEta bg)

lemma seedB_pos (bg : Background) : 0 < seedB bg := pinLevels_pos bg _
lemma seedTau_pos (bg : Background) : 0 < seedTau bg := by
  unfold seedTau; have := seedB_pos bg; positivity
lemma seedEta_pos (bg : Background) : 0 < seedEta bg := by
  unfold seedEta; have := seedTau_pos bg; positivity

/-- Exception exponent for §6. Fixed from the pin list before `κ`. -/
def d2 (bg : Background) : ℝ :=
  min (seedEta bg / 1000) (1 / 2000)

lemma d2_pos (bg : Background) : 0 < d2 bg :=
  lt_min (div_pos (seedEta_pos bg) (by norm_num)) (by norm_num)

lemma d2_le_pin (bg : Background) :
    d2 bg ≤ pinLevels bg ((Gcut bg) + 2) / 200000 := by
  have e : d2 bg ≤ seedEta bg / 1000 := min_le_left _ _
  unfold seedEta seedTau seedB at e
  linarith only [e,pinLevels_pos bg (Gcut bg + 2)]

lemma d2_lt (bg : Background) : d2 bg < 1 / 1000 :=
  (min_le_right _ _).trans_lt (by norm_num)
lemma nu_small (bg : Background) : nu bg < lam bg / 1000000 / 100 := by
  unfold nu
  have := lam_pos bg
  field_simp
  linarith
lemma deltaStar_small (bg : Background) :
    deltaStar bg < lam bg / 1000000 / 100 := by
  unfold deltaStar
  have := lam_pos bg
  field_simp
  linarith
lemma lamStar_lo (bg : Background) : 100 * lam bg ≤ lamStar bg := le_rfl

def testParams (bg : Background) : LocalTestParams where
  lam := lam bg
  lamStar := lamStar bg
  deltaStar := deltaStar bg
  nu := nu bg
  hlam_pos := lam_pos bg
  hlam_lt := lam_small bg
  hlamStar_lo := lamStar_lo bg
  hlamStar_lt := lamStar_small bg
  hdelta_pos := deltaStar_pos bg
  hdelta_lt := deltaStar_small bg
  hnu_pos := nu_pos bg
  hnu_lt := nu_small bg

lemma test_chi (bg : Background) : (testParams bg).chi = chiMin bg := rfl
lemma test_a (bg : Background) : (testParams bg).a = lam bg / 1000000 := by
  rw [LocalTestParams.a_eq]; rfl

def bCyc (bg : Background) : ℝ := lam bg / 20
def kCyc (bg : Background) : ℕ := Sync.size (Gcut bg) (bCyc bg)
def aCyc (bg : Background) : ℝ :=
  min (bCyc bg / 2) (alpha bg / (2 * max (kCyc bg : ℝ) 1))

lemma bCyc_pos (bg : Background) : 0 < bCyc bg := by
  unfold bCyc; have := lam_pos bg; positivity
lemma aCyc_pos (bg : Background) : 0 < aCyc bg := by
  unfold aCyc
  have hb := bCyc_pos bg
  have ha := alpha_pos bg
  have : 0 < (2 * max (kCyc bg : ℝ) 1) := by positivity
  exact lt_min (half_pos hb) (div_pos ha this)
lemma aCyc_lt_b (bg : Background) : aCyc bg < bCyc bg :=
  (min_le_left _ _).trans_lt (half_lt_self (bCyc_pos bg))
lemma bCyc_lt (bg : Background) : bCyc bg < lam bg / 10 := by
  unfold bCyc
  have := lam_pos bg
  linarith

def Mstop (bg : Background) : ℕ := Nat.ceil (200 / chiMin bg)

lemma Mstop_pos (bg : Background) : 0 < Mstop bg :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) (chiMin_pos bg))

lemma Mstop_bound (bg : Background) : 40 ≤ (Mstop bg : ℝ) * (chiMin bg / 5) := by
  have hχ := chiMin_pos bg
  have hceil : 200 / chiMin bg ≤ (Mstop bg : ℝ) := Nat.le_ceil _
  have : 200 / chiMin bg * (chiMin bg / 5) = 40 := by field_simp; ring
  have := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ chiMin bg / 5)
  linarith

/-! ### Step D: `ε`, `γ`, `β`, `K₀`, `k₁` -/

def mu (bg : Background) : ℝ := min (alpha bg) (chiMin bg / 5)

lemma mu_pos (bg : Background) : 0 < mu bg :=
  lt_min (alpha_pos bg) (by have := chiMin_pos bg; positivity)

lemma mu_lt_26 (bg : Background) : mu bg < 26 := by
  have : mu bg ≤ alpha bg := min_le_left _ _
  have : alpha bg ≤ 1 := alpha_le_one bg
  linarith

lemma mu_le_one (bg : Background) : mu bg ≤ 1 :=
  (min_le_left _ _).trans (alpha_le_one bg)

def epsCap (bg : Background) (err : ℝ) : ℝ :=
  min (mu bg / 100)
    (min (chiMin bg / 1000)
      (min (zeta bg / 10)
        (min (1 / 1000)
          (min err
            (min (alpha bg / 10)
              (min (1 / 8)
                (min ((1 / 3 - 5 * nu bg) / 4)
                  (min ((1 / 3 - 3 * chiMin bg) / 4)
                    ((1 - chiMin bg) / 8)))))))))

lemma epsCap_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < epsCap bg err := by
  have hμ := mu_pos bg
  have hχ := chiMin_pos bg
  have hζ := zeta_pos bg
  have ha := alpha_pos bg
  have hnu := nu_small bg
  have hlam := lam_small bg
  have hchi : chiMin bg < 1 / 1000 := by
    unfold chiMin nu
    have : lam bg < 1 := (lam_small bg).trans (by norm_num)
    have : nu bg < 1 / 10 ^ 8 := by
      unfold nu
      have := lam_pos bg
      field_simp
      linarith
    linarith
  have hnu' : 5 * nu bg < 1 / 3 := by
    have : nu bg < 1 / 100 := by
      unfold nu
      have := lam_small bg
      have : lam bg < 1 := this.trans (by norm_num)
      field_simp
      linarith
    linarith
  unfold epsCap
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min herr (lt_min (by positivity) (lt_min (by positivity)
      (lt_min ?_ (lt_min ?_ ?_))))))))
  · linarith
  · linarith
  · linarith

def seedEpsCap (bg : Background) (err : ℝ) := min (epsCap bg err) (seedEta bg / 1000)
lemma seedEpsCap_pos (bg : Background) {err : ℝ} (herr : 0 < err) :
    0 < seedEpsCap bg err :=
  lt_min (epsCap_pos bg herr) (div_pos (seedEta_pos bg) (by norm_num))
def eps (bg : Background) (err : ℝ) : ℝ := halfPos (seedEpsCap bg err)

lemma eps_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < eps bg err :=
  halfPos_pos (seedEpsCap_pos bg herr)
lemma eps_lt_cap (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err < epsCap bg err :=
  (halfPos_lt (seedEpsCap_pos bg herr)).trans_le (min_le_left _ _)
lemma eps_seed (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err < seedEta bg / 1000 :=
  (halfPos_lt (seedEpsCap_pos bg herr)).trans_le (min_le_right _ _)

lemma eps_mu (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err < mu bg / 100 :=
  (eps_lt_cap bg herr).trans_le (min_le_left _ _)
lemma eps_chi (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err < chiMin bg / 1000 :=
  (eps_lt_cap bg herr).trans_le ((min_le_right _ _).trans (min_le_left _ _))
lemma eps_zeta (bg : Background) {err : ℝ} (herr : 0 < err) :
    2 * eps bg err < zeta bg := by
  have : eps bg err < zeta bg / 10 :=
    (eps_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hζ := zeta_pos bg
  linarith
lemma eps_small (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err < 1 / 1000 :=
  (eps_lt_cap bg herr).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
lemma ten_eps (bg : Background) {err : ℝ} (herr : 0 < err) :
    10 * eps bg err ≤ 1 := by
  have := eps_small bg herr
  linarith
lemma twenty_eps_mu (bg : Background) {err : ℝ} (herr : 0 < err) :
    20 * eps bg err ≤ mu bg := by
  have := eps_mu bg herr
  have := mu_pos bg
  linarith
lemma eps_err (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err < err :=
  (eps_lt_cap bg herr).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
lemma eps_alpha (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err < alpha bg / 10 :=
  (eps_lt_cap bg herr).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))))
lemma eps_eighth (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err ≤ 1 / 8 :=
  ((eps_lt_cap bg herr).trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))))))).le
lemma eps_le_one (bg : Background) {err : ℝ} (herr : 0 < err) :
    eps bg err ≤ 1 :=
  (eps_eighth bg herr).trans (by norm_num)
lemma eps_nu (bg : Background) {err : ℝ} (herr : 0 < err) :
    2 * eps bg err < 1 / 3 - 5 * nu bg := by
  have : eps bg err < (1 / 3 - 5 * nu bg) / 4 :=
    (eps_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))))))
  have : 0 < 1 / 3 - 5 * nu bg := by
    have := eps_pos bg herr
    linarith
  linarith
lemma eps_hang (bg : Background) {err : ℝ} (herr : 0 < err) :
    2 * eps bg err < 1 / 3 - 3 * chiMin bg := by
  have : eps bg err < (1 / 3 - 3 * chiMin bg) / 4 :=
    (eps_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_left _ _)))))))))
  have : 0 < 1 / 3 - 3 * chiMin bg := by
    have := eps_pos bg herr
    linarith
  linarith

def gammaCap (bg : Background) (err : ℝ) : ℝ :=
  min ((testParams bg).a / 100) (eps bg err / 8)

lemma gammaCap_pos (bg : Background) {err : ℝ} (herr : 0 < err) :
    0 < gammaCap bg err := by
  have ha : 0 < (testParams bg).a := (testParams bg).a_pos
  have he := eps_pos bg herr
  exact lt_min (by positivity) (by positivity)

def gamma (bg : Background) (err : ℝ) : ℝ := halfPos (gammaCap bg err)
def beta (bg : Background) (err : ℝ) : ℝ := gamma bg err / 2
def K0 (bg : Background) (err : ℝ) : ℕ := Nat.ceil (4 / beta bg err)

lemma gamma_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < gamma bg err :=
  halfPos_pos (gammaCap_pos bg herr)
lemma gamma_small (bg : Background) {err : ℝ} (herr : 0 < err) :
    gamma bg err < (testParams bg).a / 100 :=
  (halfPos_lt (gammaCap_pos bg herr)).trans_le (min_le_left _ _)
lemma four_gamma (bg : Background) {err : ℝ} (herr : 0 < err) :
    4 * gamma bg err < eps bg err / 2 := by
  have : gamma bg err < eps bg err / 8 :=
    (halfPos_lt (gammaCap_pos bg herr)).trans_le (min_le_right _ _)
  linarith
lemma beta_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < beta bg err :=
  half_pos (gamma_pos bg herr)

def kLim : ℕ := 302 * m0
def k1 (bg : Background) (err : ℝ) : ℕ :=
  max (max (max kLim (bulkK0 beta0)) (max bg.extraTrees (seedLimit bg))) (max (K0 bg err) (max (kCyc bg) 2))

lemma k1_ge_two (bg : Background) (err : ℝ) : 2 ≤ k1 bg err :=
  le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
lemma k1_ge_size (bg : Background) (err : ℝ) : kCyc bg ≤ k1 bg err :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
lemma k1_ge_K0 (bg : Background) (err : ℝ) : K0 bg err ≤ k1 bg err :=
  le_max_of_le_right (le_max_left _ _)
lemma k1_ge_lim (bg : Background) (err : ℝ) : kLim ≤ k1 bg err :=
  le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
lemma k1_ge_coarse (bg : Background) (err : ℝ) : bulkK0 beta0 ≤ k1 bg err :=
  le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
lemma k1_ge_extra (bg : Background) (err : ℝ) : bg.extraTrees ≤ k1 bg err :=
  le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
lemma k1_ge_seed (bg : Background) (err : ℝ) : seedLimit bg ≤ k1 bg err :=
  le_max_of_le_left (le_max_of_le_right (le_max_right _ _))

/-! ### Step E: `δ_tree`, `δ`, `c_f`, `ξ` -/

def dTreeCap (bg : Background) (err : ℝ) : ℝ :=
  min (aCyc bg)
    (min (eps bg err)
      (min err
        (min (lam bg / 10 ^ 8) (deltaStar bg))))

lemma dTreeCap_pos (bg : Background) {err : ℝ} (herr : 0 < err) :
    0 < dTreeCap bg err := by
  have ha := aCyc_pos bg
  have he := eps_pos bg herr
  have hl := lam_pos bg
  have hd := deltaStar_pos bg
  unfold dTreeCap
  exact lt_min ha (lt_min he (lt_min herr (lt_min (by positivity) hd)))

def dTree (bg : Background) (err : ℝ) : ℝ := dTreeCap bg err / 100
def dRank (bg : Background) (err : ℝ) : ℝ := dTree bg err / 2
def cf (bg : Background) (err : ℝ) : ℝ := eps bg err / 20
def xi (bg : Background) (err : ℝ) : ℝ :=
  eps bg err / (2000 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1))

lemma dTree_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < dTree bg err := by
  unfold dTree; have := dTreeCap_pos bg herr; positivity
lemma dRank_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < dRank bg err :=
  half_pos (dTree_pos bg herr)
lemma dRank_lt_tree (bg : Background) {err : ℝ} (herr : 0 < err) :
    dRank bg err < dTree bg err :=
  half_lt_self (dTree_pos bg herr)
lemma dTree_lt_star (bg : Background) {err : ℝ} (herr : 0 < err) :
    dTree bg err < deltaStar bg := by
  have : dTreeCap bg err ≤ deltaStar bg :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have := dTreeCap_pos bg herr
  unfold dTree
  linarith
lemma dTree_lt_tenth (bg : Background) {err : ℝ} (herr : 0 < err) :
    dTree bg err < 1 / 10 := by
  have hstar := dTree_lt_star bg herr
  have : deltaStar bg < 1 / 10 := by
    have := deltaStar_small bg
    have := lam_small bg
    have : lam bg / 10 ^ 6 / 100 < 1 / 10 := by
      have : lam bg < 1 := (lam_small bg).trans (by norm_num)
      have : (0 : ℝ) < 10 ^ 6 := by positivity
      field_simp
      linarith
    linarith
  linarith
lemma dRank_lt_tenth (bg : Background) {err : ℝ} (herr : 0 < err) :
    dRank bg err < 1 / 10 :=
  (dRank_lt_tree bg herr).trans (dTree_lt_tenth bg herr)
lemma dTree_eps (bg : Background) {err : ℝ} (herr : 0 < err) :
    dTree bg err ≤ 3 * eps bg err / 2 := by
  have : dTreeCap bg err ≤ eps bg err :=
    (min_le_right _ _).trans (min_le_left _ _)
  have he := eps_pos bg herr
  unfold dTree
  linarith
lemma dRank_eps (bg : Background) {err : ℝ} (herr : 0 < err) :
    dRank bg err < eps bg err / 4 := by
  have : dTree bg err ≤ eps bg err / 100 := by
    have : dTreeCap bg err ≤ eps bg err :=
      (min_le_right _ _).trans (min_le_left _ _)
    unfold dTree
    linarith
  unfold dRank
  have he := eps_pos bg herr
  linarith
lemma cf_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < cf bg err := by
  unfold cf; have := eps_pos bg herr; positivity
lemma cf_small (bg : Background) {err : ℝ} (herr : 0 < err) :
    cf bg err < eps bg err / 10 := by
  unfold cf
  have := eps_pos bg herr
  linarith
lemma cf_tenth (bg : Background) {err : ℝ} (herr : 0 < err) :
    cf bg err ≤ 1 / 10 := by
  have := cf_small bg herr
  have := eps_small bg herr
  linarith
lemma four_cf (bg : Background) {err : ℝ} (herr : 0 < err) :
    4 * cf bg err ≤ eps bg err := by
  unfold cf
  have := eps_pos bg herr
  linarith
lemma two_cf (bg : Background) {err : ℝ} (herr : 0 < err) :
    2 * cf bg err ≤ eps bg err := by
  have := four_cf bg herr
  have := cf_pos bg herr
  linarith
lemma xi_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < xi bg err := by
  unfold xi
  have := eps_pos bg herr
  have := (Rcut_pos bg)
  positivity
lemma xi_le_eps (bg : Background) {err : ℝ} (herr : 0 < err) : xi bg err ≤ eps bg err := by
  unfold xi
  have he := (eps_pos bg herr).le
  have hden : (1 : ℝ) ≤ 2000 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1) := by
    have := (Rcut_pos bg)
    have : (0 : ℝ) ≤ Mstop bg := Nat.cast_nonneg _
    nlinarith
  exact div_le_self he hden

lemma xi_le_one (bg : Background) {err : ℝ} (herr : 0 < err) : xi bg err ≤ 1 := by
  have he := eps_small bg herr
  have hden : (1 : ℝ) ≤ 2000 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1) := by
    have := (Rcut_pos bg)
    have : (0 : ℝ) ≤ Mstop bg := Nat.cast_nonneg _
    nlinarith
  unfold xi
  have he0 := (eps_pos bg herr).le
  have : eps bg err / (2000 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1)) ≤ eps bg err :=
    div_le_self he0 hden
  linarith

lemma zeta_nu (bg : Background) : zeta bg < 1 / 3 - 5 * nu bg := by
  have := zeta_small bg
  have : nu bg < 1 / 100 := by
    have := nu_small bg
    have := lam_small bg
    have : lam bg < 1 := this.trans (by norm_num)
    field_simp at this ⊢
    linarith
  linarith

lemma chiMin_small (bg : Background) : chiMin bg < 1 / 1000 := by
  unfold chiMin nu
  have hl := lam_small bg
  have : lam bg < 1 := hl.trans (by norm_num)
  have hν : nu bg < 1 / 10 ^ 8 := by
    unfold nu
    have := lam_pos bg
    field_simp
    linarith
  linarith

lemma hexp_cf (bg : Background) {err : ℝ} (herr : 0 < err) :
    2 * eps bg err + chiMin bg + 2 * cf bg err ≤ 1 := by
  have he := eps_small bg herr
  have hχ := chiMin_small bg
  have hcf := cf_small bg herr
  linarith

/-! ### Ranks built from the chosen exponents -/

def ranks (bg : Background) (err : ℝ) (herr : 0 < err) : Trial.Ranks where
  K := (Kstar bg)
  hk := (Kstar_ge bg)
  δ := dRank bg err
  hd := dRank_pos bg herr
  hu := dRank_lt_tenth bg herr
  ζ := zeta bg
  hz := (zeta_pos bg).le
  ν := nu bg

lemma ranks_g (bg : Background) (err : ℝ) (herr : 0 < err) :
    (ranks bg err herr).g = (Gcut bg) :=
  coarseG_eq (Kstar_ge bg) (dRank_pos bg herr)
lemma ranks_r (bg : Background) (err : ℝ) (herr : 0 < err) :
    (ranks bg err herr).r = (Rcut bg) :=
  coarseR_eq (Kstar_ge bg) (dRank_pos bg herr)

lemma ranks_tilt (bg : Background) (err : ℝ) (herr : 0 < err) :
    (ranks bg err herr).Tilt (alpha bg) := by
  refine ⟨alpha_pos bg, ?_, ?_⟩
  · simpa [ranks_r bg err herr] using alpha_R bg
  · intro j hj
    have hj' : j < (Rcut bg) := by simpa [ranks_r bg err herr] using hj
    exact (alpha_drop bg).trans_le
      (rank_drop_ge_uniform (Kstar_ge bg) (dRank_pos bg herr) hj')

/-! ### Steps G–I: multiplier, powers, `κ`, depths, `C_†`, `C₈` -/

def stepK : ℝ := 1
lemma stepK_pos : 0 < stepK := by unfold stepK; norm_num
lemma stepK_nn : 0 ≤ stepK := stepK_pos.le

def Fpow : ℝ := Focus.power stepK
lemma Fpow_ge : 2 ≤ Fpow := Focus.power_ge stepK_nn

def Cf : ℝ := max (2 * (Fpow + 1) + 4) 10
lemma Cf_pos : 0 < Cf := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
lemma Cf_scale : 2 * (Fpow + 1) < Cf :=
  (lt_add_of_pos_right _ (by norm_num)).trans_le (le_max_left _ _)

def mixMax (bg : Background) : ℕ :=
  mixExponent bg.p (Rcut bg) (kCyc bg)

lemma mixMax_pos (bg : Background) : 0 < (mixMax bg : ℝ) := by
  unfold mixMax mixExponent
  positivity

def kappaCap (bg : Background) (err : ℝ) : ℝ :=
  min (d2 bg / (4 * 13 * (Settings.power bg.p : ℝ)))
    (min (cf bg err / 4)
      (min (gamma bg err / 30)
        (min (beta bg err / 2000)
          (min ((testParams bg).rho / 1200)
            (min (chiMin bg / (13 * (Settings.power bg.p : ℝ)))
              (min ((1 / 6 - lamStar bg) / (5 * (bg.pTube : ℝ)))
                (min (xi bg err / (8 * (bg.pDiag : ℝ)))
                  (min ((eps bg err / 4) / (jointPower bg.p : ℝ))
                    (min ((eps bg err / 4) / (mixMax bg : ℝ))
                      (aCyc bg / (2 * 13 * (Settings.power bg.p : ℝ))))))))))))

lemma power_p_pos (bg : Background) : 0 < (Settings.power bg.p : ℝ) := by
  unfold Settings.power
  positivity

lemma pDiag_pos (bg : Background) : 0 < (bg.pDiag : ℝ) := by
  have : 1 ≤ bg.pDiag := by
    unfold Background.pDiag Binary.responsePower
    exact le_max_of_le_left (Nat.le_add_left _ _)
  exact_mod_cast this

lemma jointPower_pos (bg : Background) : 0 < (jointPower bg.p : ℝ) := by
  unfold jointPower
  positivity

lemma kappaCap_pos (bg : Background) {err : ℝ} (herr : 0 < err) :
    0 < kappaCap bg err := by
  have hcf := cf_pos bg herr
  have hg := gamma_pos bg herr
  have hb := beta_pos bg herr
  have hρ := (testParams bg).rho_pos
  have hχ := chiMin_pos bg
  have hp := power_p_pos bg
  have ht := lamStar_tube bg
  have hpT : 0 < (bg.pTube : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 100) bg.pTube_ge)
  have hξ := xi_pos bg herr
  have hpD := pDiag_pos bg
  have he := eps_pos bg herr
  have hj := jointPower_pos bg
  have hm := mixMax_pos bg
  have ha := aCyc_pos bg
  have hd2 := d2_pos bg
  unfold kappaCap
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min ?_ (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))))))
  exact div_pos (sub_pos.mpr ht) (by positivity)

/-- Reserve a fraction of the binary gain for local coordinates and chart indices.
This exponent is fixed before either depth exponent is chosen. -/
def ledgerPower (bg : Background) : ℝ :=
  1000 * ((bg.pTube : ℝ) + (Settings.power bg.p : ℝ) + 1)

lemma ledgerPower_pos (bg : Background) : 0 < ledgerPower bg := by
  unfold ledgerPower; positivity

def seedPower (bg : Background) : ℝ :=
  ledgerPower bg * (((seedLimit bg:ℝ)+1)^2 * ((Gcut bg:ℝ)+1)^2)

lemma ledger_le_seed (bg : Background) : ledgerPower bg ≤ seedPower bg := by
  have a : (1:ℝ) ≤ (seedLimit bg:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have b : (1:ℝ) ≤ (Gcut bg:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact le_mul_of_one_le_right (ledgerPower_pos bg).le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ a) (one_le_pow₀ b))

lemma seedPower_pos (bg : Background) : 0 < seedPower bg :=
  (ledgerPower_pos bg).trans_le (ledger_le_seed bg)

lemma ledgerCap_pos (bg : Background) {err : ℝ} (herr : 0 < err) :
    0 < min (kappaCap bg err) (xi bg err / seedPower bg) :=
  lt_min (kappaCap_pos bg herr) (div_pos (xi_pos bg herr) (seedPower_pos bg))

def kappa (bg : Background) (err : ℝ) : ℝ :=
  halfPos (min (kappaCap bg err) (xi bg err / seedPower bg))
def df (bg : Background) (err : ℝ) : ℝ := kappa bg err / (2 * Cf)
def Depth (bg : Background) (err : ℝ) : ℝ := Cf * df bg err
def dg (bg : Background) (err : ℝ) : ℝ :=
  halfPos (min (df bg err / 100) (eps bg err / (8 * (Fpow + 1))))

lemma kappa_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < kappa bg err :=
  halfPos_pos (ledgerCap_pos bg herr)
lemma kappa_lt_cap (bg : Background) {err : ℝ} (herr : 0 < err) :
    kappa bg err < kappaCap bg err :=
  (halfPos_lt (ledgerCap_pos bg herr)).trans_le (min_le_left _ _)

lemma kappa_ledger (bg : Background) {err : ℝ} (herr : 0 < err) :
    kappa bg err * ledgerPower bg < xi bg err :=
  (mul_le_mul_of_nonneg_left (ledger_le_seed bg) (kappa_pos bg herr).le).trans_lt
    ((lt_div_iff₀ (seedPower_pos bg)).mp
      ((halfPos_lt (ledgerCap_pos bg herr)).trans_le (min_le_right _ _)))

lemma kappa_cf (bg : Background) {err : ℝ} (herr : 0 < err) :
    kappa bg err < cf bg err / 4 :=
  (kappa_lt_cap bg herr).trans_le ((min_le_right _ _).trans (min_le_left _ _))
lemma kappa_gamma (bg : Background) {err : ℝ} (herr : 0 < err) :
    30 * kappa bg err < gamma bg err := by
  have : kappa bg err < gamma bg err / 30 :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  linarith
lemma kappa_beta (bg : Background) {err : ℝ} (herr : 0 < err) :
    200 * kappa bg err < beta bg err / 10 := by
  have : kappa bg err < beta bg err / 2000 :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
  linarith
lemma kappa_rho (bg : Background) {err : ℝ} (herr : 0 < err) :
    1200 * kappa bg err < (testParams bg).rho := by
  have : kappa bg err < (testParams bg).rho / 1200 :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  linarith
lemma kappa_chi (bg : Background) {err : ℝ} (herr : 0 < err) :
    13 * (kappa bg err * (Settings.power bg.p : ℝ)) < chiMin bg := by
  have hp := power_p_pos bg
  have : kappa bg err < chiMin bg / (13 * (Settings.power bg.p : ℝ)) :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))))
  have := (lt_div_iff₀ (by positivity : 0 < 13 * (Settings.power bg.p : ℝ))).mp this
  linarith
lemma kappa_tube (bg : Background) {err : ℝ} (herr : 0 < err) :
    kappa bg err * ((5 * bg.pTube : ℕ) : ℝ) < 1 / 6 - lamStar bg := by
  have hpT : 0 < (bg.pTube : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 100) bg.pTube_ge)
  have : kappa bg err < (1 / 6 - lamStar bg) / (5 * (bg.pTube : ℝ)) :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have := (lt_div_iff₀ (by positivity : 0 < 5 * (bg.pTube : ℝ))).mp this
  push_cast
  linarith
lemma kappa_diag (bg : Background) {err : ℝ} (herr : 0 < err) :
    8 * kappa bg err * (bg.pDiag : ℝ) < xi bg err := by
  have hpD := pDiag_pos bg
  have : kappa bg err < xi bg err / (8 * (bg.pDiag : ℝ)) :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))))))
  have := (lt_div_iff₀ (by positivity : 0 < 8 * (bg.pDiag : ℝ))).mp this
  linarith
lemma kappa_joint (bg : Background) {err : ℝ} (herr : 0 < err) :
    kappa bg err * (jointPower bg.p : ℝ) < eps bg err / 4 := by
  have hj := jointPower_pos bg
  have : kappa bg err < (eps bg err / 4) / (jointPower bg.p : ℝ) :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))
  have := (lt_div_iff₀ hj).mp this
  linarith
lemma kappa_mix (bg : Background) {err : ℝ} (herr : 0 < err) :
    kappa bg err * (mixMax bg : ℝ) < eps bg err / 4 := by
  have hm := mixMax_pos bg
  have : kappa bg err < (eps bg err / 4) / (mixMax bg : ℝ) :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _))))))))))
  have := (lt_div_iff₀ hm).mp this
  linarith
lemma kappa_lag (bg : Background) {err : ℝ} (herr : 0 < err) :
    13 * (kappa bg err * (Settings.power bg.p : ℝ)) < aCyc bg / 2 := by
  have hp := power_p_pos bg
  have : kappa bg err < aCyc bg / (2 * 13 * (Settings.power bg.p : ℝ)) :=
    (kappa_lt_cap bg herr).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))))))))))
  have := (lt_div_iff₀ (by positivity : 0 < 2 * 13 * (Settings.power bg.p : ℝ))).mp this
  linarith

lemma kappa_pin_budget (bg : Background) {err : ℝ} (herr : 0 < err) :
    13 * (Settings.power bg.p : ℝ) * kappa bg err < d2 bg / 4 := by
  have hp := power_p_pos bg
  have : kappa bg err < d2 bg / (4 * 13 * (Settings.power bg.p : ℝ)) :=
    (kappa_lt_cap bg herr).trans_le (min_le_left _ _)
  have := (lt_div_iff₀ (by positivity : 0 < 4 * 13 * (Settings.power bg.p : ℝ))).mp this
  linarith

lemma df_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < df bg err := by
  unfold df
  have := kappa_pos bg herr
  have := Cf_pos
  positivity
lemma Depth_eq (bg : Background) (err : ℝ) : Depth bg err = kappa bg err / 2 := by
  unfold Depth df
  have := Cf_pos.ne'
  field_simp
lemma df_le_kappa (bg : Background) {err : ℝ} (herr : 0 < err) :
    df bg err ≤ kappa bg err := by
  unfold df
  have hκ := (kappa_pos bg herr).le
  have hC : (1 : ℝ) ≤ 2 * Cf := by
    have := Cf_pos
    have : (10 : ℝ) ≤ Cf := le_max_right _ _
    linarith
  exact div_le_self hκ hC
lemma Depth_le_kappa (bg : Background) {err : ℝ} (herr : 0 < err) :
    Depth bg err ≤ kappa bg err := by
  rw [Depth_eq]
  have := kappa_pos bg herr
  linarith
lemma scale_depth (bg : Background) {err : ℝ} (herr : 0 < err) :
    2 * (Fpow + 1) * df bg err ≤ Depth bg err := by
  unfold df Depth
  have hC := Cf_pos
  have hκ := (kappa_pos bg herr).le
  have hscale : 2 * (Fpow + 1) ≤ Cf := Cf_scale.le
  have hrew : 2 * (Fpow + 1) * (kappa bg err / (2 * Cf)) =
      (Fpow + 1) * kappa bg err / Cf := by
    field_simp
  have hrew2 : Cf * (kappa bg err / (2 * Cf)) = kappa bg err / 2 := by
    field_simp
  change 2 * (Fpow + 1) * (kappa bg err / (2 * Cf)) ≤
    Cf * (kappa bg err / (2 * Cf))
  rw [hrew, hrew2]
  have : (Fpow + 1) * kappa bg err / Cf ≤ kappa bg err / 2 := by
    rw [div_le_iff₀ hC]
    have : 2 * (Fpow + 1) * kappa bg err ≤ Cf * kappa bg err :=
      mul_le_mul_of_nonneg_right hscale hκ
    linarith
  exact this

lemma dg_pos (bg : Background) {err : ℝ} (herr : 0 < err) : 0 < dg bg err := by
  have hdf := df_pos bg herr
  have he := eps_pos bg herr
  have hF : 0 < Fpow + 1 := by linarith [Fpow_ge]
  exact halfPos_pos (lt_min (by positivity) (by positivity))
lemma dg_df (bg : Background) {err : ℝ} (herr : 0 < err) :
    dg bg err < df bg err / 100 :=
  (halfPos_lt (by
    have hdf := df_pos bg herr
    have he := eps_pos bg herr
    have hF : 0 < Fpow + 1 := by linarith [Fpow_ge]
    exact lt_min (by positivity) (by positivity))).trans_le (min_le_left _ _)
lemma dg_eps (bg : Background) {err : ℝ} (herr : 0 < err) :
    2 * (Fpow + 1) * dg bg err < eps bg err / 4 := by
  have hF : 0 < Fpow + 1 := by linarith [Fpow_ge]
  have : dg bg err < eps bg err / (8 * (Fpow + 1)) :=
    (halfPos_lt (by
      have hdf := df_pos bg herr
      have he := eps_pos bg herr
      exact lt_min (by positivity) (by positivity))).trans_le (min_le_right _ _)
  have := (lt_div_iff₀ (by positivity : 0 < 8 * (Fpow + 1))).mp this
  linarith

/-- Default truncation constant. A later aggregate tail may raise this value;
the exponent parameters chosen before it do not depend on the raise. -/
def Cdagger : ℝ := 2
lemma Cdagger_ge : 2 ≤ Cdagger := le_rfl

/-- Word constant attached to a fixed truncation `CdaggerD ≥ 2`. -/
def C8of (bg : Background) (err CdaggerD : ℝ) : ℝ :=
  4 * (1 + blockBase stepK CdaggerD * refSecant (K0 bg err) bg) + 1

lemma C8of_pos (bg : Background) (err : ℝ) {CdaggerD : ℝ} :
    0 < C8of bg err CdaggerD := by
  unfold C8of
  have := blockBase_nn stepK_nn CdaggerD
  have := (refSecant_pos (K0 bg err) bg).le
  positivity

def C8 (bg : Background) (err : ℝ) : ℝ :=
  C8of bg err Cdagger

lemma C8_pos (bg : Background) (err : ℝ) : 0 < C8 bg err :=
  C8of_pos bg err

lemma visit_small (bg : Background) {err : ℝ} (herr : 0 < err) :
    visitPower (xi bg err) (Rcut bg) (Mstop bg) < eps bg err / 4 := by
  unfold visitPower xi
  have he := eps_pos bg herr
  have hden : 0 < 2000 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1) := by
    have := (Rcut_pos bg)
    positivity
  have hRM : ((2 * (Rcut bg) + Mstop bg : ℕ) : ℝ) ≤
      2 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1) := by
    push_cast
    have : (0 : ℝ) ≤ Mstop bg := Nat.cast_nonneg _
    have := (Rcut_pos bg)
    linarith
  have :
      6 * (eps bg err / (2000 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1))) *
        ((2 * (Rcut bg) + Mstop bg : ℕ) : ℝ) ≤
      6 * (eps bg err / (2000 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1))) *
        (2 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hRM (by positivity)
  have hsimp :
      6 * (eps bg err / (2000 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1))) *
        (2 * ((Rcut bg : ℝ) + (Mstop bg : ℝ) + 1)) =
      12 * eps bg err / 2000 := by
    field_simp
    ring
  have : 12 * eps bg err / 2000 < eps bg err / 4 := by
    have := eps_pos bg herr
    field_simp
    linarith
  linarith

lemma price_fits_num (bg : Background) {err : ℝ} (herr : 0 < err)
    (q : Settings) (hq : q.κ = kappa bg err) :
    priceFits q bg.p stepK (dg bg err) (xi bg err) (eps bg err)
      (Rcut bg) (Mstop bg) (kCyc bg) := by
  unfold priceFits
  have hv := visit_small bg herr
  have hm := kappa_mix bg herr
  have hd := dg_eps bg herr
  have : q.κ * (mixExponent bg.p (Rcut bg) (kCyc bg) : ℝ) =
      kappa bg err * (mixMax bg : ℝ) := by
    rw [hq]; rfl
  have hF : Focus.power stepK = Fpow := rfl
  rw [this, hF]
  have he := eps_pos bg herr
  linarith [hv, hm, hd]

def settings (bg : Background) (err : ℝ) (herr : 0 < err) (C₁ : ℝ) (hC : 0 < C₁) :
    Settings where
  test := testParams bg
  γ := gamma bg err
  C₁ := C₁
  κ := kappa bg err
  c := cf bg err
  df := df bg err
  D := Depth bg err
  hg := gamma_pos bg herr
  small := gamma_small bg herr
  cost := hC
  hk := kappa_pos bg herr
  hc := by
    have := kappa_cf bg herr
    linarith
  hf := df_pos bg herr
  shallow := df_le_kappa bg herr
  deep := Depth_le_kappa bg herr

lemma settings_fits (bg : Background) {err : ℝ} (herr : 0 < err)
    {C₁ : ℝ} (hC : 0 < C₁) :
    (settings bg err herr C₁ hC).Fits bg.p bg.pTube := by
  refine ⟨?_, ?_, ?_⟩
  · have := kappa_rho bg herr
    change 100 * kappa bg err < (testParams bg).rho / 12
    linarith
  · simpa [settings, test_chi] using kappa_chi bg herr
  · simpa [settings, testParams] using kappa_tube bg herr

lemma settings_diag_power (bg : Background) {err : ℝ} (herr : 0 < err)
    {C₁ : ℝ} (hC : 0 < C₁) :
    (settings bg err herr C₁ hC).κ * (bg.pDiag : ℝ) ≤ xi bg err / 8 := by
  have := kappa_diag bg herr
  change kappa bg err * (bg.pDiag : ℝ) ≤ xi bg err / 8
  linarith

end
end NewtonI.Physical


