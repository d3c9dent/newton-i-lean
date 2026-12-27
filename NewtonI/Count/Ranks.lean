import NewtonI.Parameters.Select
import NewtonI.Pins.Layer

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Count
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open Reduction NewtonI.Physical
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 2500
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → PhasePoint} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V} {err : ℝ}

variable (bg : Physical.Background)

lemma min_rank : 200 ≤ Kstar bg := by
  have p := (Kstar_large bg).2
  have z : 0 < (Kstar bg:ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide : 0 < 10) (Kstar_ge bg))
  rw [div_lt_iff₀ z] at p
  norm_num [alpha0,beta0,gamma0] at p
  exact_mod_cast (show (200:ℝ) ≤ Kstar bg by linarith)

lemma four_alpha : 4 * alpha bg < alpha0 := by
  have k := Kstar_ge bg
  have v : Kstar bg ≤ Rcut bg := by
    obtain ⟨u,_,w⟩ := coarse_range k
    unfold Rcut
    omega
  have p : 0 < (Kstar bg:ℝ) := Nat.cast_pos.mpr (by omega)
  have y := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr v) (alpha_pos bg).le
  apply lt_trans _ (Kstar_large bg).2
  rw [lt_div_iff₀ p]
  linarith only [y,alpha_R bg]

lemma small_alpha : alpha bg ≤ 1/100 := by
  have t := four_alpha bg
  norm_num [alpha0,beta0,gamma0] at t
  linarith

lemma small_nu : nu bg ≤ 1/100 := by
  have u := lam_small bg
  norm_num at u
  linarith only [nu_small bg,u]

lemma charge_gap (he : 0 < err) : 6*kappa bg err < xi bg err/2 := by
  have hp : 32 ≤ bg.pDiag := by
    unfold Physical.Background.pDiag Binary.responsePower Transfer.exponent
    omega
  have g : (32:ℝ) ≤ bg.pDiag := by exact_mod_cast hp
  nlinarith [kappa_diag bg he,kappa_pos bg he]

lemma small_kappa (he : 0 < err) : kappa bg err ≤ 1/100 := by
  linarith [kappa_cf bg he,cf_small bg he,eps_small bg he]

theorem rank_scales (he : 0 < err) :
    40 ≤ rStar * d0 ∧ 10^4 * (Kh bg : ℝ) / d0 < (Kstar bg : ℝ) ∧
    4 / (Kstar bg : ℝ) < alpha0 ∧
    (Gcut bg : ℝ) * (zeta bg + 24 * lam bg + 13 * nu bg) < d0/100 ∧
    4 * alpha bg < alpha0 ∧ deltaStar bg < (testParams bg).a/100 ∧
    0 < dRank bg err ∧ dRank bg err < deltaStar bg := by
  refine ⟨by norm_num [rStar,d0],(Kstar_large bg).1,(Kstar_large bg).2,
    ?_,four_alpha bg,by rw [test_a]; exact deltaStar_small bg,dRank_pos bg he,
    (dRank_lt_tree bg he).trans (dTree_lt_star bg he)⟩
  have h : zeta bg + 24 * lam bg + 13 * nu bg ≤ 2 * (zeta bg + 24 * lam bg) := by
    unfold zeta
    linarith [nu_small bg,lam_pos bg]
  linarith only [mul_le_mul_of_nonneg_left h (Gcut_pos bg).le,lam_coarse bg]

end
end NewtonI.Count

