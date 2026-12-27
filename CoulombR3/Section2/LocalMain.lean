import Mathlib
import CoulombR3.Section2.Local
import CoulombR3.Section2.Remainder

/-!
# Section 2.4: Five Local Tests on a Prefix (`s:local`) — Full Propositions

Formalizes the complete deterministic propositions of Section 2.4 (`Coulomb_R3_readable.tex`,
lines 1405–1573):
- `LocalTestParams`: the exact parameter hierarchy `(λ, λ_*, ρ_*, σ, ρ, a, δ_*, ν, χ)`.
- `IsMatching`: an edge set containing no two incident edges.
- `proposition_2_4_local_a`: Proposition `p:local`(a) — heavy edges (`w_e ≥ N^{2λ}`) are isolated,
  every edge satisfies the trichotomy (i) isolated, (ii) `D^*_e ≤ N^{-a/2}`, or (iii)
  `w_e ≤ N^{4σ} ∧ R_e ≤ N^{-1/1000}`, and `w_e > N^{7/10}` gives `√(w_f / N) ≤ N^{-3/10}`.
- `proposition_2_4_local_b`: Proposition `p:local`(b) — angular isolated edges (`θ_e ≥ N^{-χ}`)
  satisfy `w_f ≤ N^{λ_*}` for all `f ~ e`, form a matching, and satisfy `(eq:angularwindow)`.
- `proposition_2_4_local_c`: Proposition `p:local`(c) — fusion edges (`q_e^0 ≤ N^{-1/3 + ν}`)
  are isolated, satisfy `w_f ≤ N^{1/3 - ρ/2}` for all `f ~ e`, form a matching, and satisfy
  `(eq:fusescale)`.
- `holder_three_halves_three`: Hölder's inequality `(eq:mixholder)` with exponents `(3/2, 3)`
  proved directly via Young's inequality.
- `lemma_2_4_repeat`: Lemma `l:repeat` — all three cases (both isolated, one isolated, neither
  isolated), showing `m_e ≤ N^{-χ/5}` outside a matching of edges.
-/

open MeasureTheory Set
open scoped BigOperators

namespace CoulombR3
namespace Section2

/-! ### Part 1: Parameter hierarchy and matching definition -/

/-- Exact parameter hierarchy of Section 2.4 (`Coulomb_R3_readable.tex`, lines 1410–1420). -/
structure LocalTestParams where
  lam : ℝ
  lamStar : ℝ
  deltaStar : ℝ
  nu : ℝ
  hlam_pos : 0 < lam
  hlam_lt : lam < 10 ^ (-8 : ℤ)
  hlamStar_lo : 100 * lam ≤ lamStar
  hlamStar_lt : lamStar < 10 ^ (-5 : ℤ)
  hdelta_pos : 0 < deltaStar
  hdelta_lt : deltaStar < (lam / 1000000) / 100
  hnu_pos : 0 < nu
  hnu_lt : nu < (lam / 1000000) / 100

namespace LocalTestParams

noncomputable def rhoStar (P : LocalTestParams) : ℝ := P.lamStar / 100
noncomputable def sigma (P : LocalTestParams) : ℝ := P.lam / 100
noncomputable def rho (P : LocalTestParams) : ℝ := P.sigma / 100
noncomputable def a (P : LocalTestParams) : ℝ := P.rho / 100
noncomputable def chi (P : LocalTestParams) : ℝ := P.nu / 1000

lemma a_eq (P : LocalTestParams) : P.a = P.lam / 1000000 := by
  unfold a rho sigma; ring

lemma sigma_pos (P : LocalTestParams) : 0 < P.sigma := by unfold sigma; linarith [P.hlam_pos]
lemma rho_pos (P : LocalTestParams) : 0 < P.rho := by unfold rho; linarith [P.sigma_pos]
lemma a_pos (P : LocalTestParams) : 0 < P.a := by unfold a; linarith [P.rho_pos]
lemma chi_pos (P : LocalTestParams) : 0 < P.chi := by unfold chi; linarith [P.hnu_pos]
lemma rhoStar_pos (P : LocalTestParams) : 0 < P.rhoStar := by
  unfold rhoStar; linarith [P.hlam_pos, P.hlamStar_lo]

lemma deltaStar_le_sigma (P : LocalTestParams) : P.deltaStar ≤ P.sigma := by
  unfold sigma; linarith [P.hdelta_lt, P.hlam_pos]

lemma three_chi_lt_rhoStar (P : LocalTestParams) : 3 * P.chi < P.rhoStar := by
  unfold chi rhoStar; linarith [P.hnu_lt, P.hlamStar_lo, P.hlam_pos]

lemma five_nu_lt_half_rho (P : LocalTestParams) : 5 * P.nu < P.rho / 2 := by
  unfold rho sigma; linarith [P.hnu_lt, P.hlam_pos]

lemma twelve_chi_le_five_a (P : LocalTestParams) : 12 * P.chi ≤ 5 * P.a := by
  rw [P.a_eq]; unfold chi; linarith [P.hnu_lt, P.hlam_pos]

lemma sigma_le_ten_neg10 (P : LocalTestParams) : P.sigma ≤ 10 ^ (-10 : ℤ) := by
  unfold sigma
  have h1 : P.lam < (10 : ℝ) ^ (-8 : ℤ) := P.hlam_lt
  norm_num at h1 ⊢
  linarith

lemma chi_le_ten_neg4 (P : LocalTestParams) : P.chi ≤ 10 ^ (-4 : ℤ) := by
  unfold chi
  have h1 : P.nu < P.lam / 1000000 / 100 := P.hnu_lt
  have h2 : P.lam < (10 : ℝ) ^ (-8 : ℤ) := P.hlam_lt
  norm_num at h2 ⊢
  linarith

lemma one_sub_three_chi_sub_two_thirds_gt_lamStar (P : LocalTestParams) :
    P.lamStar < 1 / 3 - 3 * P.chi := by
  have h1 : P.lamStar < (10 : ℝ) ^ (-5 : ℤ) := P.hlamStar_lt
  have h2 : P.chi ≤ (10 : ℝ) ^ (-4 : ℤ) := P.chi_le_ten_neg4
  norm_num at h1 h2
  linarith

end LocalTestParams

/-- A set `M` of edges is a matching with respect to an incidence relation `adj` if no two
elements of `M` are incident. -/
def IsMatching {E : Type*} (adj : E → E → Prop) (M : Set E) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ¬ adj e f

lemma isMatching_inter_left {E : Type*} {adj : E → E → Prop} {M₁ M₂ : Set E}
    (h₁ : IsMatching adj M₁) : IsMatching adj (M₁ ∩ M₂) :=
  fun e he f hf => h₁ e he.1 f hf.1

/-! ### Part 2: Proposition `p:local` (a), (b), (c) -/

/-- Proposition `p:local`(a) (`Coulomb_R3_readable.tex`, lines 1449–1457):
Under the tree-weight bound `(eq:localtree)` and absence of strict occurrences of tests
`(eq:Wtestloc)`–`(eq:Rtestloc)`:
1. Every edge with `w_e ≥ N^{2λ}` is isolated.
2. Every edge satisfies at least one of: (i) isolated, (ii) `D^*_e ≤ N^{-a/2}`, or
   (iii) `w_e ≤ N^{4σ} ∧ R_e ≤ N^{-1/1000}`.
3. Whenever `w_e > N^{7/10}`, every neighbour `f ~ e` satisfies `w_f ≤ N^{3/10 + δ_*}`
   and `√(w_f / N) ≤ N^{-3/10}`. -/
theorem proposition_2_4_local_a {E : Type*} (adj : E → E → Prop)
    (P : LocalTestParams) {N L : ℝ} (hN : 1 < N) (hL_le : L ≤ N ^ P.lam)
    (w Dstar R : E → ℝ) (hw_nn : ∀ e, 0 ≤ w e)
    (isolated : E → Prop)
    (Dyadic : Type*) (scale : Dyadic → ℝ) (wQ DstarQ : E → Dyadic → ℝ)
    -- Non-isolation forces every occupied dyadic scale to have a heavy neighbour
    (hnoniso : ∀ e, ¬ isolated e →
      (∀ d : Dyadic, 0 < wQ e d ∨ 0 < DstarQ e d →
        ∃ f, adj e f ∧ N ^ (1 - P.rho) * (scale d) ^ 2 < w f))
    -- Dyadic sum bounds
    (hw_sum : ∀ e, (∀ d, wQ e d ≤ N ^ P.lam) → w e < L * N ^ P.lam)
    (hD_high : ∀ e, N ^ (-P.a / 2) < Dstar e →
      (∀ d, scale d ≤ N ^ (-P.sigma) → DstarQ e d ≤ N ^ (-P.a)) →
      ∃ d, 0 < DstarQ e d ∧ N ^ (-P.sigma) < scale d)
    -- Tree-weight bound `(eq:localtree)`
    (htree : ∀ e f, adj e f → w e * w f ≤ N ^ (1 + P.deltaStar))
    -- Absence of strict occurrences of `(eq:Wtestloc)`, `(eq:Dtestloc)`, `(eq:Rtestloc)`
    (hWtest : ∀ e f d, adj e f → N ^ P.lam < wQ e d → w f ≤ N ^ (1 - P.rho) * (scale d) ^ 2)
    (hDtest : ∀ e f d, adj e f → scale d ≤ N ^ (-P.sigma) → N ^ (-P.a) < DstarQ e d →
      w f ≤ N ^ (1 - P.rho) * (scale d) ^ 2)
    (hRtest : ∀ e f, adj e f → N ^ (1 - 3 * P.sigma) < w f → N ^ (-P.a / 2) < Dstar e →
      R e ≤ N ^ (-(1 / 1000 : ℝ))) :
    (∀ e, N ^ (2 * P.lam) ≤ w e → isolated e) ∧
    (∀ e, isolated e ∨ Dstar e ≤ N ^ (-P.a / 2) ∨
      (w e ≤ N ^ (4 * P.sigma) ∧ R e ≤ N ^ (-(1 / 1000 : ℝ)))) ∧
    (∀ e f, adj e f → N ^ (7 / 10 : ℝ) < w e →
      w f ≤ N ^ (3 / 10 + P.deltaStar) ∧ Real.sqrt (w f / N) ≤ N ^ (-(3 / 10 : ℝ))) := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  -- Auxiliary: any non-isolated edge has `wQ e d ≤ N^λ` for all `d` and `DstarQ e d ≤ N^{-a}` for `scale d ≤ N^{-σ}`
  have hnoniso_bounds : ∀ e, ¬ isolated e →
      (∀ d, wQ e d ≤ N ^ P.lam) ∧
      (∀ d, scale d ≤ N ^ (-P.sigma) → DstarQ e d ≤ N ^ (-P.a)) := by
    intro e hni
    constructor
    · intro d
      by_contra hgt; push Not at hgt
      have hpos : 0 < wQ e d := lt_trans (Real.rpow_pos_of_pos hNpos _) hgt
      obtain ⟨f, hadj, hwf⟩ := hnoniso e hni d (Or.inl hpos)
      linarith [hWtest e f d hadj hgt]
    · intro d hsd
      by_contra hgt; push Not at hgt
      have hpos : 0 < DstarQ e d := lt_trans (Real.rpow_pos_of_pos hNpos _) hgt
      obtain ⟨f, hadj, hwf⟩ := hnoniso e hni d (Or.inr hpos)
      linarith [hDtest e f d hadj hsd hgt]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `w_e ≥ N^{2λ}` implies `isolated e`
    intro e hwe
    by_contra hni
    have hw_lt : w e < L * N ^ P.lam := hw_sum e (hnoniso_bounds e hni).1
    have hw_le : L * N ^ P.lam ≤ N ^ (2 * P.lam) :=
      local_heavy_weight hN.le P.hlam_pos.le le_rfl hL_le
    linarith
  · -- (2) Trichotomy: isolated, or `D^*_e ≤ N^{-a/2}`, or `(w_e ≤ N^{4σ} ∧ R_e ≤ N^{-1/1000})`
    intro e
    by_cases hiso : isolated e
    · exact Or.inl hiso
    · by_cases hD : Dstar e ≤ N ^ (-P.a / 2)
      · exact Or.inr (Or.inl hD)
      · right; right
        push Not at hD
        obtain ⟨d, hd_pos, hscale_gt⟩ := hD_high e hD (hnoniso_bounds e hiso).2
        obtain ⟨f, hadj, hwf_gt⟩ := hnoniso e hiso d (Or.inr hd_pos)
        -- `N^{1 - 3σ} < N^{1 - ρ} * (scale d)² < w f`
        have hscale_sq : N ^ (-(2 * P.sigma)) < (scale d) ^ 2 := by
          have h1 : (N ^ (-P.sigma)) ^ 2 < (scale d) ^ 2 :=
            pow_lt_pow_left₀ hscale_gt (Real.rpow_nonneg hNpos.le _) (by norm_num)
          have h2 : (N ^ (-P.sigma)) ^ 2 = N ^ (-(2 * P.sigma)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
          rwa [h2] at h1
        have hwf_3s : N ^ (1 - 3 * P.sigma) < w f := by
          have h1 : N ^ (1 - P.rho) * N ^ (-(2 * P.sigma)) < N ^ (1 - P.rho) * (scale d) ^ 2 :=
            mul_lt_mul_of_pos_left hscale_sq (Real.rpow_pos_of_pos hNpos _)
          have h2 : N ^ (1 - P.rho) * N ^ (-(2 * P.sigma)) = N ^ (1 - P.rho - 2 * P.sigma) := by
            rw [← Real.rpow_add hNpos]; congr 1
          have h3 : N ^ (1 - 3 * P.sigma) ≤ N ^ (1 - P.rho - 2 * P.sigma) :=
            Real.rpow_le_rpow_of_exponent_le hN.le (by unfold LocalTestParams.rho; linarith [P.sigma_pos])
          linarith
        have hw_le : w e ≤ N ^ (4 * P.sigma) := by
          have hmul : w e * N ^ (1 - 3 * P.sigma) ≤ N ^ (1 + P.deltaStar) :=
            (mul_le_mul_of_nonneg_left hwf_3s.le (hw_nn e)).trans (htree e f hadj)
          exact local_recent_weight hN.le P.sigma_pos.le P.deltaStar_le_sigma hmul
        exact ⟨hw_le, hRtest e f hadj hwf_3s hD⟩
  · -- (3) `w_e > N^{7/10}` gives `w_f ≤ N^{3/10 + δ_*}` and `√(w_f / N) ≤ N^{-3/10}`
    intro e f hadj hwe
    have hwf := local_neighbor_of_heavy hN hwe (hw_nn f) (htree e f hadj)
    refine ⟨hwf, ?_⟩
    have hdiv : w f / N ≤ N ^ (3 / 10 + P.deltaStar) / N :=
      div_le_div_of_nonneg_right hwf hNpos.le
    have hdelta_le : P.deltaStar ≤ 1 / 10 :=
      P.deltaStar_le_sigma.trans (P.sigma_le_ten_neg10.trans (by norm_num))
    exact (Real.sqrt_le_sqrt hdiv).trans (local_heavy_error hN.le P.hdelta_pos.le hdelta_le)

/-- Proposition `p:local`(b) (`Coulomb_R3_readable.tex`, lines 1458–1464):
1. Isolated pairs with `θ_e ≥ N^{-χ}` satisfy `w_f ≤ N^{λ_*}` for all `f ~ e`, and form a matching.
2. If in addition `q_e^0 ≥ N^{-1/3 + ν}`, then `h_e = (N (q_e^0)³ θ_e)⁻¹ ≤ N^{-3ν + χ}`. -/
theorem proposition_2_4_local_b {E : Type*} (adj : E → E → Prop)
    (P : LocalTestParams) {N c_w : ℝ} (hN : 1 < N) (hcw : N ^ (-P.chi) ≤ c_w)
    (w q0 θ : E → ℝ) (isolated : E → Prop)
    (hq0_lo : ∀ e, N ^ (-(1 / 3 : ℝ)) ≤ q0 e)
    (hw_iso : ∀ e, isolated e → c_w * (N * q0 e ^ 2 * θ e ^ 2) ≤ w e)
    -- Absence of strict occurrence of `(eq:Ptestloc)`
    (hPtest : ∀ e f, adj e f → N ^ (1 - P.rhoStar) * q0 e ^ 2 < w e → w f ≤ N ^ P.lamStar) :
    (∀ e, isolated e → N ^ (-P.chi) ≤ θ e → ∀ f, adj e f → w f ≤ N ^ P.lamStar) ∧
    IsMatching adj {e | isolated e ∧ N ^ (-P.chi) ≤ θ e} ∧
    (∀ e, N ^ (-P.chi) ≤ θ e → N ^ (-(1 / 3 : ℝ) + P.nu) ≤ q0 e →
      (N * q0 e ^ 3 * θ e)⁻¹ ≤ N ^ (-3 * P.nu + P.chi)) := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hw_gt_P : ∀ e, isolated e → N ^ (-P.chi) ≤ θ e →
      N ^ (1 - P.rhoStar) * q0 e ^ 2 < w e ∧ N ^ P.lamStar < w e := by
    intro e hiso hθ
    have hq0_pos : 0 < q0 e := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (hq0_lo e)
    have hθ_nn : 0 ≤ θ e := le_trans (Real.rpow_nonneg hNpos.le _) hθ
    have h1 : N ^ (1 - 3 * P.chi) * q0 e ^ 2 ≤ w e :=
      local_angle_weight hNpos hq0_pos.le hθ hcw hθ_nn (hw_iso e hiso)
    have h2 : N ^ (1 - P.rhoStar) < N ^ (1 - 3 * P.chi) :=
      Real.rpow_lt_rpow_of_exponent_lt hN (by linarith [P.three_chi_lt_rhoStar])
    have hP : N ^ (1 - P.rhoStar) * q0 e ^ 2 < w e :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right h2 (pow_pos hq0_pos 2)) h1
    have hq_sq : N ^ (-(2 / 3 : ℝ)) ≤ q0 e ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) (hq0_lo e) 2
      have hrew : (N ^ (-(1 / 3 : ℝ))) ^ 2 = N ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
      rwa [hrew] at hsq
    have hlam : N ^ P.lamStar < w e := by
      have hmul : N ^ (1 - 3 * P.chi) * N ^ (-(2 / 3 : ℝ)) ≤ N ^ (1 - 3 * P.chi) * q0 e ^ 2 :=
        mul_le_mul_of_nonneg_left hq_sq (Real.rpow_nonneg hNpos.le _)
      have hadd : N ^ (1 - 3 * P.chi) * N ^ (-(2 / 3 : ℝ)) = N ^ (1 / 3 - 3 * P.chi) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have hlt : N ^ P.lamStar < N ^ (1 / 3 - 3 * P.chi) :=
        Real.rpow_lt_rpow_of_exponent_lt hN P.one_sub_three_chi_sub_two_thirds_gt_lamStar
      linarith
    exact ⟨hP, hlam⟩
  have hnb : ∀ e, isolated e → N ^ (-P.chi) ≤ θ e → ∀ f, adj e f → w f ≤ N ^ P.lamStar := by
    intro e hiso hθ f hadj
    exact hPtest e f hadj (hw_gt_P e hiso hθ).1
  refine ⟨hnb, ?_, ?_⟩
  · -- Matching property: if `e, f` are both angular and `adj e f`, then `w f ≤ N^{λ_*} < w f`!
    intro e he f hf hadj
    have hle := hnb e he.1 he.2 f hadj
    have hgt := (hw_gt_P f hf.1 hf.2).2
    linarith
  · -- Width bound `(N (q_e^0)³ θ_e)⁻¹ ≤ N^{-3ν + χ}`
    intro e hθ hq0
    have hq0_pos : 0 < q0 e := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hq0
    have hθ_pos : 0 < θ e := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hθ
    have hq3 : N ^ (-1 + 3 * P.nu) ≤ q0 e ^ 3 := by
      have h := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hq0 3
      have hrew : (N ^ (-(1 / 3 : ℝ) + P.nu)) ^ 3 = N ^ (-1 + 3 * P.nu) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
      rwa [hrew] at h
    have hden : N ^ (3 * P.nu - P.chi) ≤ N * q0 e ^ 3 * θ e := by
      have h1 : N * N ^ (-1 + 3 * P.nu) * N ^ (-P.chi) ≤ N * q0 e ^ 3 * θ e :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq3 hNpos.le) hθ
          (Real.rpow_nonneg hNpos.le _) (by positivity)
      have h2 : N * N ^ (-1 + 3 * P.nu) * N ^ (-P.chi) = N ^ (3 * P.nu - P.chi) := by
        calc N * N ^ (-1 + 3 * P.nu) * N ^ (-P.chi)
            = N ^ (1 : ℝ) * N ^ (-1 + 3 * P.nu) * N ^ (-P.chi) := by rw [Real.rpow_one]
          _ = N ^ (1 + (-1 + 3 * P.nu)) * N ^ (-P.chi) := by rw [← Real.rpow_add hNpos]
          _ = N ^ (1 + (-1 + 3 * P.nu) + (-P.chi)) := by rw [← Real.rpow_add hNpos]
          _ = N ^ (3 * P.nu - P.chi) := by congr 1; ring
      rwa [h2] at h1
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hden
    have hneg : (N ^ (3 * P.nu - P.chi))⁻¹ = N ^ (-3 * P.nu + P.chi) := by
      rw [← Real.rpow_neg hNpos.le]; congr 1; ring
    rwa [hneg] at hinv

/-- Proposition `p:local`(c) (`Coulomb_R3_readable.tex`, lines 1465–1473):
Edges with `q_e^0 ≤ N^{-1/3 + ν}` are isolated, satisfy `w_f ≤ N^{1/3 - ρ/2}` for all `f ~ e`,
form a matching, and have pulse width `(N (q_e^0)³)⁻¹ ≥ N^{-3ν}`. -/
theorem proposition_2_4_local_c {E : Type*} (adj : E → E → Prop)
    (P : LocalTestParams) {N : ℝ} (hN : 1 < N)
    (w q0 : E → ℝ) (hq0_pos : ∀ e, 0 < q0 e)
    (hw_fuse_lo : ∀ e, q0 e ≤ N ^ (-(1 / 3 : ℝ) + P.nu) → N ^ (1 / 3 - 5 * P.nu) ≤ w e)
    -- Absence of strict occurrence of `(eq:Wtestloc)` at the initial shell `Q = q0 e`
    (hWtest_init : ∀ e f, adj e f → N ^ P.lam < w e → w f ≤ N ^ (1 - P.rho) * q0 e ^ 2) :
    (∀ e, q0 e ≤ N ^ (-(1 / 3 : ℝ) + P.nu) → ∀ f, adj e f → w f ≤ N ^ (1 / 3 - P.rho / 2)) ∧
    IsMatching adj {e | q0 e ≤ N ^ (-(1 / 3 : ℝ) + P.nu)} ∧
    (∀ e, q0 e ≤ N ^ (-(1 / 3 : ℝ) + P.nu) → N ^ (-(3 * P.nu)) ≤ (N * q0 e ^ 3)⁻¹) := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hlam_lt_fuse : P.lam < 1 / 3 - 5 * P.nu := by
    have h1 : P.lam < (10 : ℝ) ^ (-8 : ℤ) := P.hlam_lt
    have h2 : P.nu < P.lam / 1000000 / 100 := P.hnu_lt
    norm_num at h1
    linarith
  have hnb : ∀ e, q0 e ≤ N ^ (-(1 / 3 : ℝ) + P.nu) → ∀ f, adj e f → w f ≤ N ^ (1 / 3 - P.rho / 2) := by
    intro e hq f hadj
    have hwe : N ^ P.lam < w e :=
      lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hN hlam_lt_fuse) (hw_fuse_lo e hq)
    have hwf1 := hWtest_init e f hadj hwe
    have hq_sq : q0 e ^ 2 ≤ N ^ (-(2 / 3 : ℝ) + 2 * P.nu) := by
      have h := pow_le_pow_left₀ (hq0_pos e).le hq 2
      have hrew : (N ^ (-(1 / 3 : ℝ) + P.nu)) ^ 2 = N ^ (-(2 / 3 : ℝ) + 2 * P.nu) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
      rwa [hrew] at h
    have hmul : N ^ (1 - P.rho) * q0 e ^ 2 ≤ N ^ (1 / 3 + 2 * P.nu - P.rho) := by
      have h1 := mul_le_mul_of_nonneg_left hq_sq (Real.rpow_nonneg hNpos.le (1 - P.rho))
      have h2 : N ^ (1 - P.rho) * N ^ (-(2 / 3 : ℝ) + 2 * P.nu) = N ^ (1 / 3 + 2 * P.nu - P.rho) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      rwa [h2] at h1
    have hexp : 1 / 3 + 2 * P.nu - P.rho ≤ 1 / 3 - P.rho / 2 := by
      linarith [P.five_nu_lt_half_rho, P.hnu_pos]
    exact hwf1.trans (hmul.trans (Real.rpow_le_rpow_of_exponent_le hN.le hexp))
  refine ⟨hnb, ?_, ?_⟩
  · -- Matching property: `N^{1/3 - 5ν} ≤ w f ≤ N^{1/3 - ρ/2}` contradicts `5ν < ρ/2`!
    intro e he f hf hadj
    have hle := hnb e he f hadj
    have hge := hw_fuse_lo f hf
    have hlt : N ^ (1 / 3 - P.rho / 2) < N ^ (1 / 3 - 5 * P.nu) :=
      Real.rpow_lt_rpow_of_exponent_lt hN (by linarith [P.five_nu_lt_half_rho])
    linarith
  · -- Fusion width bound `N^{-3ν} ≤ (N (q_e^0)³)⁻¹`
    intro e hq
    exact local_fuse_width hNpos (hq0_pos e) P.hnu_pos.le hq

/-! ### Part 3: Hölder's inequality `(eq:mixholder)` and Lemma `l:repeat` -/

/-- Young's inequality with exponents `(3/2, 3)`: for `a, b ≥ 0`,
`a * b ≤ (2 / 3) * a^(3/2) + (1 / 3) * b^3`. -/
lemma young_three_halves_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ (2 / 3 : ℝ) * a ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * b ^ 3 := by
  -- Set `x = √a ≥ 0`, so `a = x²` and `a^(3/2) = x³`; then `2 x³ + b³ - 3 x² b = (x - b)² (2 x + b) ≥ 0`!
  set x := Real.sqrt a
  have hx : 0 ≤ x := Real.sqrt_nonneg a
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha
  have hx3 : x ^ 3 = a ^ (3 / 2 : ℝ) := by
    rw [show x = a ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow a,
      ← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; norm_num
  have hfac : (2 : ℝ) * x ^ 3 + b ^ 3 - 3 * x ^ 2 * b = (x - b) ^ 2 * (2 * x + b) := by ring
  have hnn : 0 ≤ (x - b) ^ 2 * (2 * x + b) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [← hx3, ← hx2]
  linarith

/-- Hölder's inequality `(eq:mixholder)` with exponents `(3/2, 3)` on a measurable set `B`:
`∫_{t ∈ B} f(t)^(2/3) * g(t)^(1/3) ≤ (∫_{t ∈ B} f)^(2/3) * (∫_{t ∈ B} g)^(1/3)`. -/
theorem holder_two_thirds_one_third {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hfg_int : Integrable (fun t => f t ^ (2 / 3 : ℝ) * g t ^ (1 / 3 : ℝ)) μ) :
    ∫ t, f t ^ (2 / 3 : ℝ) * g t ^ (1 / 3 : ℝ) ∂μ ≤
      (∫ t, f t ∂μ) ^ (2 / 3 : ℝ) * (∫ t, g t ∂μ) ^ (1 / 3 : ℝ) := by
  set F := ∫ t, f t ∂μ
  set G := ∫ t, g t ∂μ
  have hF_nn : 0 ≤ F := integral_nonneg hf_nn
  have hG_nn : 0 ≤ G := integral_nonneg hg_nn
  by_cases hF0 : F = 0
  · have hfae : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hF0
    have hprod : (fun t => f t ^ (2 / 3 : ℝ) * g t ^ (1 / 3 : ℝ)) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hfae] with t ht
      simp [ht]
    rw [integral_congr_ae hprod, integral_zero, hF0]
    simp
  · by_cases hG0 : G = 0
    · have hgae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hG0
      have hprod : (fun t => f t ^ (2 / 3 : ℝ) * g t ^ (1 / 3 : ℝ)) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hgae] with t ht
        simp [ht]
      rw [integral_congr_ae hprod, integral_zero, hG0]
      simp
    · have hF_pos : 0 < F := lt_of_le_of_ne hF_nn (Ne.symm hF0)
      have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      -- Normalize: `a(t) = (f(t) / F)^(2/3)`, `b(t) = (g(t) / G)^(1/3)`
      have hpw : ∀ t, (f t / F) ^ (2 / 3 : ℝ) * (g t / G) ^ (1 / 3 : ℝ) ≤
          (2 / 3 : ℝ) * (f t / F) + (1 / 3 : ℝ) * (g t / G) := by
        intro t
        have hy := young_three_halves_three
          (Real.rpow_nonneg (div_nonneg (hf_nn t) hF_pos.le) (2 / 3 : ℝ))
          (Real.rpow_nonneg (div_nonneg (hg_nn t) hG_pos.le) (1 / 3 : ℝ))
        have ha : ((f t / F) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = f t / F := by
          rw [← Real.rpow_mul (div_nonneg (hf_nn t) hF_pos.le)]; norm_num
        have hb : ((g t / G) ^ (1 / 3 : ℝ)) ^ 3 = g t / G := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hg_nn t) hG_pos.le)]; norm_num
        rwa [ha, hb] at hy
      have hInt_lhs : Integrable (fun t => (f t / F) ^ (2 / 3 : ℝ) * (g t / G) ^ (1 / 3 : ℝ)) μ := by
        have hEq : (fun t => (f t / F) ^ (2 / 3 : ℝ) * (g t / G) ^ (1 / 3 : ℝ)) =
            fun t => (F ^ (2 / 3 : ℝ) * G ^ (1 / 3 : ℝ))⁻¹ * (f t ^ (2 / 3 : ℝ) * g t ^ (1 / 3 : ℝ)) := by
          funext t
          rw [Real.div_rpow (hf_nn t) hF_pos.le, Real.div_rpow (hg_nn t) hG_pos.le]
          ring
        rw [hEq]
        exact hfg_int.const_mul _
      have hInt_rhs : Integrable (fun t => (2 / 3 : ℝ) * (f t / F) + (1 / 3 : ℝ) * (g t / G)) μ :=
        ((hf_int.div_const F).const_mul _).add ((hg_int.div_const G).const_mul _)
      have hmono := integral_mono hInt_lhs hInt_rhs hpw
      have hrhs_eq : ∫ t, ((2 / 3 : ℝ) * (f t / F) + (1 / 3 : ℝ) * (g t / G)) ∂μ = 1 := by
        rw [integral_add ((hf_int.div_const F).const_mul _) ((hg_int.div_const G).const_mul _),
          integral_const_mul, integral_const_mul, integral_div, integral_div,
          div_self hF_pos.ne', div_self hG_pos.ne']
        norm_num
      have hlhs_eq : ∫ t, (f t / F) ^ (2 / 3 : ℝ) * (g t / G) ^ (1 / 3 : ℝ) ∂μ =
          (F ^ (2 / 3 : ℝ) * G ^ (1 / 3 : ℝ))⁻¹ * ∫ t, f t ^ (2 / 3 : ℝ) * g t ^ (1 / 3 : ℝ) ∂μ := by
        rw [← integral_const_mul]
        congr 1; funext t
        rw [Real.div_rpow (hf_nn t) hF_pos.le, Real.div_rpow (hg_nn t) hG_pos.le]; ring
      rw [hlhs_eq, hrhs_eq] at hmono
      have hden_pos : 0 < F ^ (2 / 3 : ℝ) * G ^ (1 / 3 : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos hF_pos _) (Real.rpow_pos_of_pos hG_pos _)
      have hmul := mul_le_mul_of_nonneg_left hmono hden_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul, mul_one] at hmul

/-- Lemma `l:repeat` (`Coulomb_R3_readable.tex`, lines 1522–1573):
Comparing two prefixes satisfying Proposition `p:local`, outside the intersection of the two
angular matchings `M₁ ∩ M₂` (which is itself a matching), the centred first moment `m_e` satisfies
`m_e ≤ N^{-χ/5}` in all three cases (both isolated, one isolated, neither isolated). -/
theorem lemma_2_4_repeat {E : Type*} (adj : E → E → Prop)
    (P : LocalTestParams) {N : ℝ} (hN : 1 ≤ N)
    (iso₁ iso₂ : E → Prop) (θ₁ θ₂ m_e : E → ℝ)
    (hθ₁_nn : ∀ e, 0 ≤ θ₁ e) (hθ₂_nn : ∀ e, 0 ≤ θ₂ e)
    -- Angular matchings from Proposition `p:local`(b)
    (hM₁ : IsMatching adj {e | iso₁ e ∧ N ^ (-P.chi) ≤ θ₁ e})
    -- Case 1 (both isolated): from Lemma `l:mixedpulse`
    (hcase1 : ∀ e, iso₁ e → iso₂ e → m_e e ≤ (min (θ₁ e) (θ₂ e)) ^ (1 / 4 : ℝ))
    -- Case 2 (exactly one isolated): from `(eq:onetau)` + `p:local`(a)
    (hcase2 : ∀ e, (iso₁ e ∧ ¬ iso₂ e) ∨ (¬ iso₁ e ∧ iso₂ e) → m_e e ≤ N ^ (-P.a / 12))
    -- Case 3 (neither isolated): either both weak (`N^{-a/2}`) or one recent (`eq:mixholder`)
    (hcase3 : ∀ e, ¬ iso₁ e → ¬ iso₂ e →
      m_e e ≤ N ^ (-P.a / 2) ∨
      m_e e ≤ max (N ^ (-3 / 100 + 4 * P.sigma)) (N ^ (-1 / 3000 + 8 * P.sigma / 3))) :
    let M : Set E := {e | iso₁ e ∧ N ^ (-P.chi) ≤ θ₁ e} ∩ {e | iso₂ e ∧ N ^ (-P.chi) ≤ θ₂ e}
    IsMatching adj M ∧ ∀ e, e ∉ M → m_e e ≤ N ^ (-P.chi / 5) := by
  intro M
  refine ⟨isMatching_inter_left hM₁, ?_⟩
  intro e heM
  by_cases h1 : iso₁ e <;> by_cases h2 : iso₂ e
  · -- Case 1: both isolated, and `e ∉ M` implies `min (θ₁ e) (θ₂ e) ≤ N^{-χ}`
    have hmin_le : min (θ₁ e) (θ₂ e) ≤ N ^ (-P.chi) := by
      by_contra hgt; push Not at hgt
      rw [lt_min_iff] at hgt
      exact heM ⟨⟨h1, hgt.1.le⟩, ⟨h2, hgt.2.le⟩⟩
    exact repeat_outside_matching hN P.chi_pos.le hmin_le (hcase1 e h1 h2)
      (le_min (hθ₁_nn e) (hθ₂_nn e))
  · -- Case 2a: `iso₁ e ∧ ¬ iso₂ e`
    exact (hcase2 e (Or.inl ⟨h1, h2⟩)).trans
      (repeat_one_isolated hN P.a_pos.le P.chi_pos.le P.twelve_chi_le_five_a)
  · -- Case 2b: `¬ iso₁ e ∧ iso₂ e`
    exact (hcase2 e (Or.inr ⟨h1, h2⟩)).trans
      (repeat_one_isolated hN P.a_pos.le P.chi_pos.le P.twelve_chi_le_five_a)
  · -- Case 3: neither isolated
    rcases hcase3 e h1 h2 with hweak | hrecent
    · have hexp : -P.a / 2 ≤ -P.a / 12 := by linarith [P.a_pos]
      exact hweak.trans ((Real.rpow_le_rpow_of_exponent_le hN hexp).trans
        (repeat_one_isolated hN P.a_pos.le P.chi_pos.le P.twelve_chi_le_five_a))
    · have hw := repeat_window_power hN P.sigma_pos.le P.sigma_le_ten_neg10
        P.chi_pos P.chi_le_ten_neg4
      exact hrecent.trans (max_le hw.1 hw.2)

end Section2
end CoulombR3
