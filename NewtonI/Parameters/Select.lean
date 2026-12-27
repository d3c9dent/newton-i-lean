import NewtonI.Parameters.Simultaneous
import NewtonI.Physical.Ready
import NewtonI.Physical.Neighbors
import NewtonI.Dressed.Kernel
import NewtonI.Focus.Sum
import NewtonI.Diagonal.Eventual
import NewtonI.Words.KeepBound
import NewtonI.Pins.Exact

open Filter
open scoped Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Pins CoulombR3.Section3.Exterior
open CoulombR3.Section3.Diagonal Passage Local Trial Cover Series
open NewtonI.Append NewtonI.Words Timing

def C1choice (bg : Background) : ℝ := max 3 bg.maskCost
lemma C1choice_pos (bg : Background) : 0 < C1choice bg :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (le_max_left _ _)

def qChoice (bg : Background) (err : ℝ) (herr : 0 < err) : Settings :=
  settings bg err herr (C1choice bg) (C1choice_pos bg)

lemma matches_profile {bg : Background} {A : Cover.Family} {n : ℕ}
    (h : Matches bg A n) : Binary.responsePower A.T A.H 0 = bg.p := by
  simp [Background.p, h.2.1, h.2.2.1]

lemma matches_diagPower {bg : Background} {A : Cover.Family} {n : ℕ}
    (h : Matches bg A n) : Binary.responsePower A.T A.H (A.H + 2) = bg.pDiag := by
  simp [Background.pDiag, h.2.1, h.2.2.1]

lemma matches_diagCost {bg : Background} {A : Cover.Family} {n : ℕ}
    (h : Matches bg A n) :
    64 * Binary.responseConstant A.T A.H (A.H + 2) = bg.diagC := by
  simp [Background.diagC, h.2.1, h.2.2.1]

lemma matches_tube {bg : Background} {A : Cover.Family} {n : ℕ}
    (h : Matches bg A n) : A.p = bg.pTube := by
  simp [Family.p, Background.pTube, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]

lemma matches_boost {bg : Background} {A : Cover.Family} {n : ℕ}
    (h : Matches bg A n) : 32 * ((6 + 2 * A.H) * (2 * A.M)) ^ 2 = bg.boost := by
  simp [Background.boost, h.2.2.1, h.2.2.2.1]

lemma wordC_le_C8 (bg : Background) (err : ℝ) (herr : 0 < err)
    {A : Cover.Family} {n : ℕ} (hm : Matches bg A n)
    (R S : Trial A) (hqR : R.q = qChoice bg err herr)
    (hqS : S.q = qChoice bg err herr) :
    R.wordC S stepK Cdagger ≤ C8 bg err := by
  have hsec := R.secant_ref S (qChoice bg err herr) bg.H bg.M bg.E
    hqR hqS hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1
  have hK : (qChoice bg err herr).K = K0 bg err := rfl
  have href : R.secantC S = refSecant (K0 bg err) bg := by
    rw [hsec, hK]
    unfold refSecant
    ring
  unfold Trial.wordC C8 C8of Trial.blockFactor
  rw [href]
  linarith

/-- Graph-theoretic `B` large enough for trees, bags, scales, selection and
the explicit stamp and support inequalities. -/
abbrev BConditions (bg : Background) (err : ℝ) (herr : 0 < err) (B : ℝ) : Prop :=
    1 ≤ B ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          R.rankControl (ranks bg err herr) c B →
            R.smallTrees (k1 bg err) (dTree bg err) ∧
              R.smallTrees 2 (dTree bg err) ∧
              R.shortArms c ∧
              R.bounded (ranks bg err herr) (k1 bg err)) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
        ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
          (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
          (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
          Selected (ranks bg err herr).K (ranks bg err herr).g
            (ranks bg err herr).r (ranks bg err herr).δ (alpha bg) (eps bg err)
            (ranks bg err herr).ζ c B N F H w wl →
          let r : Rules U :=
            ⟨H, F, ∅, ⌈c * Real.log N⌉₊, 0, (ranks bg err herr).K,
              (ranks bg err herr).g, (ranks bg err herr).δ⟩
          RangeData r (ranks bg err herr).r ∧
            ∀ (J : Diagonal.Family U) {x y : U}
              {Q : (⊤ : SimpleGraph U).Walk x y},
              Along r J Q →
                BagBound r J (ranks bg err herr).r N c (eps bg err) (alpha bg) w) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
        Scale (ranks bg err herr).K (ranks bg err herr).r
          ⌈c * Real.log N⌉₊ (ranks bg err herr).δ N c B
          (complexity (Rcut bg) (Mstop bg) (kCyc bg)) (alpha bg) (eps bg err / 2)) ∧
      (∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ CoulombR3.Section2.selectionCut29 (eps bg err) ∧
        ∀ c : ℝ, 0 < c → c < c0 → ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          R.rankControl (ranks bg err herr) c B →
            R.Retains (ranks bg err herr) c B (alpha bg) (eps bg err)
              (k1 bg err) (dTree bg err)) ∧
      (∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ CoulombR3.Section2.selectionCut29 (eps bg err) ∧
        ∀ c : ℝ, 0 < c → c < c0 → ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          R.rankControl (ranks bg err herr) c B →
            R.Retains (ranks bg err herr) c B (alpha bg) (eps bg err)
              (k1 bg err) (d2 bg)) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          ∀ (H : Chart A) (D : (Complete A.n).Subgraph) (s : ℕ → ℝ),
            0 < R.paperWeight (ranks bg err herr) c B H →
            R.Chosen (ranks bg err herr) c B (alpha bg) (eps bg err) D s H →
              R.Boundary (ranks bg err herr) c B (alpha bg) (eps bg err) H) ∧
      (∃ cE : ℝ, 0 < cE ∧
        ∀ c : ℝ, 0 < c → c < cE →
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
                  (admissible H A.T R.P.sample B M₀ E
                    (Q H))) ∧
      400 * (48 * (1 + (Rcut bg : ℝ))) / eps bg err ≤ B ∧
      4 / B ^ 2 < eps bg err / 16 ∧
      4 * (k1 bg err : ℝ) ^ 2 / B ^ 2 < (dTree bg err - dRank bg err) / 2 ∧
      (2 : ℝ) ≤ 100 * B

lemma exists_B_with (bg : Background) (err : ℝ) (herr : 0 < err)
    {large : ℝ → Prop} (ev : ∀ᶠ B in atTop, large B) :
    ∃ B : ℝ, large B ∧ BConditions bg err herr B := by
  let P := ranks bg err herr
  have hδtree : P.δ < dTree bg err := dRank_lt_tree bg herr
  have htree : dTree bg err < 1 / 10 := dTree_lt_tenth bg herr
  have hG := graphs_eventual (P := P) hδtree htree (k1 bg err) (k1 bg err)
  have hBags := selected_bags_eventual P (alpha_pos bg) (eps_pos bg herr)
    (eps_zeta bg herr) (by
      have := (ranks_tilt bg err herr).2.1
      exact this)
  have hdrop0 : alpha bg ≤ rankThreshold P.K P.δ 0 - rankThreshold P.K P.δ 1 :=
    ((ranks_tilt bg err herr).2.2 0 (by
      have := (Rcut_ge bg)
      have hr := ranks_r bg err herr
      change 0 < P.r
      rw [hr]
      omega)).le
  have hScale := scale_eventual P.hk P.hd P.hu
    (show P.δ ≤ eps bg err / 2 by
      have := dRank_eps bg herr
      change dRank bg err ≤ eps bg err / 2
      have := eps_pos bg herr
      linarith)
    (alpha_le_one bg) hdrop0 P.r
    (show 0 ≤ complexity (Rcut bg) (Mstop bg) (kCyc bg) by
      unfold complexity Route.cost
      positivity)
  have hSel := proposition_selection (P := P) (ranks_tilt bg err herr)
    (eps_pos bg herr) (eps_alpha bg herr) (k1 bg err) (dTree_pos bg herr)
  have hSel2 := proposition_selection (P := P) (ranks_tilt bg err herr)
    (eps_pos bg herr) (eps_alpha bg herr) (k1 bg err) (d2_pos bg)
  have hExact := Trial.retains_half (P := P) (ranks_tilt bg err herr)
    (eps_pos bg herr) (eps_alpha bg herr) (k1 bg err) (d2_pos bg)
  have hBdry := boundary_eventual (P := P) (ranks_tilt bg err herr) (eps_pos bg herr)
  have he := eps_pos bg herr
  have hv : 0 < 48 * (1 + (Rcut bg : ℝ)) := by
    have := (Rcut_pos bg)
    positivity
  let Bneed :=
    max 1
      (max (400 * (48 * (1 + (Rcut bg : ℝ))) / eps bg err)
        (max (Real.sqrt (64 / eps bg err))
          (max (Real.sqrt (8 * (k1 bg err : ℝ) ^ 2 /
              (dTree bg err - dRank bg err)))
            (1 / 50))))
  have hBneed : 1 ≤ Bneed := le_max_left _ _
  have hall : ∀ᶠ B : ℝ in atTop,
      (∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          R.rankControl P c B →
            R.smallTrees (k1 bg err) (dTree bg err) ∧
              R.smallTrees 2 (dTree bg err) ∧
              R.shortArms c ∧ R.bounded P (k1 bg err)) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
        ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
          (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
          (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
          Selected P.K P.g P.r P.δ (alpha bg) (eps bg err) P.ζ c B N F H w wl →
          let r : Rules U := ⟨H, F, ∅, ⌈c * Real.log N⌉₊, 0, P.K, P.g, P.δ⟩
          RangeData r P.r ∧ ∀ (J : Diagonal.Family U) {x y : U}
            {Q : (⊤ : SimpleGraph U).Walk x y},
            Along r J Q → BagBound r J P.r N c (eps bg err) (alpha bg) w) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
        Scale P.K P.r ⌈c * Real.log N⌉₊ P.δ N c B
          (complexity (Rcut bg) (Mstop bg) (kCyc bg)) (alpha bg) (eps bg err / 2)) ∧
      (∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ CoulombR3.Section2.selectionCut29 (eps bg err) ∧
        ∀ c : ℝ, 0 < c → c < c0 → ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          R.rankControl P c B →
            R.Retains P c B (alpha bg) (eps bg err) (k1 bg err) (dTree bg err)) ∧
      (∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ CoulombR3.Section2.selectionCut29 (eps bg err) ∧
        ∀ c : ℝ, 0 < c → c < c0 → ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          R.rankControl P c B →
            R.Retains P c B (alpha bg) (eps bg err) (k1 bg err) (d2 bg)) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          ∀ (H : Chart A) (D : (Complete A.n).Subgraph) (s : ℕ → ℝ),
            0 < R.paperWeight P c B H →
            R.Chosen P c B (alpha bg) (eps bg err) D s H →
              R.Boundary P c B (alpha bg) (eps bg err) H) ∧
      (∃ cE : ℝ, 0 < cE ∧
        ∀ c : ℝ, 0 < c → c < cE →
          ∀ᶠ n : ℕ in atTop,
          ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
          R.rankControl P c B →
          ∀ E : PairId A.n → Set ℝ,
          (∀ e ∈ (Complete A.n).edgeSet, ∀ t ∉ E e, t ≤ A.T) →
          (∀ e, MeasurableSet (E e)) →
          (∀ e ∈ (Complete A.n).edgeSet,
            (R.eventμ e).real (E e) ≤ R.N ^ (-d2 bg) * R.eventW e) →
          ∀ (D : (Complete A.n).Subgraph) (a s : ℕ → ℝ),
          R.Cases P c B (alpha bg) (k1 bg err) D a s →
          ∀ (M₀ : ℕ) (Q : (Complete A.n).Subgraph → PairId A.n → Set ℝ),
          (∀ H ∈ underlying
              (Witness P.K P.g P.r R.N P.δ (alpha bg)
                (eps bg err) c B (R.marked P.ν) R.eventW
                (R.paperWeight P c B) D s),
            Windows H R.eventμ A.T R.N M₀ E (Q H)) →
          selectionZ (R.marked P.ν) D P.r a
              (R.paperWeight P c B) / 2 ≤
            ∑ H ∈ underlying
                (Witness P.K P.g P.r R.N P.δ (alpha bg)
                  (eps bg err) c B (R.marked P.ν) R.eventW
                  (R.paperWeight P c B) D s),
              retainedCost (R.marked P.ν) a (R.N ^ P.ζ)
                  R.eventW H *
                (timeProduct R.eventμ H).real
                  (admissible H A.T R.P.sample B M₀ E
                    (Q H))) ∧
      Bneed + 1 ≤ B := by
    filter_upwards [hG, hBags, hScale, hSel, hSel2, hBdry, hExact,
      eventually_ge_atTop (Bneed + 1)] with B h1 h3 h4 h5 h52 h6 hExactB h7
    refine ⟨?_, h3, h4, h5, h52, h6, hExactB, h7⟩
    intro c hc
    filter_upwards [h1 c hc] with n ha
    intro A hn R hctrl
    obtain ⟨t1, a1, b1⟩ := ha hn R hctrl
    have t2 : R.smallTrees 2 (dTree bg err) :=
      fun J hJ hA hcard => t1 J hJ hA (hcard.trans (k1_ge_two bg err))
    exact ⟨t1, t2, a1, b1⟩
  obtain ⟨B, hB1, extra, hB⟩ := exists_large_real (ev.and hall)
  have hBneed : Bneed + 1 ≤ B := hB.2.2.2.2.2.2.2
  have hBpos : 0 < B := by linarith
  refine ⟨B, extra, hB1, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1,
    hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · have : 400 * (48 * (1 + (Rcut bg : ℝ))) / eps bg err ≤ Bneed :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · have hneed : Real.sqrt (64 / eps bg err) ≤ Bneed :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hsq : 64 / eps bg err ≤ Bneed ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hneed 2
      rwa [Real.sq_sqrt (by positivity : 0 ≤ 64 / eps bg err)] at this
    have hBsq : Bneed ^ 2 < B ^ 2 := by nlinarith
    have : 4 / B ^ 2 < 4 / Bneed ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos (by linarith [hBneed])) hBsq
    have hle : 4 / Bneed ^ 2 ≤ eps bg err / 16 := by
      have hB2 : 0 < Bneed ^ 2 := sq_pos_of_pos (by linarith [hBneed])
      rw [div_le_div_iff₀ hB2 (by norm_num : (0 : ℝ) < 16)]
      have := (div_le_iff₀ he).mp hsq
      linarith
    exact this.trans_le hle
  · have hgap : 0 < dTree bg err - dRank bg err :=
      sub_pos.mpr (dRank_lt_tree bg herr)
    have hneed : Real.sqrt (8 * (k1 bg err : ℝ) ^ 2 /
        (dTree bg err - dRank bg err)) ≤ Bneed :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have hsq : 8 * (k1 bg err : ℝ) ^ 2 / (dTree bg err - dRank bg err) ≤ Bneed ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hneed 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hBsq : Bneed ^ 2 < B ^ 2 := by nlinarith
    have hk1 : 0 < (k1 bg err : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (k1_ge_two bg err))
    have : 4 * (k1 bg err : ℝ) ^ 2 / B ^ 2 <
        4 * (k1 bg err : ℝ) ^ 2 / Bneed ^ 2 :=
      div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos (by linarith [hBneed])) hBsq
    have hle : 4 * (k1 bg err : ℝ) ^ 2 / Bneed ^ 2 ≤
        (dTree bg err - dRank bg err) / 2 := by
      have hB2 : 0 < Bneed ^ 2 := sq_pos_of_pos (by linarith [hBneed])
      rw [div_le_div_iff₀ hB2 (by norm_num : (0 : ℝ) < 2)]
      have := (div_le_iff₀ hgap).mp hsq
      linarith
    exact this.trans_le hle
  · have : (1 / 50 : ℝ) ≤ Bneed :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    linarith

lemma exists_B (bg : Background) (err : ℝ) (herr : 0 < err) :
    ∃ B : ℝ, BConditions bg err herr B := by
  obtain ⟨B, _, h⟩ := exists_B_with bg err herr (Eventually.of_forall (fun _ => True.intro))
  exact ⟨B,h⟩

end
end NewtonI.Physical
