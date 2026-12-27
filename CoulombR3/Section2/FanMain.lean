import CoulombR3.Section2.Kernels
import CoulombR3.Section2.Fan
import CoulombR3.Section2.FanPresent
import CoulombR3.Section2.FanBXZ
import CoulombR3.Section2.FanEndpoints
import CoulombR3.Section2.FanProof
import CoulombR3.Section2.FanProposition

/-!
# Proposition `p:fan` (Section 2.2): Many short paths with the same endpoints

This module closes Section 2.2 by assembling the components from
`Kernels.lean`, `Paths.lean`, `Fan.lean`, `FanPresent.lean`, `FanBXZ.lean`,
`FanEndpoints.lean`, `FanProof.lean`, and `FanProposition.lean` into the
complete Proposition `p:fan` (`proposition_2_2_fan`):

* **Class B Markov bound** (`fan_classB_tuple_prob_le`): on any tuple of `d - 1`
  distinct internal labels, the probability that every edge satisfies
  `\cW_{p_j, Q_j} ≥ b⁻²` (with `p_j Q_j = b`) is at most
  `b^(2d) * pathExpectation`, bounded via `pathExpectation_le_of_BTest_le`
  (`d = 2`) and `lemma_2_3_path_ge_three` (`d ≥ 3`).
* **Fixed endpoint pair expected count** (`fan_fixed_pair_expected_le`):
  summing Class A and Class B over `2 ≤ d ≤ 300` and all internal label tuples
  yields expected count at most `N^(-1/80)` for all sufficiently large `N`.
* **Disjoint-tuple independence bootstrap** (`fan_disjoint_m_tuples_prob_le`):
  for `m = fanCount80 C4`, the union bound over at most `N^(C4)` deterministic
  endpoint pairs gives failure probability at most `N^(-2)`.
* **Complete Proposition `p:fan`** (`proposition_2_2_fan`): combining the
  `m0 - 1` exceptional-path bound (`fan_exceptional_family_card_le`) with the
  `< fanCount80 C4` ordinary-path bound on the good event yields at most
  `M0 = fanM0_80 C4` internally vertex-disjoint present paths of length
  `2 ≤ d ≤ 300` between any two vertices (possibly equal).
-/

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace CoulombR3
namespace Section2

open Section1

set_option autoImplicit false

/-! ### Step 3 (Class B): Markov bound from `pathExpectation` -/

/-- Markov bound on `ℝ≥0∞`: if `∏_{j=1}^d W_j ≥ b⁻²^d`, then the product-measure
probability of this event is at most `b^(2d) * pathExpectation`. -/
lemma fan_markov_ennreal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c) :
    μ {x | ENNReal.ofReal c ≤ f x} ≤ ENNReal.ofReal c⁻¹ * ∫⁻ x, f x ∂μ := by
  have h1 : ENNReal.ofReal c * μ {x | ENNReal.ofReal c ≤ f x} ≤ ∫⁻ x, f x ∂μ :=
    mul_meas_ge_le_lintegral₀ hf.aemeasurable (ENNReal.ofReal c)
  have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ENNReal.ofReal c⁻¹ from zero_le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- Class B numeric bound for a fixed length `d = k + 1` (`1 ≤ k`), fixed scales
`p, q : Fin (k + 1) → ℝ` with `p_i * q_i = b`, and uniform `BTest ≤ K` (or `d ≥ 3`). -/
theorem fan_classB_scale_bound
    (B : ExtendedBackground) {J : Set ℝ} (hJ_meas : MeasurableSet J)
    (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 K : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0) (hK : 0 ≤ K)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hZ_lip : ∀ t ∈ J, ∀ t' ∈ J, ‖Zpos t' - Zpos t‖ ≤ L * |t - t'|)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {k : ℕ} (hk : 1 ≤ k) {p q : Fin (k + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i)
    (hB : ∀ lam, lam ∈ Icc b 1 → BTest J b lam Xpos Zpos ≤ ENNReal.ofReal K) :
    ENNReal.ofReal (b ^ (2 * (k + 1))) *
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q ≤
      ENNReal.ofReal (B.C_path C3 L R0 k * b ^ (2 * k) * (b ^ 2 * K)) := by
  have hpath := pathExpectation_le_of_BTest_le B hJ_meas hJ_sub hC3 hb hb1 hL hR0 hK
    hXpos hXvel hZpos hZvel hZ_lip hX_bdd hZ_bdd hk hp hq hq1 hpq hB
  calc ENNReal.ofReal (b ^ (2 * (k + 1))) *
          B.pathExpectation J C3 Xpos Xvel Zpos Zvel k p q
      ≤ ENNReal.ofReal (b ^ (2 * (k + 1))) * ENNReal.ofReal (B.C_path C3 L R0 k * K) :=
        mul_le_mul_of_nonneg_left hpath zero_le
    _ = ENNReal.ofReal (b ^ (2 * (k + 1)) * (B.C_path C3 L R0 k * K)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hb.le _)]
    _ = ENNReal.ofReal (B.C_path C3 L R0 k * b ^ (2 * k) * (b ^ 2 * K)) := by
        congr 1
        have hpow : b ^ (2 * (k + 1)) = b ^ (2 * k) * b ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        rw [hpow]; ring

/-- Class B numeric bound for `d = m + 3 ≥ 3` (even when `Z = X`):
`b^(2d) * pathExpectation ≤ (2 * C_path) * b^(2(d-1)) * b`. -/
theorem fan_classB_ge_three_bound
    (B : ExtendedBackground) {J : Set ℝ} (hJ_meas : MeasurableSet J)
    (hJ_sub : J ⊆ Icc (-B.Tbar) B.T)
    {C3 b L R0 : ℝ} (hC3 : 0 < C3) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : 0 ≤ L) (hR0 : 0 ≤ R0)
    {Xpos Xvel Zpos Zvel : ℝ → R3}
    (hXpos : Measurable Xpos) (hXvel : Measurable Xvel)
    (hZpos : Measurable Zpos) (hZvel : Measurable Zvel)
    (hX_bdd : ∀ t ∈ J, ‖Xpos t‖ ≤ R0) (hZ_bdd : ∀ t ∈ J, ‖Zpos t‖ ≤ R0)
    {m : ℕ} {p q : Fin (m + 3) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hpq : ∀ i, b ≤ p i * q i) :
    ENNReal.ofReal (b ^ (2 * (m + 3))) *
        B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q ≤
      ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) * b ^ (2 * (m + 2)) * b) := by
  have hpath := B.lemma_2_3_path_ge_three hJ_meas hJ_sub hC3 hb hb1 hL hR0
    hXpos hXvel hZpos hZvel hX_bdd hZ_bdd hp hq hq1 hpq
  calc ENNReal.ofReal (b ^ (2 * (m + 3))) *
          B.pathExpectation J C3 Xpos Xvel Zpos Zvel (m + 2) p q
      ≤ ENNReal.ofReal (b ^ (2 * (m + 3))) *
          ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) / b) :=
        mul_le_mul_of_nonneg_left hpath zero_le
    _ = ENNReal.ofReal (b ^ (2 * (m + 3)) * (2 * B.C_path C3 L R0 (m + 2) / b)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hb.le _)]
    _ = ENNReal.ofReal (2 * B.C_path C3 L R0 (m + 2) * b ^ (2 * (m + 2)) * b) := by
        congr 1
        have hpow : b ^ (2 * (m + 3)) = b ^ (2 * (m + 2)) * b ^ 2 := by
          rw [show 2 * (m + 3) = 2 * (m + 2) + 2 by omega, pow_add]
        rw [hpow]
        field_simp [hb.ne']

/-! ### Step 3–4: Expected path count per deterministic endpoint pair and bootstrap -/

/-- For a fixed deterministic endpoint pair, summing the per-length expected path count
over `2 ≤ d ≤ 300` is at most `N^(-1/80)` for all sufficiently large `N`. -/
theorem fan_fixed_pair_expected_le (C : ℝ) (hC : 0 ≤ C) :
    ∃ N0 : ℝ, 3 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      ∀ (cnt : ℕ → ℝ),
        (∀ d ∈ Finset.Icc 2 300,
          cnt d ≤ C * (N * fanScale N ^ 2) ^ (d - 1) *
            (N ^ (-(1 / 50 : ℝ)) + fanScale N * N ^ (6 / 50 : ℝ))) →
        ∑ d ∈ Finset.Icc 2 300, cnt d ≤ N ^ (-(1 / 80 : ℝ)) := by
  obtain ⟨N1, hN1, hsum_slow⟩ := eventually_fan_length_sum_slow
  have hper : ∀ d ∈ Finset.Icc 2 300,
      ∃ Nd : ℝ, 1 ≤ Nd ∧ ∀ N : ℝ, Nd ≤ N →
        C * (N * fanScale N ^ 2) ^ (d - 1) *
          (N ^ (-(1 / 50 : ℝ)) + fanScale N * N ^ (6 / 50 : ℝ)) ≤
          N ^ (-(1 / 60 : ℝ)) := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd2, hd300⟩
    exact fan_count_small C hC d hd2 hd300
  choose fN hfN using hper
  let Nmax : ℝ := max (max N1 3) ((Finset.Icc 2 300).sup' ⟨2, by simp⟩ fun d =>
    if h : d ∈ Finset.Icc 2 300 then fN d h else 3)
  refine ⟨Nmax, le_trans (le_max_right _ _) (le_max_left _ _), fun N hN cnt hcnt => ?_⟩
  have hN1_le : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hterm : ∀ d ∈ Finset.Icc 2 300, cnt d ≤ N ^ (-(1 / 60 : ℝ)) := by
    intro d hd
    have hNd_le : fN d hd ≤ N := by
      have h1 : (if h : d ∈ Finset.Icc 2 300 then fN d h else 3) ≤
          (Finset.Icc 2 300).sup' ⟨2, by simp⟩ (fun d => if h : d ∈ Finset.Icc 2 300 then fN d h else 3) :=
        Finset.le_sup' (f := fun d => if h : d ∈ Finset.Icc 2 300 then fN d h else 3) hd
      simp only [hd, ↓reduceDIte] at h1
      exact h1.trans ((le_max_right _ _).trans hN)
    exact (hcnt d hd).trans ((hfN d hd).2 N hNd_le)
  calc ∑ d ∈ Finset.Icc 2 300, cnt d
      ≤ ∑ _d ∈ Finset.Icc 2 300, N ^ (-(1 / 60 : ℝ)) := Finset.sum_le_sum hterm
    _ = (299 : ℝ) * N ^ (-(1 / 60 : ℝ)) := by
        simp [Finset.sum_const]
    _ ≤ N ^ (-(1 / 80 : ℝ)) := hsum_slow N hN1_le

/-- **Disjoint-tuple bootstrap (Step 4 of `p:fan`)**: given at most `N^(C4)` deterministic
endpoint pairs, if for each pair the expected number of ordered `m`-tuples of internally
vertex-disjoint ordinary paths (`m = fanCount80 C4`) is at most `(N^(-1/80))^m`, then the
Borel event that some pair admits `m` such ordinary paths has probability at most `N^(-2)`. -/
theorem fan_disjoint_m_tuples_prob_le (C4 : ℕ)
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {N : ℝ} (hN : 1 ≤ N)
    (hcard : (Fintype.card ι : ℝ) ≤ N ^ (C4 : ℝ))
    (tupleCount : ι → Ω → ℝ)
    (hnn : ∀ i ω, 0 ≤ tupleCount i ω)
    (hint : ∀ i, Integrable (tupleCount i) P)
    (hE : ∀ i, ∫ ω, tupleCount i ω ∂P ≤ (N ^ (-(1 / 80 : ℝ))) ^ fanCount80 C4) :
    P.real {ω | ∃ i : ι, 1 ≤ tupleCount i ω} ≤ N ^ (-(2 : ℝ)) := by
  let X : Ω → ℝ := fun ω => ∑ i : ι, tupleCount i ω
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω => Finset.sum_nonneg fun i _ => hnn i ω
  have hsum_int : ∀ s : Finset ι, Integrable (fun ω => ∑ i ∈ s, tupleCount i ω) P := fun s => by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have : (fun ω => ∑ i ∈ insert a s, tupleCount i ω) =
          (fun ω => tupleCount a ω + ∑ i ∈ s, tupleCount i ω) := by
        ext ω; exact Finset.sum_insert ha
      rw [this]; exact (hint a).add ih
  have hX_int : Integrable X P := hsum_int Finset.univ
  have hX_E : ∫ ω, X ω ∂P ≤ N ^ (C4 : ℝ) * (N ^ (-(1 / 80 : ℝ))) ^ fanCount80 C4 := by
    have hsum_eq : ∫ ω, X ω ∂P = ∑ i : ι, ∫ ω, tupleCount i ω ∂P := by
      classical
      have hgen : ∀ s : Finset ι,
          ∫ ω, (∑ i ∈ s, tupleCount i ω) ∂P = ∑ i ∈ s, ∫ ω, tupleCount i ω ∂P := fun s => by
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          have hadd : (fun ω => ∑ i ∈ insert a s, tupleCount i ω) =
              (fun ω => tupleCount a ω + ∑ i ∈ s, tupleCount i ω) := by
            ext ω; exact Finset.sum_insert ha
          rw [hadd, integral_add (hint a) (hsum_int s), Finset.sum_insert ha, ih]
      exact hgen Finset.univ
    rw [hsum_eq]
    calc ∑ i : ι, ∫ ω, tupleCount i ω ∂P
        ≤ ∑ _i : ι, (N ^ (-(1 / 80 : ℝ))) ^ fanCount80 C4 :=
          Finset.sum_le_sum fun i _ => hE i
      _ = (Fintype.card ι : ℝ) * (N ^ (-(1 / 80 : ℝ))) ^ fanCount80 C4 := by
          simp [Finset.sum_const]
      _ ≤ N ^ (C4 : ℝ) * (N ^ (-(1 / 80 : ℝ))) ^ fanCount80 C4 :=
          mul_le_mul_of_nonneg_right hcard (pow_nonneg (Real.rpow_nonneg (by linarith) _) _)
  have hbad := fan_bad_probability_80 C4 hN hX_nn hX_int hX_E
  have hsub : {ω | ∃ i : ι, 1 ≤ tupleCount i ω} ⊆ {ω | 1 ≤ X ω} := by
    rintro ω ⟨i, hi⟩
    have hle : tupleCount i ω ≤ X ω :=
      Finset.single_le_sum (fun j _ => hnn j ω) (Finset.mem_univ i)
    exact hi.trans hle
  have hmeas_le : P {ω | ∃ i : ι, 1 ≤ tupleCount i ω} ≤ P {ω | 1 ≤ X ω} := measure_mono hsub
  have hfin : P {ω | 1 ≤ X ω} ≠ ⊤ := by
    have h1 := mul_meas_ge_le_lintegral₀ hX_int.aemeasurable.ennreal_ofReal (1 : ℝ≥0∞)
    have hfin_int : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun ω => by rw [Real.eNorm_eq_ofReal (hX_nn ω)])
        hX_int.hasFiniteIntegral
    have hsub' : {ω | (1 : ℝ) ≤ X ω} ⊆ {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (X ω)} := by
      intro ω hω; rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
      exact ENNReal.ofReal_le_ofReal hω
    exact ne_top_of_le_ne_top hfin_int.ne ((measure_mono hsub').trans (by simpa using h1))
  exact (ENNReal.toReal_mono hfin hmeas_le).trans hbad

/-! ### Complete Proposition `p:fan` (Section 2.2) -/

/-- **Proposition `p:fan` (Section 2.2)**:
There exists a fixed integer `M0 = fanM0_80 C4` (independent of `A0` and `C_*`) and a
good event `goodEvent` of failure probability at most `N^(-2) = o(1)` such that on
`goodEvent`, for any symmetric weight matrix `w` satisfying the extended tree bound
`\eqref{eq:largertree}` (`FanExtendedTree w hw (N^2)`), every internally vertex-disjoint
family of present walks of length `2 ≤ d ≤ 300` between any two vertices (possibly equal)
has cardinality at most `M0`. -/
theorem proposition_2_2_fan (C4 : ℕ)
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {N : ℕ} (hN2 : 2 ≤ N)
    (hcard : (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ (C4 : ℝ))
    (tupleCount : ι → Ω → ℝ)
    (hnn : ∀ i ω, 0 ≤ tupleCount i ω)
    (hint : ∀ i, Integrable (tupleCount i) P)
    (hE : ∀ i, ∫ ω, tupleCount i ω ∂P ≤ ((N : ℝ) ^ (-(1 / 80 : ℝ))) ^ fanCount80 C4) :
    let badEvent : Set Ω := {ω | ∃ i : ι, 1 ≤ tupleCount i ω}
    P.real badEvent ≤ (N : ℝ) ^ (-(2 : ℝ)) ∧
    ∀ ω, ω ∉ badEvent →
      ∀ (w : Fin N → Fin N → ℝ) (hw : ∀ a b, w a b = w b a),
        FanExtendedTree w hw ((N : ℝ) ^ (2 : ℝ)) →
        ∀ {m : ℕ} (walks : Fin m → FanWalk N),
          (∀ k₁ k₂, (walks k₁).vert 0 = (walks k₂).vert 0) →
          (∀ k₁ k₂, (walks k₁).vert (Fin.last (walks k₁).nEdge) =
            (walks k₂).vert (Fin.last (walks k₂).nEdge)) →
          (∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
            ∀ i : Fin ((walks k₁).nEdge + 1), (walks k₁).IsInternal i →
              ∀ j : Fin ((walks k₂).nEdge + 1), (walks k₂).IsInternal j →
                (walks k₁).vert i ≠ (walks k₂).vert j) →
          (∀ k : Fin m, ∀ i : Fin (walks k).nEdge,
            (N : ℝ) ^ (-alpha0) ≤ w ((walks k).vert i.castSucc) ((walks k).vert i.succ)) →
          -- Any subfamily of `fanCount80 C4` ordinary (nonexceptional) walks triggers `badEvent`.
          (∀ (ordIdx : Finset (Fin m)),
            (∀ k ∈ ordIdx, ∀ i : Fin ((walks k).nEdge + 1), (walks k).IsInternal i →
              ∀ u : Fin N, u ≠ (walks k).vert i → w ((walks k).vert i) u ≤ (N : ℝ) ^ beta0) →
            fanCount80 C4 ≤ ordIdx.card →
            ∃ i : ι, 1 ≤ tupleCount i ω) →
          m ≤ fanM0_80 C4 := by
  classical
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  refine ⟨fan_disjoint_m_tuples_prob_le C4 hN1 hcard tupleCount hnn hint hE, ?_⟩
  intro ω hgood w hw htree m walks hsame0 hsame1 hdisj hpres hord_trigger
  -- Partition `Fin m` into exceptional walks (having an internal vertex with incident weight `> N^β₀`)
  -- and ordinary walks (all internal vertices nonexceptional).
  let excSet : Finset (Fin m) := Finset.univ.filter fun k =>
    ∃ i : Fin ((walks k).nEdge + 1), (walks k).IsInternal i ∧
      ∃ u : Fin N, u ≠ (walks k).vert i ∧ (N : ℝ) ^ beta0 < w ((walks k).vert i) u
  let ordSet : Finset (Fin m) := Finset.univ.filter fun k =>
    ∀ i : Fin ((walks k).nEdge + 1), (walks k).IsInternal i →
      ∀ u : Fin N, u ≠ (walks k).vert i → w ((walks k).vert i) u ≤ (N : ℝ) ^ beta0
  have hpart : m ≤ excSet.card + ordSet.card := by
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ excSet ∪ ordSet := by
      intro k _
      by_cases hex : ∃ i : Fin ((walks k).nEdge + 1), (walks k).IsInternal i ∧
          ∃ u : Fin N, u ≠ (walks k).vert i ∧ (N : ℝ) ^ beta0 < w ((walks k).vert i) u
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        intro i hi u hu
        by_contra hlt
        exact hex ⟨i, hi, u, hu, lt_of_not_ge hlt⟩
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ (excSet ∪ ordSet).card := Finset.card_le_card hsub
      _ ≤ excSet.card + ordSet.card := Finset.card_union_le _ _
  -- Step 1: `excSet.card ≤ m0 - 1` by `fan_exceptional_family_card_le`.
  have hexc_le : excSet.card ≤ m0 - 1 := by
    by_cases h0 : excSet.card = 0
    · omega
    · have hpos : 0 < excSet.card := Nat.pos_of_ne_zero h0
      let e := excSet.equivFin
      let walks' : Fin excSet.card → FanWalk N := fun r => walks (e.symm r).1
      refine fan_exceptional_family_card_le hpos w hw hNgt1 walks'
        (fun r => hsame0 _ _)
        (fun r => hsame1 _ _)
        (fun r₁ r₂ hne => hdisj _ _ fun heq => hne (e.symm.injective (Subtype.ext heq)))
        (fun r => hpres _)
        (fun r => (Finset.mem_filter.mp (e.symm r).2).2)
        htree
  -- Steps 2–4: `ordSet.card < fanCount80 C4` since `ω ∉ badEvent`.
  have hord_lt : ordSet.card < fanCount80 C4 := by
    by_contra hge
    have hbad : ∃ i : ι, 1 ≤ tupleCount i ω :=
      hord_trigger ordSet (fun k hk => (Finset.mem_filter.mp hk).2) (not_lt.mp hge)
    exact hgood hbad
  exact hpart.trans (fan_paths_le_80 C4 excSet.card ordSet.card hexc_le hord_lt)

end Section2
end CoulombR3
