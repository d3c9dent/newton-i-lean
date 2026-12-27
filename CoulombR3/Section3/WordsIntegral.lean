import Mathlib
import CoulombR3.Section2.Terminal
import CoulombR3.Section2.Sync
import CoulombR3.Section3.Words
import CoulombR3.Section3.WordsWalk
import CoulombR3.Section3.WordsShape

/-!
# Section 3.1 (Part C): Complete End-to-End Proof of Lemma `l:walkintegral` (`eq:wordbound`)

Formalizes the complete proof of Lemma `l:walkintegral` (`Coulomb_R3_readable.tex`,
lines 3126–3166), connecting:
- `ForceWalk G l`, `walkWeight`, and `summation_rule_lintegral` (`WordsWalk.lean`),
- `lemma_3_1_walkshape_bounded` and `stampVariation_change_set_le` (`WordsShape.lean`),
- `lemma_2_10_lags` and `capFactor` (`Section2/Sync.lean`),
- `walkintegral_kept_gaps_bound`, `extra_occurrences_exp_bound`, and
  `sum_sqrt_mul_le_sqrt_mul_sum` (`Words.lean`).

Main definitions and theorems:
- `stampedOfFun`, `supportF` (`F(D)`), `prevWeight`, `aFac`, `walkWeight`, `AdmissibleWalks`.
- `sortedKeptGapProd_le_lags_amgm` (Step 1 of `l:walkintegral`): pointwise bound on
  `sortedKeptGapProd D_e t` via `lemma_2_10_lags` on the `min(R, n - 1)` shortest
  gaps and AM–GM (`prod_remaining_gaps_le_walkLn`) on the remaining `J_n` gaps.
- `sqrt_aFac_mul_le`: `√(a_e ã_e) ≤ 1_U a_e + 1_Ũ ã_e` on `U ∪ Ũ`.
- `expand_shifted_stamps_le`: genuine `2^n` combinatorial multiplicity expansion from adjacent
  block-weight sums `w_{e, l} + w_{e, l-1}` (and arbitrary stamps on `E_exc`) to valid stamp
  lists bounded by `supportF`.
- `kept_integral_step2_bound` (Step 2 of `l:walkintegral`): full Lebesgue integral bound over
  walk-realized kept times via bin decomposition, `lintegral_pi_prod`, `(eq:widthmix)`,
  `(eq:secant)`, Cauchy–Schwarz (`sum_sqrt_mul_le_sqrt_mul_sum`), `expand_shifted_stamps_le`,
  and `lemma_3_1_walkshape_bounded` + `stampVariation_change_set_le`.
- `lemma_3_2_walkintegral` (`eq:wordbound`): complete end-to-end bound on the infinite sum over
  all walk lengths `l : ℕ` and all admissible walks `W ∈ AdmissibleWalks G D Reg m₁ M l`.
-/

open MeasureTheory Set SimpleGraph CoulombR3.Section2
open scoped BigOperators Classical ENNReal

namespace CoulombR3
namespace Section3
set_option maxHeartbeats 2000000

variable {V : Type*} [Fintype V]
variable {G : SimpleGraph V}
private lemma lintegral_biUnion_finset_le' {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ) ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.lintegral_union_le f (t a) _).trans (add_le_add le_rfl ih)



/-! ### Part 1: Stamped subgraph weights `F(D)`, adjacent block weights, and admissible walks -/

/-- Construct a `StampedSubgraph G (Fin m)` on underlying subgraph `D` from a stamp function
`ℓ : Sym2 V → Fin m`. -/
noncomputable def stampedOfFun {m : ℕ} (D : G.Subgraph) (ℓ : Sym2 V → Fin m) :
    StampedSubgraph G (Fin m) where
  sub := D
  stamp e := if e ∈ D.edgeSet then some (ℓ e) else none
  stamp_support e := by by_cases h : e ∈ D.edgeSet <;> simp [h]

/-- Construct a `StampedSubgraph G (Fin m)` on `D` from a stamp function on the edge finset
`D_e = (Set.toFinite D.edgeSet).toFinset`. -/
noncomputable def stampedOfEdgeFun {m : ℕ} (hm : 0 < m) (D : G.Subgraph)
    (ℓ : (Set.toFinite D.edgeSet).toFinset → Fin m) : StampedSubgraph G (Fin m) :=
  let D_e := (Set.toFinite D.edgeSet).toFinset
  stampedOfFun D fun e => if h : e ∈ D_e then ℓ ⟨e, h⟩ else ⟨0, hm⟩

/-- The fixed-support weight `F(D)` of Section 3.1 (`Coulomb_R3_readable.tex`, lines 3128–3132):
`F(D) = b(D) * ∑_{ℓ : E(D) → Fin m, stampVariation (D, ℓ) ≤ C_star} ∏_{e ∈ E(D)} w_{e, ℓ(e)}`. -/
noncomputable def supportF {m : ℕ} (hm : 0 < m) (D : G.Subgraph) (b_D : ℝ)
    (w_blk : Sym2 V → Fin m → ℝ) (C_star : ℝ) : ℝ :=
  let D_e := (Set.toFinite D.edgeSet).toFinset
  b_D * ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
    ∏ e : D_e, w_blk e.val (ℓ e)

lemma supportF_nonneg {m : ℕ} (hm : 0 < m) (D : G.Subgraph) {b_D : ℝ} (hb : 0 ≤ b_D)
    (w_blk : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ w_blk e l) (C_star : ℝ) :
    0 ≤ supportF hm D b_D w_blk C_star := by
  unfold supportF
  exact mul_nonneg hb (Finset.sum_nonneg fun ℓ _ => Finset.prod_nonneg fun e _ => hw e.val (ℓ e))

/-- Previous-bin weight `w_{e, l-1}` (with convention `w_{e, -1} = 0` when `l = 0`). -/
def prevWeight {m : ℕ} (w_blk : Sym2 V → Fin m → ℝ) (e : Sym2 V) (l : Fin m) : ℝ :=
  if h : 0 < l.val then w_blk e ⟨l.val - 1, by omega⟩ else 0

lemma prevWeight_nonneg {m : ℕ} {w_blk : Sym2 V → Fin m → ℝ}
    (hw : ∀ e l, 0 ≤ w_blk e l) (e : Sym2 V) (l : Fin m) :
    0 ≤ prevWeight w_blk e l := by
  unfold prevWeight
  split_ifs
  · exact hw e _
  · exact le_rfl

/-- Lag-recovery excess factor `a_e(t) = 1 + |t - τ_e| / h_e` for `e ∈ U`, and `1` otherwise. -/
noncomputable def aFac (U : Finset (Sym2 V)) (h_e τ_e : Sym2 V → ℝ) (e : Sym2 V) (t : ℝ) : ℝ :=
  if e ∈ U then 1 + |t - τ_e e| / h_e e else 1

lemma one_le_aFac {U : Finset (Sym2 V)} {h_e τ_e : Sym2 V → ℝ}
    (hh : ∀ e ∈ U, 0 < h_e e) (e : Sym2 V) (t : ℝ) :
    1 ≤ aFac U h_e τ_e e t := by
  unfold aFac
  split_ifs with he
  · have := div_nonneg (abs_nonneg (t - τ_e e)) (hh e he).le
    linarith
  · exact le_rfl

lemma measurable_aFac (U : Finset (Sym2 V)) (h_e τ_e : Sym2 V → ℝ) (e : Sym2 V) :
    Measurable (aFac U h_e τ_e e) := by
  unfold aFac
  split_ifs
  · exact measurable_const.add (((measurable_id.sub measurable_const).abs).div_const _)
  · exact measurable_const

/-- Chronological walk weight `(eq:word)` of a force walk `W : ForceWalk G l`. -/
noncomputable def walkWeight (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) {l : ℕ} (W : ForceWalk G l) : ℝ≥0∞ :=
  edgeWordWeight k s W.edges

/-- Admissible walks of length `l` with fixed connected support `D` and between `m₁` and `M`
repeated regular edges. -/
noncomputable def AdmissibleWalks (G : SimpleGraph V) (D : G.Subgraph) (Reg : Set (Sym2 V))
    (m₁ M l : ℕ) : Finset (ForceWalk G l) :=
  let D_e := (Set.toFinite D.edgeSet).toFinset
  Finset.univ.filter fun W : ForceWalk G l =>
    W.support = D ∧
    m₁ ≤ (D_e.filter fun e => e ∈ Reg ∧ 2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card ∧
    (D_e.filter fun e => e ∈ Reg ∧ 2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card ≤ M

/-- Predicate that a bin assignment `ℓ : D_e → Fin m` is realized by an admissible walk on `[0, s]`
with strictly ordered times `u ∈ strictOrderedSimplex s l`. -/
def IsWalkRealized (G : SimpleGraph V) (D : G.Subgraph) (Reg : Set (Sym2 V))
    (m₁ M : ℕ) {m : ℕ} (binOf : ℝ → Fin m) (s : ℝ)
    (ℓ : (Set.toFinite D.edgeSet).toFinset → Fin m) : Prop :=
  ∃ (l : ℕ) (_ : 0 < l) (W : ForceWalk G l) (K : (Set.toFinite D.edgeSet).toFinset → Fin l)
    (u : Fin l → ℝ),
    W ∈ AdmissibleWalks G D Reg m₁ M l ∧
    (∀ e : (Set.toFinite D.edgeSet).toFinset, W.edges (K e) = e.val) ∧
    u ∈ strictOrderedSimplex s l ∧
    (∀ e : (Set.toFinite D.edgeSet).toFinset, binOf (u (K e)) = ℓ e)

/-! ### Part 2: Step 1 of Lemma `l:walkintegral` — Pointwise kept-gap bound via `l:lags` + AM–GM -/

/-- For a monotone vector `v : Fin n → ℝ`, `orderedGapProd (List.ofFn v)` equals the product of
the `n - 1` successive differences `v (p + 1) - v p`. -/
lemma orderedGapProd_ofFn_eq_prod :
    ∀ {n : ℕ} (v : Fin n → ℝ), Monotone v →
      orderedGapProd (List.ofFn v) =
        ∏ p : Fin (n - 1), (v ⟨p.val + 1, by omega⟩ - v ⟨p.val, by omega⟩) := by
  intro n
  induction n with
  | zero => intro v _; simp [orderedGapProd]
  | succ n ih =>
    cases n with
    | zero => intro v _; simp [orderedGapProd]
    | succ k =>
      intro v hv
      have hof : List.ofFn v = v 0 :: v 1 :: List.ofFn (fun i : Fin k => v i.succ.succ) := by
        simp [List.ofFn_succ]
      have hof_tail : List.ofFn (fun i : Fin (k + 1) => v i.succ) =
          v 1 :: List.ofFn (fun i : Fin k => v i.succ.succ) := by
        simp [List.ofFn_succ]
      rw [hof, orderedGapProd, ← hof_tail]
      have h01 : 0 ≤ v 1 - v 0 := sub_nonneg.mpr (hv (by exact Fin.zero_le _))
      rw [abs_of_nonneg h01, ih (fun i => v i.succ) (fun a b hab => hv (Fin.succ_le_succ_iff.mpr hab))]
      have hprod : (∏ p : Fin (k + 1), (v ⟨p.val + 1, by omega⟩ - v ⟨p.val, by omega⟩)) =
          (v 1 - v 0) * ∏ p : Fin k, (v ⟨p.val + 2, by omega⟩ - v ⟨p.val + 1, by omega⟩) := by
        rw [Fin.prod_univ_succ]
        rfl
      exact (congrArg (fun x => (v 1 - v 0) * x) (Eq.refl _)).trans hprod.symm
      

/-- Telescoping bound: for a monotone vector `v : Fin n → ℝ` with values in `[0, T]`, the sum of
its `n - 1` successive differences is at most `T`. -/
lemma sum_gaps_ofFn_le {n : ℕ} (v : Fin n → ℝ) (hv : Monotone v) {T : ℝ} (hT : 0 ≤ T)
    (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, v i ≤ T) :
    ∑ p : Fin (n - 1), (v ⟨p.val + 1, by omega⟩ - v ⟨p.val, by omega⟩) ≤ T := by
  cases n with
  | zero => simp [hT]
  | succ k =>
    have htele : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
        ∑ p : Fin m, (f p.succ - f p.castSucc) = f (Fin.last m) - f 0 := by
      intro m
      induction m with
      | zero => intro f; simp
      | succ m ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hih := ih (fun i => f i.castSucc)
        have hcongr : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
            ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) := rfl
        rw [hcongr, hih]
        change f (Fin.last m).castSucc - f 0 + (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) =
          f (Fin.last (m + 1)) - f 0
        ring
    have heq : (∑ p : Fin k, (v ⟨p.val + 1, by omega⟩ - v ⟨p.val, by omega⟩)) =
        ∑ p : Fin k, (v p.succ - v p.castSucc) := rfl
    apply heq.le.trans; rw [htele k v]
    linarith [h0 0, h1 (Fin.last k)]

/-- The `min(R, m)` shortest gap indices of `d : Fin m → ℝ`. -/
noncomputable def shortestGapSet (R m : ℕ) (d : Fin m → ℝ) : Finset (Fin m) :=
  (Finset.univ.filter fun i : Fin m => i.val < min R m).image (Tuple.sort d)

lemma card_shortestGapSet (R m : ℕ) (d : Fin m → ℝ) :
    (shortestGapSet R m d).card = min R m := by
  unfold shortestGapSet
  rw [Finset.card_image_of_injective _ (Tuple.sort d).injective]
  have hbij : (Finset.univ.filter fun i : Fin m => i.val < min R m).card = min R m := by
    let e : Fin (min R m) ≃ {i : Fin m // i.val < min R m} :=
      { toFun := fun j => ⟨⟨j.val, lt_of_lt_of_le j.isLt (min_le_right R m)⟩, j.isLt⟩
        invFun := fun i => ⟨i.val.val, i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : (Finset.univ.filter fun i : Fin m => i.val < min R m).card =
        Fintype.card {i : Fin m // i.val < min R m} := by
      rw [Fintype.card_subtype]
    rw [h1, ← Fintype.card_congr e, Fintype.card_fin]
  exact hbij

lemma card_compl_shortestGapSet (R n : ℕ) (d : Fin (n - 1) → ℝ) :
    (Finset.univ \ shortestGapSet R (n - 1) d).card = walkJn R n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_shortestGapSet]
  unfold walkJn
  omega

/-- **Step 1 of Lemma `l:walkintegral`** (`Coulomb_R3_readable.tex`, lines 3150–3156):
Pointwise kept-gap bound on `[0, s]^{D_e}` (`0 ≤ s ≤ T`) combining `lemma_2_10_lags`
(`Section2/Sync.lean`) in both copies on the `min(R, n - 1)` shortest gaps with
`prod_remaining_gaps_le_walkLn` (AM–GM) on the remaining `J_n` gaps:
`sortedKeptGapProd D_e t ≤ (max 1 T)^R * L_n(T) * √(b(D) b̃(D)) * ∏_{e ∈ D_e} √(a_e(t_e) ã_e(t_e))`. -/
theorem sortedKeptGapProd_le_lags_amgm
    (D : G.Subgraph) (R : ℕ) {M_cap s T : ℝ} (hM : 1 ≤ M_cap) (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (w w_tilde : Sym2 V → ℝ)
    (hw : ∀ e ∈ D.edgeSet, 0 ≤ w e) (hwt : ∀ e ∈ D.edgeSet, 0 ≤ w_tilde e)
    (U U_tilde : Finset (Sym2 V))
    (hU_sub : U ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hUt_sub : U_tilde ⊆ (Set.toFinite D.edgeSet).toFinset)
    (h_e τ_e h_et τ_et : Sym2 V → ℝ)
    (hh : ∀ e ∈ U, 0 < h_e e) (hht : ∀ e ∈ U_tilde, 0 < h_et e)
    (t : (Set.toFinite D.edgeSet).toFinset → ℝ)
    (ht : ∀ e, t e ∈ Set.Icc 0 s)
    (hrx1 : let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap w D * ∏ e ∈ U, (1 + |s_ext e - τ_e e| / h_e e))
    (hrx2 : let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap w_tilde D * ∏ e ∈ U_tilde, (1 + |s_ext e - τ_et e| / h_et e)) :
    sortedKeptGapProd (Set.toFinite D.edgeSet).toFinset t ≤
      (max 1 T) ^ R * walkLn R (Set.toFinite D.edgeSet).toFinset.card T *
        Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e : (Set.toFinite D.edgeSet).toFinset,
          Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e)) := by
  let D_e := (Set.toFinite D.edgeSet).toFinset
  set eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
  set vals : Fin D_e.card → ℝ := fun i => t (eFin i)
  set sv : Fin D_e.card → ℝ := vals ∘ Tuple.sort vals
  have hsv_mono : Monotone sv := Tuple.monotone_sort vals
  set d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
  set J : Finset (Fin (D_e.card - 1)) := shortestGapSet R (D_e.card - 1) d
  set s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
  have hT0 : 0 ≤ T := hs0.trans hsT
  have hd_nn : ∀ p : Fin (D_e.card - 1), 0 ≤ d p := fun p =>
    sub_nonneg.mpr (hsv_mono (Nat.le_succ p.val))
  have hsv_bounds : ∀ i : Fin D_e.card, 0 ≤ sv i ∧ sv i ≤ T := fun i =>
    ⟨(ht _).1, (ht _).2.trans hsT⟩
  have hd_le_T : ∀ p : Fin (D_e.card - 1), d p ≤ T := fun p => by
    have h1 := (hsv_bounds ⟨p.val, by omega⟩).1
    have h2 := (hsv_bounds ⟨p.val + 1, by omega⟩).2
    dsimp only [d]; linarith
  have hM_pos : 0 < M_cap := lt_of_lt_of_le zero_lt_one hM
  -- Invoke `lemma_2_10_lags` in both copies!
  have hlags1 : (∏ p ∈ J, min 1 (M_cap * d p)) ≤
      capFactor M_cap w D * ∏ e ∈ U, (1 + |s_ext e - τ_e e| / h_e e) :=
    hrx1
  have hlags2 : (∏ p ∈ J, min 1 (M_cap * d p)) ≤
      capFactor M_cap w_tilde D * ∏ e ∈ U_tilde, (1 + |s_ext e - τ_et e| / h_et e) :=
    hrx2
  -- Rewrite the `U` and `U_tilde` products as products of `aFac` over `D_e`
  have hA1_eq : (∏ e ∈ U, (1 + |s_ext e - τ_e e| / h_e e)) =
      ∏ e : D_e, aFac U h_e τ_e e.val (t e) := by
    trans (∏ e ∈ D_e, aFac U h_e τ_e e (s_ext e))
    · symm
      rw [← Finset.prod_subset hU_sub (fun e _ he => by simp [aFac, he])]
      exact Finset.prod_congr rfl fun e he => by simp [aFac, he]
    · rw [← Finset.prod_coe_sort D_e (fun e => aFac U h_e τ_e e (s_ext e))]
      exact Finset.prod_congr rfl fun e _ => by simp [s_ext,e.2]
      
        
  have hA2_eq : (∏ e ∈ U_tilde, (1 + |s_ext e - τ_et e| / h_et e)) =
      ∏ e : D_e, aFac U_tilde h_et τ_et e.val (t e) := by
    trans (∏ e ∈ D_e, aFac U_tilde h_et τ_et e (s_ext e))
    · symm
      rw [← Finset.prod_subset hUt_sub (fun e _ he => by simp [aFac, he])]
      refine Finset.prod_congr rfl fun e he => by simp [aFac, he]
    · rw [← Finset.prod_coe_sort D_e (fun e => aFac U_tilde h_et τ_et e (s_ext e))]
      refine Finset.prod_congr rfl fun e _ => by simp [s_ext, e.2]
  rw [hA1_eq] at hlags1
  rw [hA2_eq] at hlags2
  -- Bound `∏ p ∈ J, d p ≤ (max 1 T)^R * ∏ p ∈ J, min 1 (M_cap * d p)`
  have hmax_ge1 : 1 ≤ max (1 : ℝ) T := le_max_left 1 T
  have hJ_le_min : (∏ p ∈ J, d p) ≤ (max 1 T) ^ R * ∏ p ∈ J, min 1 (M_cap * d p) := by
    have hpt : ∀ p ∈ J, d p ≤ max 1 T * min 1 (M_cap * d p) := by
      intro p _
      by_cases h1 : M_cap * d p ≤ 1
      · rw [min_eq_right h1]
        calc d p = 1 * d p := (one_mul _).symm
          _ ≤ M_cap * d p := mul_le_mul_of_nonneg_right hM (hd_nn p)
          _ = 1 * (M_cap * d p) := (one_mul _).symm
          _ ≤ max 1 T * (M_cap * d p) :=
              mul_le_mul_of_nonneg_right hmax_ge1 (mul_nonneg hM_pos.le (hd_nn p))
      · push Not at h1
        rw [min_eq_left h1.le, mul_one]
        exact (hd_le_T p).trans (le_max_right 1 T)
    have h1 : (∏ p ∈ J, d p) ≤ ∏ p ∈ J, (max 1 T * min 1 (M_cap * d p)) :=
      Finset.prod_le_prod₀ (fun p _ => hd_nn p) hpt
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hJcard : J.card ≤ R := by rw [card_shortestGapSet]; exact min_le_left _ _
    have hpow : (max 1 T) ^ J.card ≤ (max 1 T) ^ R := pow_le_pow_right₀ hmax_ge1 hJcard
    have hmin_nn : 0 ≤ ∏ p ∈ J, min 1 (M_cap * d p) :=
      Finset.prod_nonneg fun p _ => le_min zero_le_one (mul_nonneg hM_pos.le (hd_nn p))
    exact h1.trans (mul_le_mul_of_nonneg_right hpow hmin_nn)
  -- Bound `∏ p ∈ J, min 1 (M_cap * d p)` via geometric mean of `hlags1` and `hlags2`
  have hA1_nn : 0 ≤ ∏ e : D_e, aFac U h_e τ_e e.val (t e) :=
    Finset.prod_nonneg fun e _ => zero_le_one.trans (one_le_aFac hh e.val (t e))
  have hA2_nn : 0 ≤ ∏ e : D_e, aFac U_tilde h_et τ_et e.val (t e) :=
    Finset.prod_nonneg fun e _ => zero_le_one.trans (one_le_aFac hht e.val (t e))
  have hb1_nn : 0 ≤ capFactor M_cap w D := (capFactor_pos M_cap w D).le
  have hb2_nn : 0 ≤ capFactor M_cap w_tilde D := (capFactor_pos M_cap w_tilde D).le
  have hmin_nn : 0 ≤ ∏ p ∈ J, min 1 (M_cap * d p) :=
    Finset.prod_nonneg fun p _ => le_min zero_le_one (mul_nonneg hM_pos.le (hd_nn p))
  have hgm : (∏ p ∈ J, min 1 (M_cap * d p)) ≤
      Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e : D_e, Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e)) := by
    have hsq : (∏ p ∈ J, min 1 (M_cap * d p)) ^ 2 ≤
        (capFactor M_cap w D * capFactor M_cap w_tilde D) *
          ((∏ e : D_e, aFac U h_e τ_e e.val (t e)) * ∏ e : D_e, aFac U_tilde h_et τ_et e.val (t e)) := by
      have hmul := mul_le_mul hlags1 hlags2 hmin_nn (mul_nonneg hb1_nn hA1_nn)
      nlinarith [sq (∏ p ∈ J, min 1 (M_cap * d p))]
    have hsqrt_prod :
        Real.sqrt ((∏ e : D_e, aFac U h_e τ_e e.val (t e)) *
            ∏ e : D_e, aFac U_tilde h_et τ_et e.val (t e)) =
        ∏ e : D_e, Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e)) := by
      rw [← Finset.prod_mul_distrib]
      have hnonneg : ∀ e : D_e, 0 ≤ aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e) :=
        fun e => mul_nonneg (zero_le_one.trans (one_le_aFac hh e.val (t e)))
          (zero_le_one.trans (one_le_aFac hht e.val (t e)))
      have hsq_eq : (∏ e : D_e, Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e))) ^ 2 =
          ∏ e : D_e, aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun e _ => Real.sq_sqrt (hnonneg e)
      rw [← hsq_eq, Real.sqrt_sq (Finset.prod_nonneg fun e _ => Real.sqrt_nonneg _)]
    rw [← hsqrt_prod, ← Real.sqrt_mul (mul_nonneg hb1_nn hb2_nn), ← Real.sqrt_sq hmin_nn]
    exact Real.sqrt_le_sqrt hsq
  -- Bound the remaining `J_n` gaps via `prod_remaining_gaps_le_walkLn` (AM–GM)
  have hrem_sum : ∑ p ∈ Finset.univ \ J, d p ≤ T := by
    calc ∑ p ∈ Finset.univ \ J, d p
        ≤ ∑ p : Fin (D_e.card - 1), d p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hd_nn p
      _ ≤ T := sum_gaps_ofFn_le sv hsv_mono hT0 (fun i => (hsv_bounds i).1) (fun i => (hsv_bounds i).2)
  have hrem : (∏ p ∈ Finset.univ \ J, d p) ≤ walkLn R D_e.card T :=
    prod_remaining_gaps_le_walkLn R D_e.card hT0 (Finset.univ \ J)
      (card_compl_shortestGapSet R D_e.card d) d (fun p _ => hd_nn p) hrem_sum
  -- Combine!
  change orderedGapProd (List.ofFn sv) ≤ _
  rw [orderedGapProd_ofFn_eq_prod sv hsv_mono]
  have hsplit : (∏ p : Fin (D_e.card - 1), d p) = (∏ p ∈ J, d p) * ∏ p ∈ Finset.univ \ J, d p := by
    rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
  rw [hsplit]
  have hJ_bd : (∏ p ∈ J, d p) ≤
      (max 1 T) ^ R *
        (Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
          ∏ e : D_e, Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e))) :=
    hJ_le_min.trans (mul_le_mul_of_nonneg_left hgm (pow_nonneg (by positivity) R))
  have hrem_nn : 0 ≤ ∏ p ∈ Finset.univ \ J, d p := Finset.prod_nonneg fun p _ => hd_nn p
  have h1 := mul_le_mul hJ_bd hrem hrem_nn (by positivity)
  linarith [show (max 1 T) ^ R *
      (Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e : D_e, Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e))) *
      walkLn R D_e.card T =
      (max 1 T) ^ R * walkLn R D_e.card T *
        Real.sqrt (capFactor M_cap w D * capFactor M_cap w_tilde D) *
        ∏ e : D_e, Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e)) by ring]

/-! ### Part 3: Step 2 of Lemma `l:walkintegral` — Width-mixing, `2^n` expansion, and Cauchy–Schwarz -/

/-- Pointwise inequality on `U ∪ Ũ` (`Coulomb_R3_readable.tex`, line 3159):
`√(a_e(x) ã_e(x)) ≤ 1_U(e) a_e(x) + 1_Ũ(e) ã_e(x)` whenever `e ∈ U ∪ Ũ`. -/
lemma sqrt_aFac_mul_le {U U_tilde : Finset (Sym2 V)} {h_e τ_e h_et τ_et : Sym2 V → ℝ}
    (hh : ∀ e ∈ U, 0 < h_e e) (hht : ∀ e ∈ U_tilde, 0 < h_et e)
    {e : Sym2 V} (he : e ∈ U ∪ U_tilde) (x : ℝ) :
    Real.sqrt (aFac U h_e τ_e e x * aFac U_tilde h_et τ_et e x) ≤
      (if e ∈ U then aFac U h_e τ_e e x else 0) +
      (if e ∈ U_tilde then aFac U_tilde h_et τ_et e x else 0) := by
  have ha1 : 1 ≤ aFac U h_e τ_e e x := one_le_aFac hh e x
  have hat1 : 1 ≤ aFac U_tilde h_et τ_et e x := one_le_aFac hht e x
  by_cases h1 : e ∈ U <;> by_cases h2 : e ∈ U_tilde
  · simp only [h1, h2, ↓reduceIte]
    have hsq : aFac U h_e τ_e e x * aFac U_tilde h_et τ_et e x ≤
        (aFac U h_e τ_e e x + aFac U_tilde h_et τ_et e x) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  · simp only [h1, h2, ↓reduceIte, add_zero, aFac, mul_one]
    have hsq : 1 + |x - τ_e e| / h_e e ≤ (1 + |x - τ_e e| / h_e e) ^ 2 := by
      have : 1 ≤ 1 + |x - τ_e e| / h_e e := by simpa [aFac, h1] using ha1
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by
      have : 1 ≤ 1 + |x - τ_e e| / h_e e := by simpa [aFac, h1] using ha1
      linarith))
  · simp only [h1, h2, ↓reduceIte, zero_add, aFac, one_mul]
    have hsq : 1 + |x - τ_et e| / h_et e ≤ (1 + |x - τ_et e| / h_et e) ^ 2 := by
      have : 1 ≤ 1 + |x - τ_et e| / h_et e := by simpa [aFac, h2] using hat1
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by
      have : 1 ≤ 1 + |x - τ_et e| / h_et e := by simpa [aFac, h2] using hat1
      linarith))
  · exfalso
    rcases Finset.mem_union.mp he with h | h <;> contradiction

/-- **Genuine `2^n` combinatorial multiplicity expansion** (Step 2 of `l:walkintegral`, line 3164):
Expanding `(∏_{e ∈ E_exc} ∑_l w_{e, l}) * (∑_{ℓ_g ∈ RealizedGood} ∏_{e ∈ E_good} (w_{e, ℓ_g(e)} + w_{e, ℓ_g(e)-1}))`
produces stamp lists `ℓ : D_e → Fin m` with arbitrary stamps on `E_exc` and current or preceding
stamps on `E_good`, each occurring with multiplicity at most `2^{|E_good|} ≤ 2^{|D_e|}`.
Whenever every such expanded stamp list satisfies `stampVariation ≤ C_star`, the product is
bounded by `2^{|D_e|} * ∑_{ℓ : stampVariation ≤ C_star} ∏_{e ∈ D_e} w_{e, ℓ(e)}`. -/
theorem expand_shifted_stamps_le
    {m : ℕ} (hm : 0 < m) (D : G.Subgraph)
    (E_exc : Finset (Sym2 V)) (hE_exc_sub : E_exc ⊆ (Set.toFinite D.edgeSet).toFinset)
    (RealizedGood : Finset (((Set.toFinite D.edgeSet).toFinset \ E_exc : Finset (Sym2 V)) → Fin m))
    (w_blk : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ w_blk e l)
    (C_star : ℝ)
    (hvalid : ∀ ℓ_g ∈ RealizedGood, ∀ ℓ : (Set.toFinite D.edgeSet).toFinset → Fin m,
      (∀ e : ((Set.toFinite D.edgeSet).toFinset \ E_exc : Finset (Sym2 V)),
        ℓ ⟨e.val, Finset.sdiff_subset e.2⟩ = ℓ_g e ∨
        (0 < (ℓ_g e).val ∧ (ℓ ⟨e.val, Finset.sdiff_subset e.2⟩).val + 1 = (ℓ_g e).val)) →
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star) :
    (∏ e ∈ E_exc, ∑ l : Fin m, w_blk e l) *
      (∑ ℓ_g ∈ RealizedGood,
        ∏ e : ((Set.toFinite D.edgeSet).toFinset \ E_exc : Finset (Sym2 V)),
          (w_blk e.val (ℓ_g e) + prevWeight w_blk e.val (ℓ_g e))) ≤
    (2 : ℝ) ^ (Set.toFinite D.edgeSet).toFinset.card *
      ∑ ℓ ∈ (Finset.univ.filter fun ℓ : (Set.toFinite D.edgeSet).toFinset → Fin m =>
          stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
        ∏ e : (Set.toFinite D.edgeSet).toFinset, w_blk e.val (ℓ e) := by
  let D_e := (Set.toFinite D.edgeSet).toFinset
  let E_good := D_e \ E_exc
  -- Expand `∏_{e ∈ E_exc} ∑_l w_{e, l} = ∑_{ℓ_e : E_exc → Fin m} ∏_{e : E_exc} w_{e, ℓ_e e}`
  have hexp_exc : (∏ e ∈ E_exc, ∑ l : Fin m, w_blk e l) =
      ∑ ℓ_e : E_exc → Fin m, ∏ e : E_exc, w_blk e.val (ℓ_e e) := by
    rw [← Finset.prod_coe_sort E_exc (fun e => ∑ l : Fin m, w_blk e l), Fintype.prod_sum]
  -- Expand `∏_{e : E_good} (w(ℓ_g e) + prevWeight(ℓ_g e))` as a sum over `b : E_good → Bool`
  have hexp_good : ∀ ℓ_g : E_good → Fin m,
      (∏ e : E_good, (w_blk e.val (ℓ_g e) + prevWeight w_blk e.val (ℓ_g e))) =
      ∑ b : E_good → Bool,
        ∏ e : E_good, if b e then prevWeight w_blk e.val (ℓ_g e) else w_blk e.val (ℓ_g e) := by
    intro ℓ_g
    have hsum_bool : ∀ e : E_good,
        w_blk e.val (ℓ_g e) + prevWeight w_blk e.val (ℓ_g e) =
        ∑ bit : Bool, if bit then prevWeight w_blk e.val (ℓ_g e) else w_blk e.val (ℓ_g e) := by
      intro e; simp [add_comm]
    simp_rw [hsum_bool]
    rw [Fintype.prod_sum]
  -- Index set of all expanded triples `T = (ℓ_e, ℓ_g, b)` with `ℓ_g ∈ RealizedGood` and valid shift
  let Triples : Finset ((E_exc → Fin m) × (E_good → Fin m) × (E_good → Bool)) :=
    (Finset.univ ×ˢ (RealizedGood ×ˢ Finset.univ)).filter fun t =>
      ∀ e : E_good, t.2.2 e = true → 0 < (t.2.1 e).val
  -- Map each valid triple `t = (ℓ_e, ℓ_g, b) ∈ Triples` to its combined stamp list `combine t : D_e → Fin m`
  let combine : ((E_exc → Fin m) × (E_good → Fin m) × (E_good → Bool)) → (D_e → Fin m) :=
    fun t e =>
      if h : e.val ∈ E_exc then t.1 ⟨e.val, h⟩
      else
        let eg : E_good := ⟨e.val, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
        if hb : t.2.2 eg = true then
          if hpos : 0 < (t.2.1 eg).val then ⟨(t.2.1 eg).val - 1, by omega⟩ else ⟨0, hm⟩
        else t.2.1 eg
  -- Rewrite the LHS as `∑ t ∈ Triples, ∏ e : D_e, w_blk e.val (combine t e)`
  have hlhs_eq :
      (∏ e ∈ E_exc, ∑ l : Fin m, w_blk e l) *
        (∑ ℓ_g ∈ RealizedGood,
          ∏ e : E_good, (w_blk e.val (ℓ_g e) + prevWeight w_blk e.val (ℓ_g e))) =
      ∑ t ∈ Triples, ∏ e : D_e, w_blk e.val (combine t e) := by
    rw [hexp_exc]
    simp_rw [hexp_good]
    rw [Finset.sum_mul_sum]
    -- Flatten nested sums into `(Finset.univ ×ˢ (RealizedGood ×ˢ Finset.univ))`
    have hflat : (∑ ℓ_e : E_exc → Fin m, ∑ ℓ_g ∈ RealizedGood,
        (∏ e : E_exc, w_blk e.val (ℓ_e e)) *
          ∑ b : E_good → Bool, ∏ e : E_good, if b e then prevWeight w_blk e.val (ℓ_g e) else w_blk e.val (ℓ_g e)) =
      ∑ t ∈ (Finset.univ ×ˢ (RealizedGood ×ˢ Finset.univ) :
          Finset ((E_exc → Fin m) × (E_good → Fin m) × (E_good → Bool))),
        (∏ e : E_exc, w_blk e.val (t.1 e)) *
          ∏ e : E_good, if t.2.2 e then prevWeight w_blk e.val (t.2.1 e) else w_blk e.val (t.2.1 e) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun ℓ_e _ => ?_
      rw [Finset.sum_product]
    rw [hflat]
    -- Restrict from all triples to `Triples` (vanishing triples have a `prevWeight` at `l = 0` which is `0`)
    rw [← Finset.sum_subset (show Triples ⊆ Finset.univ ×ˢ (RealizedGood ×ˢ Finset.univ) from Finset.filter_subset _ _)]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hvalid_b : ∀ e : E_good, t.2.2 e = true → 0 < (t.2.1 e).val := (Finset.mem_filter.mp ht).2
      -- Combine the `E_exc` and `E_good` products into `∏ e : D_e, w_blk e.val (combine t e)`
      trans ∏ e ∈ D_e, if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1
      swap
      · rw [← Finset.prod_coe_sort D_e (fun e => if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1)]
        exact Finset.prod_congr rfl fun e _ => by simp [e.2]
      have hsplit_prod : (∏ e ∈ D_e, if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1) =
          (∏ e ∈ E_exc, if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1) *
          (∏ e ∈ E_good, if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1) := by
        rw [← Finset.prod_sdiff hE_exc_sub, mul_comm]
      rw [hsplit_prod]
      congr 1
      · rw [← Finset.prod_coe_sort E_exc (fun e => if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1)]
        refine Finset.prod_congr rfl fun e _ => ?_
        have heD : e.val ∈ D_e := hE_exc_sub e.2
        simp only [heD, ↓reduceDIte, combine, e.2]
      · rw [← Finset.prod_coe_sort E_good (fun e => if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1)]
        refine Finset.prod_congr rfl fun e _ => ?_
        have heD : e.val ∈ D_e := Finset.sdiff_subset e.2
        have hnot : e.val ∉ E_exc := (Finset.mem_sdiff.mp e.2).2
        simp only [heD, ↓reduceDIte, combine, hnot]
        by_cases hb : t.2.2 e = true
        · have hpos := hvalid_b e hb
          simp [hb, prevWeight, hpos]
        · simp [hb]
    · intro t _ ht_not
      have hex : ∃ e : E_good, t.2.2 e = true ∧ ¬ (0 < (t.2.1 e).val) := by
        by_contra hall; push Not at hall
        exact ht_not (Finset.mem_filter.mpr ⟨‹_›, hall⟩)
      rcases hex with ⟨e₀, hb₀, hpos₀⟩
      have hzero : (∏ e : E_good, if t.2.2 e then prevWeight w_blk e.val (t.2.1 e) else w_blk e.val (t.2.1 e)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
        simp [hb₀, prevWeight, hpos₀]
      rw [hzero, mul_zero]
  rw [hlhs_eq]
  -- Every `t ∈ Triples` maps into `GoodStamps`!
  let GoodStamps : Finset (D_e → Fin m) :=
    Finset.univ.filter fun ℓ : D_e → Fin m => stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star
  have hmaps : ∀ t ∈ Triples, combine t ∈ GoodStamps := by
    intro t ht
    have ht_mem := Finset.mem_filter.mp ht
    have hlg : t.2.1 ∈ RealizedGood := (Finset.mem_product.mp (Finset.mem_product.mp ht_mem.1).2).1
    have hvalid_b := ht_mem.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid t.2.1 hlg (combine t) fun e => ?_⟩
    have hnot : e.val ∉ E_exc := (Finset.mem_sdiff.mp e.2).2
    dsimp only [combine]
    simp only [hnot, ↓reduceDIte]
    have eta : (⟨e.val, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset e.2,hnot⟩⟩ : E_good) = e := rfl
    simp only [eta]
    by_cases hb : t.2.2 e = true
    · right
      have hpos := hvalid_b e hb
      simp only [hb, hpos, ↓reduceDIte]
      exact ⟨trivial, by omega⟩
    · left
      simp [hb]
  -- Group fiberwise over `ℓ ∈ GoodStamps`; each fiber has cardinality ≤ `2^{|E_good|} ≤ 2^{|D_e|}`!
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hfib_val : ∀ t ∈ Triples.filter (fun t => combine t = ℓ),
      (∏ e : D_e, w_blk e.val (combine t e)) = ∏ e : D_e, w_blk e.val (ℓ e) := by
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [Finset.sum_congr rfl hfib_val, Finset.sum_const, nsmul_eq_mul]
  -- Bound fiber cardinality by `2^{|E_good|} ≤ 2^{|D_e|}` via injectivity of `t ↦ t.2.2 : E_good → Bool`!
  have hfib_card : (Triples.filter fun t => combine t = ℓ).card ≤ 2 ^ D_e.card := by
    have hinj : Set.InjOn (fun t : (E_exc → Fin m) × (E_good → Fin m) × (E_good → Bool) => t.2.2)
        ((Triples.filter fun t => combine t = ℓ : Finset _) : Set _) := by
      intro t₁ ht₁ t₂ ht₂ hbEq
      change t₁.2.2 = t₂.2.2 at hbEq
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      have hcomb : combine t₁ = combine t₂ := ht₁.2.trans ht₂.2.symm
      have h1 : t₁.1 = t₂.1 := by
        funext e
        have h := congrFun hcomb ⟨e.val, hE_exc_sub e.2⟩
        simpa [combine, e.2] using h
      have h2 : t₁.2.1 = t₂.2.1 := by
        funext e
        have h := congrFun hcomb ⟨e.val, Finset.sdiff_subset e.2⟩
        have hnot : e.val ∉ E_exc := (Finset.mem_sdiff.mp e.2).2
        have eta : (⟨e.val, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset e.2,hnot⟩⟩ : E_good) = e := rfl
        simp only [combine, hnot, ↓reduceDIte,eta] at h
        by_cases hb : t₁.2.2 e = true
        · have hb2 : t₂.2.2 e = true := by rw [← hbEq]; exact hb
          have hp1 : 0 < (t₁.2.1 e).val := (Finset.mem_filter.mp ht₁.1).2 e hb
          have hp2 : 0 < (t₂.2.1 e).val := (Finset.mem_filter.mp ht₂.1).2 e hb2
          simp only [hb, hb2, hp1, hp2, ↓reduceDIte] at h
          have hv := congrArg Fin.val h
          simp only [Fin.val_mk] at hv; exact Fin.ext (by omega)
        · have hb2 : ¬ (t₂.2.2 e = true) := by rw [← hbEq]; exact hb
          simpa [hb, hb2] using h
      exact Prod.ext h1 (Prod.ext h2 hbEq)
    calc (Triples.filter fun t => combine t = ℓ).card
        = ((Triples.filter fun t => combine t = ℓ).image fun t => t.2.2).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (E_good → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ E_good.card := by simp [Fintype.card_fun, Fintype.card_bool]
      _ ≤ 2 ^ D_e.card := Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card Finset.sdiff_subset)
  have hcast : (((Triples.filter fun t => combine t = ℓ).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ D_e.card := by
    exact_mod_cast hfib_card
  exact mul_le_mul_of_nonneg_right hcast (Finset.prod_nonneg fun e _ => hw e.val (ℓ e))

/-- **Step 2 of Lemma `l:walkintegral`**:
Integrating the kept-time bound over `{t ∈ [0, s]^{D_e} | (fun e => binOf (t e)) ∈ RealizedBins}`
using `sortedKeptGapProd_le_lags_amgm`, `lintegral_pi_prod`, `(eq:widthmix)` on `E_exc = U ∪ Ũ`,
`(eq:secant)` on `D_e \ E_exc`, Cauchy–Schwarz (`sum_sqrt_mul_le_sqrt_mul_sum`),
`expand_shifted_stamps_le`, `lemma_3_1_walkshape_bounded`, and `stampVariation_change_set_le`! -/
theorem kept_integral_step2_bound
    {m R M m₁ : ℕ} (hm : 0 < m)
    (D : G.Subgraph) (Reg : Set (Sym2 V))
    (hmatch : IsMatching (fun e₁ e₂ : Sym2 V => e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)
      (D.edgeSet \ Reg))
    (hR : (Set.toFinite D.edgeSet).toFinset.card + 1 ≤ (Set.toFinite D.verts).toFinset.card + R)
    (hn : (Set.toFinite D.edgeSet).toFinset.card ≤ 200 * m)
    {M_cap s T A₀ L_val C_mix C_sec C_star : ℝ}
    (hM : 1 ≤ M_cap) (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hA₀ : 0 < A₀) (hL : 0 < L_val) (hCmix : 0 ≤ C_mix) (hCsec : 0 < C_sec)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (binOf : ℝ → Fin m) (hbin_meas : Measurable binOf)
    (hbin_mono : ∀ x y, x ∈ Set.Icc 0 s → y ∈ Set.Icc 0 s → x ≤ y → binOf x ≤ binOf y)
    (w_blk w_tilde_blk : Sym2 V → Fin m → ℝ)
    (hw_blk : ∀ e l, 0 ≤ w_blk e l) (hwt_blk : ∀ e l, 0 ≤ w_tilde_blk e l)
    (U U_tilde : Finset (Sym2 V))
    (hU_sub : U ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hUt_sub : U_tilde ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hCstar : 409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 2 * ((U ∪ U_tilde).card : ℝ) ≤ C_star)
    (h_e τ_e h_et τ_et : Sym2 V → ℝ)
    (hh : ∀ e ∈ U, 0 < h_e e) (hht : ∀ e ∈ U_tilde, 0 < h_et e)
    -- Product estimate of `l:lags` for all kept time tuples `t ∈ [0, s]^{D_e}`
    (hrx1 : ∀ t : (Set.toFinite D.edgeSet).toFinset → ℝ, (∀ e, t e ∈ Set.Icc 0 s) →
      let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap (fun e => ∑ l : Fin m, w_blk e l) D * ∏ e ∈ U, (1 + |s_ext e - τ_e e| / h_e e))
    (hrx2 : ∀ t : (Set.toFinite D.edgeSet).toFinset → ℝ, (∀ e, t e ∈ Set.Icc 0 s) →
      let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap (fun e => ∑ l : Fin m, w_tilde_blk e l) D * ∏ e ∈ U_tilde, (1 + |s_ext e - τ_et e| / h_et e))
    -- Width-mixing bound `(eq:widthmix)` on `e ∈ U ∪ Ũ`
    (hwidthmix : ∀ e ∈ U ∪ U_tilde,
      (∫⁻ x in Set.Icc 0 s, k e x * ENNReal.ofReal
          ((if e ∈ U then aFac U h_e τ_e e x else 0) +
           (if e ∈ U_tilde then aFac U_tilde h_et τ_et e x else 0))) ≤
        ENNReal.ofReal (C_mix * Real.sqrt ((∑ l : Fin m, w_blk e l) * (∑ l : Fin m, w_tilde_blk e l))))
    -- Secant bound `(eq:secant)` on `e ∈ D_e \ (U ∪ Ũ)` and every bin `l : Fin m`
    (hsecant : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset \ (U ∪ U_tilde), ∀ l : Fin m,
      (∫⁻ x in Set.Icc 0 s ∩ binOf ⁻¹' {l}, k e x) ≤
        ENNReal.ofReal (C_sec * A₀ * L_val *
          Real.sqrt ((w_blk e l + prevWeight w_blk e l) *
                     (w_tilde_blk e l + prevWeight w_tilde_blk e l)))) :
    let D_e := (Set.toFinite D.edgeSet).toFinset
    let w_tot := fun e => ∑ l : Fin m, w_blk e l
    let w_tilde_tot := fun e => ∑ l : Fin m, w_tilde_blk e l
    (∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
          IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))},
        (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)) ≤
      ENNReal.ofReal (
        (max 1 T) ^ R * walkLn R D_e.card T *
        (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card *
        (2 * C_sec * A₀ * L_val) ^ D_e.card *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) := by
  intro D_e w_tot w_tilde_tot
  set E_exc : Finset (Sym2 V) := U ∪ U_tilde
  set E_good : Finset (Sym2 V) := D_e \ E_exc
  have hE_exc_sub : E_exc ⊆ D_e := Finset.union_subset hU_sub hUt_sub
  have hw_tot_nn : ∀ e ∈ D.edgeSet, 0 ≤ w_tot e := fun e _ =>
    Finset.sum_nonneg fun l _ => hw_blk e l
  have hwt_tot_nn : ∀ e ∈ D.edgeSet, 0 ≤ w_tilde_tot e := fun e _ =>
    Finset.sum_nonneg fun l _ => hwt_blk e l
  have hT0 : 0 ≤ T := hs0.trans hsT
  -- Constant prefactor from Step 1
  set b_prod : ℝ := Real.sqrt (capFactor M_cap w_tot D * capFactor M_cap w_tilde_tot D)
  set pre1 : ℝ := (max 1 T) ^ R * walkLn R D_e.card T * b_prod
  have hpre1_nn : 0 ≤ pre1 :=
    mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left 1 T)) R)
      (walkLn_nonneg R D_e.card hT0)) (Real.sqrt_nonneg _)
  -- Define `RealizedGood : Finset (E_good → Fin m)` = projections of walk-realized bins onto `E_good`
  let RealizedGood : Finset (E_good → Fin m) :=
    Finset.univ.filter fun ℓ_g : E_good → Fin m =>
      ∃ ℓ : D_e → Fin m, IsWalkRealized G D Reg m₁ M binOf s ℓ ∧
        ∀ e : E_good, ℓ ⟨e.val, Finset.sdiff_subset e.2⟩ = ℓ_g e
  -- Step 2A: Pointwise apply `sortedKeptGapProd_le_lags_amgm` and enlarge integration set to `⋃_{ℓ_g ∈ RealizedGood} box ℓ_g`
  let dom : (E_good → Fin m) → D_e → Set ℝ := fun ℓ_g e =>
    if h : e.val ∈ E_exc then Set.Icc 0 s
    else Set.Icc 0 s ∩ binOf ⁻¹' {ℓ_g ⟨e.val, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩}
  let box : (E_good → Fin m) → Set (D_e → ℝ) := fun ℓ_g =>
    {t | ∀ e : D_e, t e ∈ dom ℓ_g e}
  have hdom_meas : ∀ ℓ_g e, MeasurableSet (dom ℓ_g e) := by
    intro ℓ_g e
    dsimp only [dom]
    split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Icc.inter (hbin_meas (measurableSet_singleton _))
  have hbox_meas : ∀ ℓ_g, MeasurableSet (box ℓ_g) := by
    intro ℓ_g
    have : box ℓ_g = ⋂ e : D_e, (fun t : D_e → ℝ => t e) ⁻¹' dom ℓ_g e := by ext t; simp [box]
    rw [this]
    exact MeasurableSet.iInter fun e => (hdom_meas ℓ_g e).preimage (measurable_pi_apply e)
  let F_int : (D_e → ℝ) → ℝ≥0∞ := fun t =>
    ∏ e : D_e, (k e.val (t e) *
      ENNReal.ofReal (Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e))))
  have hpt_step1 : ∀ t : D_e → ℝ, (∀ e, t e ∈ Set.Icc 0 s) →
      (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t) ≤
        ENNReal.ofReal pre1 * F_int t := by
    intro t ht
    have hgap := sortedKeptGapProd_le_lags_amgm D R hM hs0 hsT w_tot w_tilde_tot
      hw_tot_nn hwt_tot_nn U U_tilde hU_sub hUt_sub h_e τ_e h_et τ_et hh hht t ht
      (hrx1 t ht) (hrx2 t ht)
    have hofR : ENNReal.ofReal (sortedKeptGapProd D_e t) ≤
        ENNReal.ofReal pre1 *
          ∏ e : D_e, ENNReal.ofReal (Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e))) := by
      refine (ENNReal.ofReal_le_ofReal hgap).trans ?_
      rw [ENNReal.ofReal_mul hpre1_nn,
        ENNReal.ofReal_prod_of_nonneg (fun e _ => Real.sqrt_nonneg _)]
    calc (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)
        ≤ (∏ e : D_e, k e.val (t e)) *
            (ENNReal.ofReal pre1 *
              ∏ e : D_e, ENNReal.ofReal (Real.sqrt (aFac U h_e τ_e e.val (t e) * aFac U_tilde h_et τ_et e.val (t e)))) :=
          mul_le_mul' le_rfl hofR
      _ = ENNReal.ofReal pre1 * F_int t := by
          dsimp only [F_int]
          rw [Finset.prod_mul_distrib, mul_left_comm]
  -- Check measurability of the integration region
  have hS_meas : MeasurableSet {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
      IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))} := by
    have hEq : {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
          IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))} =
        ⋃ ℓ ∈ (Finset.univ.filter (IsWalkRealized G D Reg m₁ M binOf s) : Finset (D_e → Fin m)),
          ⋂ e : D_e, (fun t : D_e → ℝ => t e) ⁻¹' (Set.Icc 0 s ∩ binOf ⁻¹' {ℓ e}) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨htIcc, hreal⟩
        exact ⟨fun e => binOf (t e), hreal, fun e => ⟨htIcc e, rfl⟩⟩
      · rintro ⟨ℓ, hreal, hall⟩
        have hfun : (fun e => binOf (t e)) = ℓ := funext fun e => (hall e).2
        exact ⟨fun e => (hall e).1, hfun ▸ hreal⟩
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun ℓ _ =>
      MeasurableSet.iInter fun e =>
        (measurableSet_Icc.inter (hbin_meas (measurableSet_singleton _))).preimage (measurable_pi_apply e)
  have hS_sub : {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
        IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))} ⊆
      ⋃ ℓ_g ∈ RealizedGood, box ℓ_g := by
    intro t ⟨htIcc, hreal⟩
    let ℓ_g : E_good → Fin m := fun e => binOf (t ⟨e.val, Finset.sdiff_subset e.2⟩)
    refine Set.mem_iUnion₂.mpr ⟨ℓ_g,?_,?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun e => binOf (t e), hreal, fun _ => rfl⟩
    · intro e
      dsimp only [dom]
      split_ifs with he
      · exact htIcc e
      · exact ⟨htIcc e, rfl⟩
  -- Pull `ENNReal.ofReal pre1` out and bound each `box ℓ_g` integral via `lintegral_pi_prod`!
  have hstep2A :
      (∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
            IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))},
          (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)) ≤
      ENNReal.ofReal pre1 * ∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, F_int t := by
    have h1 : (∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
            IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))},
          (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)) ≤
        ∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧
            IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))},
          ENNReal.ofReal pre1 * F_int t :=
      MeasureTheory.setLIntegral_mono' hS_meas fun t ht => hpt_step1 t ht.1
    have h2 := h1.trans (MeasureTheory.lintegral_mono_set hS_sub)
    have h3 := h2.trans (lintegral_biUnion_finset_le' RealizedGood box _)
    have hF_meas : Measurable F_int :=
      Finset.measurable_prod Finset.univ fun e _ =>
        ((hk e.val).comp (measurable_pi_apply e)).mul
          (ENNReal.measurable_ofReal.comp
            (Real.continuous_sqrt.measurable.comp
              (((measurable_aFac U h_e τ_e e.val).comp (measurable_pi_apply e)).mul
                ((measurable_aFac U_tilde h_et τ_et e.val).comp (measurable_pi_apply e)))))
    have hpull : (∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, ENNReal.ofReal pre1 * F_int t) =
        ENNReal.ofReal pre1 * ∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, F_int t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ_g _ => MeasureTheory.lintegral_const_mul _ hF_meas
    exact h3.trans_eq hpull
  -- Step 2B: Evaluate each `∫⁻ t in box ℓ_g, F_int t` via `lintegral_pi_prod` and bound by `(eq:widthmix)` + `(eq:secant)`
  let W_adj : (Sym2 V → Fin m → ℝ) → Sym2 V → Fin m → ℝ := fun wb e l =>
    wb e l + prevWeight wb e l
  have hbox_eval : ∀ ℓ_g : E_good → Fin m,
      (∫⁻ t in box ℓ_g, F_int t) ≤
        ENNReal.ofReal (
          (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) *
          ((C_sec * A₀ * L_val) ^ E_good.card *
            Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                       (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) := by
    intro ℓ_g
    let f1d : D_e → ℝ → ℝ≥0∞ := fun e x =>
      k e.val x * ENNReal.ofReal (Real.sqrt (aFac U h_e τ_e e.val x * aFac U_tilde h_et τ_et e.val x))
    have hf1d_meas : ∀ e : D_e, Measurable (f1d e) := fun e =>
      (hk e.val).mul (ENNReal.measurable_ofReal.comp
        (Real.continuous_sqrt.measurable.comp
          ((measurable_aFac U h_e τ_e e.val).mul (measurable_aFac U_tilde h_et τ_et e.val))))
    have hpi : (∫⁻ t in box ℓ_g, F_int t) = ∏ e : D_e, ∫⁻ x in dom ℓ_g e, f1d e x := by
      rw [← MeasureTheory.lintegral_indicator (hbox_meas ℓ_g)]
      have hind : (box ℓ_g).indicator F_int = fun t => ∏ e : D_e, (dom ℓ_g e).indicator (f1d e) (t e) := by
        ext t
        by_cases ht : t ∈ box ℓ_g
        · rw [Set.indicator_of_mem ht]
          exact Finset.prod_congr rfl fun e _ => (Set.indicator_of_mem (ht e) (f1d e)).symm
        · rw [Set.indicator_of_notMem ht]
          simp only [box, Set.mem_ofPred_eq, not_forall] at ht
          rcases ht with ⟨e₀, he₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ e₀) (Set.indicator_of_notMem he₀ _)
      rw [hind, lintegral_pi_prod (fun e => (dom ℓ_g e).indicator (f1d e))
        (fun e => (hf1d_meas e).indicator (hdom_meas ℓ_g e))]
      refine Finset.prod_congr rfl fun e _ => MeasureTheory.lintegral_indicator (hdom_meas ℓ_g e) _
    rw [hpi]
    -- Split `∏ e : D_e` into `∏ e ∈ E_exc` and `∏ e : E_good`
    have hprod_split : (∏ e : D_e, ∫⁻ x in dom ℓ_g e, f1d e x) =
        (∏ e ∈ E_exc, if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1) *
        (∏ e : E_good, ∫⁻ x in dom ℓ_g ⟨e.val, Finset.sdiff_subset e.2⟩,
          f1d ⟨e.val, Finset.sdiff_subset e.2⟩ x) := by
      let f : Sym2 V → ℝ≥0∞ := fun e => if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1
      trans ∏ e ∈ D_e, f e
      · rw [← Finset.prod_coe_sort D_e f]
        exact Finset.prod_congr rfl fun e _ => by simp [f,e.2]
      rw [← Finset.prod_sdiff hE_exc_sub, mul_comm]
      congr 1
      · rw [← Finset.prod_coe_sort E_good f]
          
        exact Finset.prod_congr rfl fun e _ => by simp [f,Finset.sdiff_subset e.2]
    rw [hprod_split]
    -- Bound the `E_exc` factor via `sqrt_aFac_mul_le` + `hwidthmix`
    have hexc_bd :
        (∏ e ∈ E_exc, if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1) ≤
        ENNReal.ofReal (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) := by
      have hterm : ∀ e ∈ E_exc,
          (if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1) ≤
            ENNReal.ofReal (C_mix * Real.sqrt (w_tot e * w_tilde_tot e)) := by
        intro e he
        have heD : e ∈ D_e := hE_exc_sub he
        simp only [heD, ↓reduceDIte, dom, he, f1d]
        have hmono_int : (∫⁻ x in Set.Icc 0 s,
            k e x * ENNReal.ofReal (Real.sqrt (aFac U h_e τ_e e x * aFac U_tilde h_et τ_et e x))) ≤
            ∫⁻ x in Set.Icc 0 s, k e x * ENNReal.ofReal
              ((if e ∈ U then aFac U h_e τ_e e x else 0) +
               (if e ∈ U_tilde then aFac U_tilde h_et τ_et e x else 0)) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun x _ => ?_
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (sqrt_aFac_mul_le hh hht he x))
        exact hmono_int.trans (hwidthmix e he)
      calc (∏ e ∈ E_exc, if h : e ∈ D_e then ∫⁻ x in dom ℓ_g ⟨e, h⟩, f1d ⟨e, h⟩ x else 1)
          ≤ ∏ e ∈ E_exc, ENNReal.ofReal (C_mix * Real.sqrt (w_tot e * w_tilde_tot e)) :=
            Finset.prod_le_prod hterm
        _ = ENNReal.ofReal (∏ e ∈ E_exc, (C_mix * Real.sqrt (w_tot e * w_tilde_tot e))) :=
            (ENNReal.ofReal_prod_of_nonneg fun e _ => mul_nonneg hCmix (Real.sqrt_nonneg _)).symm
        _ = ENNReal.ofReal (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) := by
            congr 1
            rw [Finset.prod_mul_distrib, Finset.prod_const]
            congr 1
            rw [← Finset.prod_mul_distrib]
            have hnn : ∀ e ∈ E_exc, 0 ≤ w_tot e * w_tilde_tot e := fun e he =>
              mul_nonneg (hw_tot_nn e ((Set.Finite.mem_toFinset _).mp (hE_exc_sub he)))
                (hwt_tot_nn e ((Set.Finite.mem_toFinset _).mp (hE_exc_sub he)))
            have hsq : (∏ e ∈ E_exc, Real.sqrt (w_tot e * w_tilde_tot e)) ^ 2 =
                ∏ e ∈ E_exc, w_tot e * w_tilde_tot e := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun e he => Real.sq_sqrt (hnn e he)
            rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun e _ => Real.sqrt_nonneg _)]
    -- Bound the `E_good` factor via `hsecant` (since `aFac = 1` outside `U ∪ Ũ`)
    have hgood_bd :
        (∏ e : E_good, ∫⁻ x in dom ℓ_g ⟨e.val, Finset.sdiff_subset e.2⟩,
            f1d ⟨e.val, Finset.sdiff_subset e.2⟩ x) ≤
        ENNReal.ofReal ((C_sec * A₀ * L_val) ^ E_good.card *
          Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e)))) := by
      have hterm : ∀ e : E_good,
          (∫⁻ x in dom ℓ_g ⟨e.val, Finset.sdiff_subset e.2⟩, f1d ⟨e.val, Finset.sdiff_subset e.2⟩ x) ≤
          ENNReal.ofReal (C_sec * A₀ * L_val *
            Real.sqrt (W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e))) := by
        intro e
        have hnot : e.val ∉ E_exc := (Finset.mem_sdiff.mp e.2).2
        have hnotU : e.val ∉ U := fun h => hnot (Finset.mem_union_left _ h)
        have hnotUt : e.val ∉ U_tilde := fun h => hnot (Finset.mem_union_right _ h)
        simp only [dom, hnot, ↓reduceDIte, f1d, aFac, hnotU, hnotUt, ↓reduceIte, mul_one,
          Real.sqrt_one, ENNReal.ofReal_one]
        exact hsecant e.val e.2 (ℓ_g e)
      calc (∏ e : E_good, _)
          ≤ ∏ e : E_good, ENNReal.ofReal (C_sec * A₀ * L_val *
              Real.sqrt (W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e))) :=
            Finset.prod_le_prod fun e _ => hterm e
        _ = ENNReal.ofReal (∏ e : E_good, (C_sec * A₀ * L_val *
              Real.sqrt (W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e)))) :=
            (ENNReal.ofReal_prod_of_nonneg fun e _ =>
              mul_nonneg (by positivity) (Real.sqrt_nonneg _)).symm
        _ = ENNReal.ofReal ((C_sec * A₀ * L_val) ^ E_good.card *
              Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                         (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e)))) := by
            congr 1
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
            congr 1
            rw [← Finset.prod_mul_distrib]
            have hnn : ∀ e : E_good, 0 ≤ W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e) :=
              fun e => mul_nonneg (add_nonneg (hw_blk _ _) (prevWeight_nonneg hw_blk _ _))
                (add_nonneg (hwt_blk _ _) (prevWeight_nonneg hwt_blk _ _))
            have hsq : (∏ e : E_good, Real.sqrt (W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e))) ^ 2 =
                ∏ e : E_good, W_adj w_blk e.val (ℓ_g e) * W_adj w_tilde_blk e.val (ℓ_g e) := by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun e _ => Real.sq_sqrt (hnn e)
            rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun e _ => Real.sqrt_nonneg _)]
    refine (mul_le_mul' hexc_bd hgood_bd).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hCmix _) (Real.sqrt_nonneg _))]
  -- Step 2C: Sum over `RealizedGood`, apply Cauchy–Schwarz (`sum_sqrt_mul_le_sqrt_mul_sum`),
  -- apply `expand_shifted_stamps_le` in both copies using `lemma_3_1_walkshape_bounded` + `stampVariation_change_set_le`!
  have hvalid_stamps : ∀ ℓ_g ∈ RealizedGood, ∀ ℓ : D_e → Fin m,
      (∀ e : E_good, ℓ ⟨e.val, Finset.sdiff_subset e.2⟩ = ℓ_g e ∨
        (0 < (ℓ_g e).val ∧ (ℓ ⟨e.val, Finset.sdiff_subset e.2⟩).val + 1 = (ℓ_g e).val)) →
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star := by
    intro ℓ_g hlg ℓ hℓ_shift
    rcases (Finset.mem_filter.mp hlg).2 with ⟨ℓ_orig, ⟨l, hl, W, K, u, hW_adm, hKE, hu_simp, hbin_eq⟩, hproj⟩
    -- Build intermediate stamp assignment `ℓ_mid` agreeing with `ℓ` off `E_exc` and with `ℓ_orig` on `E_exc`
    let ℓ_mid : D_e → Fin m := fun e =>
      if e.val ∈ E_exc then ℓ_orig e else ℓ e
    -- Apply `lemma_3_1_walkshape_bounded` to `stampedOfEdgeFun hm D ℓ_mid`!
    have hW_supp : W.support = D := (Finset.mem_filter.mp hW_adm).2.1
    have hW_M : ((edgeFinset (stampedOfEdgeFun hm D ℓ_mid)).filter fun e => e ∈ Reg ∧
        2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card ≤ M := by
      have hEf : edgeFinset (stampedOfEdgeFun hm D ℓ_mid) = D_e := by
        ext e; simp [Section2.mem_edgeFinset, stampedOfEdgeFun, stampedOfFun, D_e]
      rw [hEf]
      exact (Finset.mem_filter.mp hW_adm).2.2.2
    have hW_R : (edgeFinset (stampedOfEdgeFun hm D ℓ_mid)).card + 1 ≤
        (Set.toFinite W.support.verts).toFinset.card + R := by
      have hEf : edgeFinset (stampedOfEdgeFun hm D ℓ_mid) = D_e := by
        ext e; simp [Section2.mem_edgeFinset, stampedOfEdgeFun, stampedOfFun, D_e]
      rw [hEf, hW_supp]; exact hR
    have hW_n : (edgeFinset (stampedOfEdgeFun hm D ℓ_mid)).card ≤ 200 * m := by
      have hEf : edgeFinset (stampedOfEdgeFun hm D ℓ_mid) = D_e := by
        ext e; simp [Section2.mem_edgeFinset, stampedOfEdgeFun, stampedOfFun, D_e]
      rw [hEf]; exact hn
    let kept : Sym2 V → Fin l := fun e => if h : e ∈ D_e then K ⟨e, h⟩ else ⟨0, hl⟩
    have hkept_edge : ∀ e ∈ W.support.edgeSet, W.edges (kept e) = e := by
      intro e he
      have heD : e ∈ D_e := (Set.Finite.mem_toFinset _).mpr (hW_supp ▸ he)
      simp only [kept, heD, ↓reduceDIte]
      exact hKE ⟨e, heD⟩
    let rawStamp : Fin l → Fin m := fun j => binOf (u j)
    have hraw_mono : Monotone rawStamp := fun a b hab =>
      hbin_mono (u a) (u b) (hu_simp.1 a) (hu_simp.1 b) (hu_simp.2.monotone hab)
    have hmid_shift : ∀ e ∈ W.support.edgeSet, ∀ s_e : Fin m,
        (stampedOfEdgeFun hm D ℓ_mid).stamp e = some s_e →
        |((s_e : ℕ) : ℝ) - (rawStamp (kept e) : ℕ)| ≤ 1 := by
      intro e he s_e hst
      have heD_set : e ∈ D.edgeSet := hW_supp ▸ he
      have heD : e ∈ D_e := (Set.Finite.mem_toFinset _).mpr heD_set
      simp only [stampedOfEdgeFun, stampedOfFun, heD_set, heD, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at hst
      subst hst
      have hraw_eq : rawStamp (kept e) = ℓ_orig ⟨e, heD⟩ := by
        dsimp only [rawStamp, kept]
        simp only [heD, ↓reduceDIte]
        exact hbin_eq ⟨e, heD⟩
      rw [hraw_eq]
      dsimp only [ℓ_mid]
      by_cases hexc : e ∈ E_exc
      · simp [hexc,heD_set]
      · simp only [hexc, ↓reduceIte]; rw [dif_pos (show e ∈ (Set.toFinite D.edgeSet).toFinset from heD)]
        let eg : E_good := ⟨e, Finset.mem_sdiff.mpr ⟨heD, hexc⟩⟩
        have h1 := hproj eg
        have h2 := hℓ_shift eg
        rw [← h1] at h2
        rcases h2 with heq | ⟨_, hpred⟩
        · change ℓ ⟨e,heD⟩ = ℓ_orig ⟨e,heD⟩ at heq; rw [heq]; simp
        · have hcast : ((ℓ ⟨e, heD⟩ : ℕ) : ℝ) + 1 = ((ℓ_orig ⟨e, heD⟩ : ℕ) : ℝ) := by exact_mod_cast hpred
          have hsub : ((ℓ ⟨e, heD⟩ : ℕ) : ℝ) - ((ℓ_orig ⟨e, heD⟩ : ℕ) : ℝ) = -1 := by linarith
          rw [hsub]; norm_num
    have hshape := lemma_3_1_walkshape_bounded hm hl W (stampedOfEdgeFun hm D ℓ_mid)
      hW_supp.symm Reg (hW_supp.symm ▸ hmatch) hW_R hW_M hW_n kept hkept_edge rawStamp
      (Or.inl hraw_mono) hmid_shift
    -- Now perturb `ℓ_mid` to `ℓ` on `E_exc` using `stampVariation_change_set_le`!
    have hpert := stampVariation_change_set_le E_exc
      (stampedOfEdgeFun hm D ℓ) (stampedOfEdgeFun hm D ℓ_mid) rfl fun e hnot => by
        by_cases he : e ∈ D.edgeSet
        · have heD : e ∈ D_e := (Set.Finite.mem_toFinset _).mpr he
          simp [stampedOfEdgeFun, stampedOfFun, he, heD, ℓ_mid, hnot]
        · simp [stampedOfEdgeFun, stampedOfFun, he]
    have hpert_hi := (abs_le.mp hpert).2
    linarith
  -- Apply Cauchy–Schwarz and `expand_shifted_stamps_le` in `ℝ`
  have hreal_sum_bound :
      (∑ ℓ_g ∈ RealizedGood,
        (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) *
        ((C_sec * A₀ * L_val) ^ E_good.card *
          Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) ≤
      (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card *
      (2 * C_sec * A₀ * L_val) ^ D_e.card *
      Real.sqrt ((∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
                    stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
                    ∏ e : D_e, w_blk e.val (ℓ e)) *
                 (∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
                    stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
                    ∏ e : D_e, w_tilde_blk e.val (ℓ e))) := by
    set S_exc1 : ℝ := ∏ e ∈ E_exc, w_tot e
    set S_exc2 : ℝ := ∏ e ∈ E_exc, w_tilde_tot e
    have hSe1 : 0 ≤ S_exc1 := Finset.prod_nonneg fun e he => hw_tot_nn e ((Set.Finite.mem_toFinset _).mp (hE_exc_sub he))
    have hSe2 : 0 ≤ S_exc2 := Finset.prod_nonneg fun e he => hwt_tot_nn e ((Set.Finite.mem_toFinset _).mp (hE_exc_sub he))
    have hfact : (∑ ℓ_g ∈ RealizedGood,
        (C_mix ^ E_exc.card * Real.sqrt (S_exc1 * S_exc2)) *
        ((C_sec * A₀ * L_val) ^ E_good.card *
          Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) =
        C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * Real.sqrt (S_exc1 * S_exc2) *
        ∑ ℓ_g ∈ RealizedGood,
          Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ_g _ => by ring
    rw [hfact]
    -- Cauchy–Schwarz via `sum_sqrt_mul_le_sqrt_mul_sum`
    have hcs := sum_sqrt_mul_le_sqrt_mul_sum RealizedGood
      (fun ℓ_g => ∏ e : E_good, W_adj w_blk e.val (ℓ_g e))
      (fun ℓ_g => ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))
      (fun ℓ_g _ => Finset.prod_nonneg fun e _ => add_nonneg (hw_blk _ _) (prevWeight_nonneg hw_blk _ _))
      (fun ℓ_g _ => Finset.prod_nonneg fun e _ => add_nonneg (hwt_blk _ _) (prevWeight_nonneg hwt_blk _ _))
    -- Apply `expand_shifted_stamps_le` to both copies!
    have hexp1 := expand_shifted_stamps_le hm D E_exc hE_exc_sub RealizedGood w_blk hw_blk C_star hvalid_stamps
    have hexp2 := expand_shifted_stamps_le hm D E_exc hE_exc_sub RealizedGood w_tilde_blk hwt_blk C_star hvalid_stamps
    have hSg1_nn : 0 ≤ ∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e) :=
      Finset.sum_nonneg fun ℓ_g _ => Finset.prod_nonneg fun e _ =>
        add_nonneg (hw_blk _ _) (prevWeight_nonneg hw_blk _ _)
    have hSg2_nn : 0 ≤ ∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e) :=
      Finset.sum_nonneg fun ℓ_g _ => Finset.prod_nonneg fun e _ =>
        add_nonneg (hwt_blk _ _) (prevWeight_nonneg hwt_blk _ _)
    set Z1 : ℝ := ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star), ∏ e : D_e, w_blk e.val (ℓ e)
    set Z2 : ℝ := ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star), ∏ e : D_e, w_tilde_blk e.val (ℓ e)
    have hsqrt_comb :
        Real.sqrt (S_exc1 * S_exc2) *
          Real.sqrt ((∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                     (∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))) ≤
        (2 : ℝ) ^ D_e.card * Real.sqrt (Z1 * Z2) := by
      rw [← Real.sqrt_mul (mul_nonneg hSe1 hSe2)]
      have hprod_le :
          (S_exc1 * S_exc2) *
            ((∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
             (∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))) ≤
          ((2 : ℝ) ^ D_e.card) ^ 2 * (Z1 * Z2) := by
        have hm := mul_le_mul hexp1 hexp2 (mul_nonneg hSe2 hSg2_nn) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun ℓ _ => Finset.prod_nonneg fun e _ => hw_blk e.val (ℓ e)))
        have hl : (S_exc1 * ∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
            (S_exc2 * ∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e)) =
            (S_exc1 * S_exc2) *
            ((∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
             (∑ ℓ_g ∈ RealizedGood, ∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))) := by ring
        have hr : ((2 : ℝ) ^ D_e.card * Z1) * ((2 : ℝ) ^ D_e.card * Z2) =
            ((2 : ℝ) ^ D_e.card) ^ 2 * (Z1 * Z2) := by ring
        linarith
      refine (Real.sqrt_le_sqrt hprod_le).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    -- Adjust `(C_sec * A₀ * L_val) ^ E_good.card ≤ (max 1 (C_sec * A₀ * L_val)⁻¹)^E_exc.card * (C_sec * A₀ * L_val)^D_e.card`
    have hpow_adj :
        C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * (2 : ℝ) ^ D_e.card ≤
        (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card * (2 * C_sec * A₀ * L_val) ^ D_e.card := by
      have hpos : 0 < C_sec * A₀ * L_val := by positivity
      have hcard_eq : E_good.card + E_exc.card = D_e.card := Finset.card_sdiff_add_card_eq_card hE_exc_sub
      have hpow_split : (C_sec * A₀ * L_val) ^ E_good.card =
          ((C_sec * A₀ * L_val)⁻¹) ^ E_exc.card * (C_sec * A₀ * L_val) ^ D_e.card := by
        rw [← hcard_eq, pow_add, mul_comm (_ ^ E_good.card), ← mul_assoc,
          ← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow, one_mul]
      have hle_max : ((C_sec * A₀ * L_val)⁻¹) ^ E_exc.card ≤ (max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card :=
        pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      rw [hpow_split, show 2 * C_sec * A₀ * L_val = 2 * (C_sec * A₀ * L_val) by ring, mul_pow, mul_pow]
      have h1 := mul_le_mul_of_nonneg_left hle_max (pow_nonneg hCmix E_exc.card)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg hpos.le D_e.card) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ D_e.card))
      convert h2 using 1 <;> ring
    have hstepA :
        C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * Real.sqrt (S_exc1 * S_exc2) *
          (∑ ℓ_g ∈ RealizedGood,
            Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                       (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e)))) ≤
        C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * ((2 : ℝ) ^ D_e.card * Real.sqrt (Z1 * Z2)) := by
      have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card * Real.sqrt (S_exc1 * S_exc2))
      have h2 := mul_le_mul_of_nonneg_left hsqrt_comb (by positivity : 0 ≤ C_mix ^ E_exc.card * (C_sec * A₀ * L_val) ^ E_good.card)
      linarith
    have hstepB := mul_le_mul_of_nonneg_right hpow_adj (Real.sqrt_nonneg (Z1 * Z2))
    linarith
  -- Assemble the `ℝ≥0∞` bound!
  have hsum_enn : (∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, F_int t) ≤
      ENNReal.ofReal (
        (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card *
        (2 * C_sec * A₀ * L_val) ^ D_e.card *
        Real.sqrt ((∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
                      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
                      ∏ e : D_e, w_blk e.val (ℓ e)) *
                   (∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
                      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star),
                      ∏ e : D_e, w_tilde_blk e.val (ℓ e)))) := by
    calc (∑ ℓ_g ∈ RealizedGood, ∫⁻ t in box ℓ_g, F_int t)
        ≤ ∑ ℓ_g ∈ RealizedGood, ENNReal.ofReal (
            (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) *
            ((C_sec * A₀ * L_val) ^ E_good.card *
              Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                         (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) :=
          Finset.sum_le_sum fun ℓ_g _ => hbox_eval ℓ_g
      _ = ENNReal.ofReal (∑ ℓ_g ∈ RealizedGood,
            (C_mix ^ E_exc.card * Real.sqrt ((∏ e ∈ E_exc, w_tot e) * (∏ e ∈ E_exc, w_tilde_tot e))) *
            ((C_sec * A₀ * L_val) ^ E_good.card *
              Real.sqrt ((∏ e : E_good, W_adj w_blk e.val (ℓ_g e)) *
                         (∏ e : E_good, W_adj w_tilde_blk e.val (ℓ_g e))))) :=
          (ENNReal.ofReal_sum_of_nonneg fun ℓ_g _ => by positivity).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal_sum_bound
  refine hstep2A.trans ((mul_le_mul' le_rfl hsum_enn).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hpre1_nn]
  congr 1
  -- Merge `b_prod = √(b(D) b̃(D))` with `√(Z1 * Z2)` into `√(supportF ... * supportF ...)`!
  unfold supportF
  set Z1 : ℝ := ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star), ∏ e : D_e, w_blk e.val (ℓ e)
  set Z2 : ℝ := ∑ ℓ ∈ (Finset.univ.filter fun ℓ : D_e → Fin m =>
      stampVariation (stampedOfEdgeFun hm D ℓ) ≤ C_star), ∏ e : D_e, w_tilde_blk e.val (ℓ e)
  have hmerge :
      b_prod * Real.sqrt (Z1 * Z2) =
      Real.sqrt (capFactor M_cap w_tot D * Z1 * (capFactor M_cap w_tilde_tot D * Z2)) := by
    dsimp only [b_prod]
    rw [← Real.sqrt_mul (mul_nonneg (capFactor_pos M_cap w_tot D).le (capFactor_pos M_cap w_tilde_tot D).le)]
    congr 1; ring
  calc pre1 * ((C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card *
          (2 * C_sec * A₀ * L_val) ^ D_e.card * Real.sqrt (Z1 * Z2))
      = (max 1 T) ^ R * walkLn R D_e.card T *
          (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ E_exc.card *
          (2 * C_sec * A₀ * L_val) ^ D_e.card * (b_prod * Real.sqrt (Z1 * Z2)) := by
        dsimp only [pre1]; ring
    _ = _ := by rw [hmerge]

/-! ### Part 4: End-to-end proof of Lemma `l:walkintegral` (`eq:wordbound`) -/

/-- Linking the infinite sum over all lengths `l : ℕ` and all admissible walks
`W ∈ AdmissibleWalks G D Reg m₁ M l` of `walkWeight k s W` to `∑'_r fixedRepWeightedSum`
via `ForceWalk.card_walks_with_edges_le` (`≤ 2^(l + 1)`). -/
theorem sum_admissibleWalks_le_tsum_fixedRepWeightedSum
    (D : G.Subgraph) (hD_ne : (Set.toFinite D.edgeSet).toFinset.Nonempty)
    (Reg : Set (Sym2 V)) (m₁ M : ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) :
    let D_e := (Set.toFinite D.edgeSet).toFinset
    let AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop :=
      fun {l} E => ∃ W : ForceWalk G l, W.edges = E ∧ W.support = D
    let AllowedR : (D_e → ℕ) → Prop := fun r =>
      m₁ ≤ (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ r e).card ∧
      (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ r e).card ≤ M
    (∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m₁ M l, walkWeight k s W) ≤
      ∑' r : {r : D_e → ℕ // AllowedR r}, fixedRepWeightedSum D_e AllowedE k s r.val := by
  intro D_e AllowedE AllowedR
  -- Define length of a repetition vector `r`
  let len : {r : D_e → ℕ // AllowedR r} → ℕ := fun r => D_e.card + ∑ e : D_e, r.val e
  -- Step 1: For each fixed `l : ℕ`, bound `∑ W ∈ AdmissibleWalks ... l` by
  -- `∑' r : {r : {r : D_e → ℕ // AllowedR r} // len r = l}, fixedRepWeightedSum ... r.val.val`
  have hfixed_l : ∀ l : ℕ,
      (∑ W ∈ AdmissibleWalks G D Reg m₁ M l, walkWeight k s W) ≤
      ∑' r : {r : {r : D_e → ℕ // AllowedR r} // len r = l},
        fixedRepWeightedSum D_e AllowedE k s r.val.val := by
    intro l
    by_cases hl0 : l = 0
    · subst hl0
      have hemp : AdmissibleWalks G D Reg m₁ M 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro W hW
        have hsupp : W.support = D := (Finset.mem_filter.mp hW).2.1
        rcases hD_ne with ⟨e, he⟩
        have heD : e ∈ D.edgeSet := (Set.Finite.mem_toFinset _).mp he
        rw [← hsupp, W.support_edgeSet] at heD
        rcases heD with ⟨j, _⟩
        exact Fin.elim0 j
      rw [hemp, Finset.sum_empty]
      exact bot_le
    · have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
      -- Partition `AdmissibleWalks ... l` by edge sequence `E = W.edges`
      let E_set : Finset (Fin l → Sym2 V) := (AdmissibleWalks G D Reg m₁ M l).image ForceWalk.edges
      have hgroup_E : (∑ W ∈ AdmissibleWalks G D Reg m₁ M l, walkWeight k s W) ≤
          (2 : ℝ≥0∞) ^ (l + 1) * ∑ E ∈ E_set, edgeWordWeight k s E := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := ForceWalk.edges) (t := E_set)
          (fun W hW => Finset.mem_image_of_mem ForceWalk.edges hW), Finset.mul_sum]
        refine Finset.sum_le_sum fun E _ => ?_
        have hcongr : (∑ W ∈ (AdmissibleWalks G D Reg m₁ M l).filter (fun W => W.edges = E), walkWeight k s W) =
            ((AdmissibleWalks G D Reg m₁ M l).filter (fun W => W.edges = E)).card * edgeWordWeight k s E := by
          trans (∑ _W ∈ (AdmissibleWalks G D Reg m₁ M l).filter (fun W => W.edges = E), edgeWordWeight k s E)
          · refine Finset.sum_congr rfl fun W hW => by
              unfold walkWeight; rw [(Finset.mem_filter.mp hW).2]
          · simp
        rw [hcongr]
        have hcard : ((AdmissibleWalks G D Reg m₁ M l).filter (fun W => W.edges = E)).card ≤ 2 ^ (l + 1) := by
          calc ((AdmissibleWalks G D Reg m₁ M l).filter (fun W => W.edges = E)).card
              ≤ (Finset.univ.filter fun W : ForceWalk G l => W.edges = E).card :=
                Finset.card_le_card fun W hW => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2⟩
            _ = Fintype.card {W : ForceWalk G l // W.edges = E} := by rw [Fintype.card_subtype]
            _ ≤ 2 ^ (l + 1) := ForceWalk.card_walks_with_edges_le hl_pos E
        exact mul_le_mul' (by exact_mod_cast hcard) le_rfl
      -- Map each `E ∈ E_set` to its repetition vector `repOf E : {r : {r : D_e → ℕ // AllowedR r} // len r = l}`!
      let repFun : (Fin l → Sym2 V) → (D_e → ℕ) := fun E e =>
        (Finset.univ.filter fun j : Fin l => E j = e.val).card - 1
      have hE_prop : ∀ E ∈ E_set,
          AllowedE E ∧ (∀ j, E j ∈ D_e) ∧
          (∀ e : D_e, (Finset.univ.filter fun j => E j = e.val).card = repFun E e + 1) ∧
          AllowedR (repFun E) ∧ D_e.card + ∑ e : D_e, repFun E e = l := by
        intro E hE
        rcases Finset.mem_image.mp hE with ⟨W, hW, rfl⟩
        have hW' := (Finset.mem_filter.mp hW).2
        have hsupp : W.support = D := hW'.1
        have hrange : Set.range W.edges = D.edgeSet := by rw [← W.support_edgeSet, hsupp]
        have hmem : ∀ j : Fin l, W.edges j ∈ D_e := fun j =>
          (Set.Finite.mem_toFinset _).mpr (hrange ▸ Set.mem_range_self j)
        have hcnt_pos : ∀ e : D_e, 1 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e.val).card := by
          intro e
          have heR : e.val ∈ Set.range W.edges := hrange.symm ▸ (Set.Finite.mem_toFinset _).mp e.2
          rcases heR with ⟨j, hj⟩
          exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
        have hcnt_eq : ∀ e : D_e, (Finset.univ.filter fun j : Fin l => W.edges j = e.val).card = repFun W.edges e + 1 :=
          fun e => (Nat.sub_add_cancel (hcnt_pos e)).symm
        have hsum_l : D_e.card + ∑ e : D_e, repFun W.edges e = l := by
          have hfib := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin l => (⟨W.edges j, hmem j⟩ : D_e))
            (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          have h1 : l = ∑ e : D_e, (Finset.univ.filter fun j : Fin l => W.edges j = e.val).card := by
            simpa [Subtype.ext_iff] using hfib
          apply Eq.trans _ h1.symm
          have h2 : ∑ e : D_e, (Finset.univ.filter fun j : Fin l => W.edges j = e.val).card =
              ∑ e : D_e, (repFun W.edges e + 1) := Finset.sum_congr rfl fun e _ => hcnt_eq e
          rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one, add_comm]
        have hreg_card : (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ repFun W.edges e).card =
            (D_e.filter fun e => e ∈ Reg ∧ 2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card := by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          congr 1; ext e
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, repFun]
          constructor
          · rintro ⟨⟨e', he'⟩, ⟨hr, hge⟩, rfl⟩
            exact ⟨he', hr, by omega⟩
          · rintro ⟨heD, hr, hge⟩
            exact ⟨⟨e, heD⟩, ⟨hr, by dsimp; omega⟩, rfl⟩
        exact ⟨⟨W, rfl, hsupp⟩, hmem, hcnt_eq, ⟨hreg_card ▸ hW'.2.1, hreg_card ▸ hW'.2.2⟩, hsum_l⟩
      -- Group `E_set` fiberwise over `r ∈ R_l := E_set.image repFun`
      let R_l : Finset (D_e → ℕ) := E_set.image repFun
      have hsplit_R : (2 : ℝ≥0∞) ^ (l + 1) * ∑ E ∈ E_set, edgeWordWeight k s E ≤
          ∑ r ∈ R_l, (2 : ℝ≥0∞) ^ (l + 1) * fixedRepEdgeSum D_e AllowedE k s r l := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := repFun) (t := R_l)
          (fun E hE => Finset.mem_image_of_mem repFun hE), Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => mul_le_mul' le_rfl ?_
        unfold fixedRepEdgeSum
        refine Finset.sum_le_sum_of_subset fun E hE => ?_
        rcases Finset.mem_filter.mp hE with ⟨hE_in, rfl⟩
        have hp := hE_prop E hE_in
        simp only [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hp.1, hp.2.1, hp.2.2.1⟩
      -- Map `R_l` injectively into `{r : {r : D_e → ℕ // AllowedR r} // len r = l}`!
      let embedR : R_l → {r : {r : D_e → ℕ // AllowedR r} // len r = l} := fun r =>
        let hE := Finset.mem_image.mp r.2
        ⟨⟨r.val, by rcases hE with ⟨E, hE_in, eq⟩; rw [← eq]; exact (hE_prop E hE_in).2.2.2.1⟩,
          by rcases hE with ⟨E, hE_in, eq⟩; change D_e.card + ∑ e : D_e, r.val e = l; rw [← eq]; exact (hE_prop E hE_in).2.2.2.2⟩
      have hembed_inj : Function.Injective embedR := fun a b hEq =>
        Subtype.ext (congrArg (fun x => x.val.val) hEq)
      have hfin_le_tsum : (∑ r ∈ R_l, (2 : ℝ≥0∞) ^ (l + 1) * fixedRepEdgeSum D_e AllowedE k s r l) ≤
          ∑' r : {r : {r : D_e → ℕ // AllowedR r} // len r = l},
            fixedRepWeightedSum D_e AllowedE k s r.val.val := by
        rw [← Finset.sum_coe_sort R_l (fun r => (2 : ℝ≥0∞) ^ (l + 1) * fixedRepEdgeSum D_e AllowedE k s r l),
          ← tsum_fintype (L := .unconditional _)]
        have hcongr : (fun r : R_l => (2 : ℝ≥0∞) ^ (l + 1) * fixedRepEdgeSum D_e AllowedE k s r.val l) =
            fun r : R_l => fixedRepWeightedSum D_e AllowedE k s (embedR r).val.val := by
          funext r
          unfold fixedRepWeightedSum
          have hlen : D_e.card + ∑ e : D_e, (embedR r).val.val e = l := (embedR r).2
          rw [hlen]
          
        rw [hcongr]
        exact tsum_comp_le_tsum_of_injective hembed_inj
          (fun r : {r : {r : D_e → ℕ // AllowedR r} // len r = l} =>
            fixedRepWeightedSum D_e AllowedE k s r.val.val)
      exact hgroup_E.trans (hsplit_R.trans hfin_le_tsum)
  -- Step 2: Sum `hfixed_l` over `l : ℕ` and reindex `Σ l, {r // len r = l} ≃ {r // AllowedR r}`!
  have hsum_l := tsum_le_tsum hfixed_l
  let eSig : (Σ l : ℕ, {r : {r : D_e → ℕ // AllowedR r} // len r = l}) ≃ {r : D_e → ℕ // AllowedR r} :=
    { toFun := fun p => p.2.val
      invFun := fun r => ⟨len r, ⟨r, rfl⟩⟩
      left_inv := fun ⟨l, ⟨r, hl⟩⟩ => by subst hl; rfl
      right_inv := fun _ => rfl }
  have hreindex :
      (∑' l : ℕ, ∑' r : {r : {r : D_e → ℕ // AllowedR r} // len r = l},
        fixedRepWeightedSum D_e AllowedE k s r.val.val) =
      ∑' r : {r : D_e → ℕ // AllowedR r}, fixedRepWeightedSum D_e AllowedE k s r.val := by
    rw [← ENNReal.tsum_sigma]
    exact Equiv.tsum_eq eSig (fun r => fixedRepWeightedSum D_e AllowedE k s r.val)
  exact hsum_l.trans_eq hreindex

/-- **Lemma `l:walkintegral` (`eq:wordbound`)** (`Coulomb_R3_readable.tex`, lines 3140–3165):
Complete end-to-end bound on the total weight of all walks of all lengths `l : ℕ` with fixed
connected support `D`, cycle rank `≤ R`, at least `m₁` and at most `M` repeated regular edges,
and `|E(D)| ≤ 200 * m`:
```
∑'_{l : ℕ} ∑_{W ∈ AdmissibleWalks G D Reg m₁ M l} walkWeight k s W ≤
  ENNReal.ofReal (
    (2 * (max 1 T)^R * (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k')) *
    ((4 * exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ |E(D)| *
    L_n(T) * (N ^ σ₀)⁻¹ ^ m₁ * √(F(D) F̃(D)))
```
Notice that the base constant `C = 4 * exp (4 * C_mom) * C_sec` multiplying `A₀ * L_val` is
**completely independent of `A₀`**, while the exceptional-set prefactor `C_T` absorbs all
`A₀, T, R, k', C_mix, C_sec` losses on the bounded set `U ∪ Ũ` (`|U ∪ Ũ| ≤ 2 R k'`). -/
theorem lemma_3_2_walkintegral
    {m R M m₁ k' : ℕ} (hm : 0 < m)
    (D : G.Subgraph) (hD_ne : (Set.toFinite D.edgeSet).toFinset.Nonempty)
    (Reg : Set (Sym2 V))
    (hmatch : IsMatching (fun e₁ e₂ : Sym2 V => e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)
      (D.edgeSet \ Reg))
    (hR : (Set.toFinite D.edgeSet).toFinset.card + 1 ≤ (Set.toFinite D.verts).toFinset.card + R)
    (hn : (Set.toFinite D.edgeSet).toFinset.card ≤ 200 * m)
    {M_cap s T N σ₀ A₀ L_val C_mom C_mix C_sec C_star : ℝ}
    (hM : 1 ≤ M_cap) (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hN : 1 ≤ N) (hσ₀ : 0 ≤ σ₀)
    (hA₀ : 0 < A₀) (hL : 0 < L_val) (hCmom : 0 ≤ C_mom) (hCmix : 0 ≤ C_mix) (hCsec : 0 < C_sec)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (τ_star : Sym2 V → ℝ)
    -- Moment bounds `z_e * m_e ≤ C_mom` (with `z_e = N^{σ₀}` on `Reg`, `1` elsewhere)
    (hmom_reg : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset, e ∈ Reg →
      ENNReal.ofReal (N ^ σ₀) * edgeMoment k τ_star s e ≤ ENNReal.ofReal C_mom)
    (hmom_nonreg : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset, e ∉ Reg →
      edgeMoment k τ_star s e ≤ ENNReal.ofReal C_mom)
    (binOf : ℝ → Fin m) (hbin_meas : Measurable binOf)
    (hbin_mono : ∀ x y, x ∈ Set.Icc 0 s → y ∈ Set.Icc 0 s → x ≤ y → binOf x ≤ binOf y)
    (w_blk w_tilde_blk : Sym2 V → Fin m → ℝ)
    (hw_blk : ∀ e l, 0 ≤ w_blk e l) (hwt_blk : ∀ e l, 0 ≤ w_tilde_blk e l)
    (U U_tilde : Finset (Sym2 V))
    (hU_sub : U ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hUt_sub : U_tilde ⊆ (Set.toFinite D.edgeSet).toFinset)
    (hU_card : (U ∪ U_tilde).card ≤ 2 * R * k')
    (hCstar : 409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 4 * (R : ℝ) * (k' : ℝ) ≤ C_star)
    (h_e τ_e h_et τ_et : Sym2 V → ℝ)
    (hh : ∀ e ∈ U, 0 < h_e e) (hht : ∀ e ∈ U_tilde, 0 < h_et e)
    (hrx1 : ∀ t : (Set.toFinite D.edgeSet).toFinset → ℝ, (∀ e, t e ∈ Set.Icc 0 s) →
      let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap (fun e => ∑ l : Fin m, w_blk e l) D * ∏ e ∈ U, (1 + |s_ext e - τ_e e| / h_e e))
    (hrx2 : ∀ t : (Set.toFinite D.edgeSet).toFinset → ℝ, (∀ e, t e ∈ Set.Icc 0 s) →
      let D_e := (Set.toFinite D.edgeSet).toFinset
      let eFin : Fin D_e.card ≃ D_e := (Fintype.equivFinOfCardEq (Fintype.card_coe D_e)).symm
      let sv : Fin D_e.card → ℝ := (fun i => t (eFin i)) ∘ Tuple.sort (fun i => t (eFin i))
      let d : Fin (D_e.card - 1) → ℝ := fun p => sv ⟨p.val + 1, by omega⟩ - sv ⟨p.val, by omega⟩
      let s_ext : Sym2 V → ℝ := fun e => if h : e ∈ D_e then t ⟨e, h⟩ else 0
      (∏ p ∈ shortestGapSet R (D_e.card - 1) d, min 1 (M_cap * d p)) ≤
          capFactor M_cap (fun e => ∑ l : Fin m, w_tilde_blk e l) D * ∏ e ∈ U_tilde, (1 + |s_ext e - τ_et e| / h_et e))
    (hwidthmix : ∀ e ∈ U ∪ U_tilde,
      (∫⁻ x in Set.Icc 0 s, k e x * ENNReal.ofReal
          ((if e ∈ U then aFac U h_e τ_e e x else 0) +
           (if e ∈ U_tilde then aFac U_tilde h_et τ_et e x else 0))) ≤
        ENNReal.ofReal (C_mix * Real.sqrt ((∑ l : Fin m, w_blk e l) * (∑ l : Fin m, w_tilde_blk e l))))
    (hsecant : ∀ e ∈ (Set.toFinite D.edgeSet).toFinset \ (U ∪ U_tilde), ∀ l : Fin m,
      (∫⁻ x in Set.Icc 0 s ∩ binOf ⁻¹' {l}, k e x) ≤
        ENNReal.ofReal (C_sec * A₀ * L_val *
          Real.sqrt ((w_blk e l + prevWeight w_blk e l) *
                     (w_tilde_blk e l + prevWeight w_tilde_blk e l)))) :
    let D_e := (Set.toFinite D.edgeSet).toFinset
    let w_tot := fun e => ∑ l : Fin m, w_blk e l
    let w_tilde_tot := fun e => ∑ l : Fin m, w_tilde_blk e l
    (∑' l : ℕ, ∑ W ∈ AdmissibleWalks G D Reg m₁ M l, walkWeight k s W) ≤
      ENNReal.ofReal (
        (2 * (max 1 T) ^ R * (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k')) *
        ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
        walkLn R D_e.card T *
        ((N ^ σ₀)⁻¹) ^ m₁ *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) := by
  intro D_e w_tot w_tilde_tot
  let AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop :=
    fun {l} E => ∃ W : ForceWalk G l, W.edges = E ∧ W.support = D
  let AllowedR : (D_e → ℕ) → Prop := fun r =>
    m₁ ≤ (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ r e).card ∧
    (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ r e).card ≤ M
  -- Step A: Bound the walk sum by `∑'_r fixedRepWeightedSum`
  have hstepA := sum_admissibleWalks_le_tsum_fixedRepWeightedSum D hD_ne Reg m₁ M k s
  -- Step B: Apply `summation_rule_lintegral` with `z_reg = ENNReal.ofReal (N ^ σ₀)`
  have hNσ_ge1 : (1 : ℝ) ≤ N ^ σ₀ := Real.one_le_rpow hN hσ₀
  have hNσ_pos : (0 : ℝ) < N ^ σ₀ := lt_of_lt_of_le zero_lt_one hNσ_ge1
  let z_reg : ℝ≥0∞ := ENNReal.ofReal (N ^ σ₀)
  have hz_ge1 : 1 ≤ z_reg := by simpa [z_reg] using ENNReal.ofReal_le_ofReal hNσ_ge1
  have hz_ne_top : z_reg ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm_ne_top : ∀ e ∈ D_e, edgeMoment k τ_star s e ≠ ⊤ := by
    intro e he
    by_cases hreg : e ∈ Reg
    · have h1 := hmom_reg e he hreg
      intro htop
      rw [htop, ENNReal.mul_top (ne_of_gt (lt_of_lt_of_le zero_lt_one hz_ge1))] at h1
      exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
    · have h1 := hmom_nonreg e he hreg
      intro htop
      rw [htop] at h1
      exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
  let P : (D_e → ℝ) → Prop := fun t => IsWalkRealized G D Reg m₁ M binOf s (fun e => binOf (t e))
  have hP_meas : MeasurableSet {t : D_e → ℝ | P t} := by
    have hEq : {t : D_e → ℝ | P t} =
        ⋃ ℓ ∈ (Finset.univ.filter (IsWalkRealized G D Reg m₁ M binOf s) : Finset (D_e → Fin m)),
          ⋂ e : D_e, (fun t : D_e → ℝ => t e) ⁻¹' (binOf ⁻¹' {ℓ e}) := by
      ext t
      simp only [P, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hreal; exact ⟨fun e => binOf (t e), hreal, fun _ => rfl⟩
      · rintro ⟨ℓ, hreal, hall⟩
        have hfun : (fun e => binOf (t e)) = ℓ := funext hall
        exact hfun ▸ hreal
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun ℓ _ =>
      MeasurableSet.iInter fun e =>
        (hbin_meas (measurableSet_singleton _)).preimage (measurable_pi_apply e)
  have hP_real : ∀ (r : D_e → ℕ) (E : Fin (D_e.card + ∑ e : D_e, r e) → Sym2 V)
      (K : D_e → Fin (D_e.card + ∑ e : D_e, r e)),
      AllowedR r → AllowedE E → IsValidRepConfig D_e r (D_e.card + ∑ e : D_e, r e) E K →
      ∀ t ∈ strictOrderedSimplex s (D_e.card + ∑ e : D_e, r e),
        t ∈ nearRegion D_e τ_star E K → P (t ∘ K) := by
    intro r E K hr ⟨W, hWE, hWsupp⟩ hvalid t ht _
    let l := D_e.card + ∑ e : D_e, r e
    have hl_pos : 0 < l := by
      have : 0 < D_e.card := Finset.card_pos.mpr hD_ne
      omega
    have hreg_eq : (D_e.filter fun e => e ∈ Reg ∧
        2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card =
        (Finset.univ.filter fun e : D_e => e.val ∈ Reg ∧ 1 ≤ r e).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      congr 1; ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨heD, hreg, h2⟩
        refine ⟨⟨e, heD⟩, ⟨hreg, ?_⟩, rfl⟩
        have hcard_r := hvalid.2.2 ⟨e, heD⟩
        have hK_eq : W.edges (K ⟨e, heD⟩) = e := by rw [hWE]; exact hvalid.2.1 ⟨e, heD⟩
        have herase : (Finset.univ.filter fun j : Fin l => E j = e ∧ j ≠ K ⟨e, heD⟩) =
            (Finset.univ.filter fun j : Fin l => W.edges j = e).erase (K ⟨e, heD⟩) := by
          ext j; simp [hWE, and_comm]
        have memK : K ⟨e,heD⟩ ∈ (Finset.univ.filter fun j : Fin l => W.edges j = e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK_eq⟩
        rw [herase,Finset.card_erase_of_mem memK] at hcard_r
        try simp only [Subtype.coe_mk] at *
        omega
      · rintro ⟨⟨e', he'⟩, ⟨hreg, h1⟩, rfl⟩
        refine ⟨he', hreg, ?_⟩
        have hcard_r := hvalid.2.2 ⟨e', he'⟩
        have hK_eq : W.edges (K ⟨e', he'⟩) = e' := by rw [hWE]; exact hvalid.2.1 ⟨e', he'⟩
        have herase : (Finset.univ.filter fun j : Fin l => E j = e' ∧ j ≠ K ⟨e', he'⟩) =
            (Finset.univ.filter fun j : Fin l => W.edges j = e').erase (K ⟨e', he'⟩) := by
          ext j; simp [hWE, and_comm]
        have memK : K ⟨e',he'⟩ ∈ (Finset.univ.filter fun j : Fin l => W.edges j = e') := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK_eq⟩
        rw [herase,Finset.card_erase_of_mem memK] at hcard_r
        try simp only [Subtype.coe_mk] at *
        omega
    have hW_adm : W ∈ AdmissibleWalks G D Reg m₁ M l :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWsupp, by rw [hreg_eq]; exact hr⟩
    exact ⟨l, hl_pos, W, K, t, hW_adm, fun e => by rw [hWE]; exact hvalid.2.1 e, ht, fun _ => rfl⟩
  have hstepB := summation_rule_lintegral D_e Reg m₁ AllowedE AllowedR (fun r hr => hr.1)
    k hk τ_star s z_reg hz_ge1 hz_ne_top hm_ne_top P hP_meas hP_real
  -- Step C: Bound the exponential product via `extra_occurrences_exp_bound` (`Words.lean`)!
  have hexp_bd :
      (∏ e ∈ D_e, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * edgeMoment k τ_star s e).toReal))) ≤
      ENNReal.ofReal ((Real.exp (4 * C_mom)) ^ D_e.card) := by
    have hzm : ∀ e ∈ D_e, ((if e ∈ Reg then z_reg else 1) * edgeMoment k τ_star s e).toReal ≤ C_mom := by
      intro e he
      have hle : (if e ∈ Reg then z_reg else 1) * edgeMoment k τ_star s e ≤ ENNReal.ofReal C_mom := by
        by_cases hreg : e ∈ Reg
        · simp only [hreg, ↓reduceIte]; exact hmom_reg e he hreg
        · simp only [hreg, ↓reduceIte, one_mul]; exact hmom_nonreg e he hreg
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal hCmom] at this
    rw [← ENNReal.ofReal_prod_of_nonneg fun e _ => (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := extra_occurrences_exp_bound D_e (fun _ => (1 : ℝ))
      (fun e => ((if e ∈ Reg then z_reg else 1) * edgeMoment k τ_star s e).toReal)
      (fun e he => by simpa using hzm e he)
    simpa using h1
  -- Step D: Bound the kept-time integral via `kept_integral_step2_bound`!
  have hCstar' : 409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 2 * ((U ∪ U_tilde).card : ℝ) ≤ C_star := by
    have hcard_r : ((U ∪ U_tilde).card : ℝ) ≤ 2 * (R : ℝ) * (k' : ℝ) := by exact_mod_cast hU_card
    linarith
  have hstepD := kept_integral_step2_bound (m₁:=m₁) hm D Reg hmatch hR hn hM hs0 hsT hA₀ hL hCmix hCsec
    k hk binOf hbin_meas hbin_mono w_blk w_tilde_blk hw_blk hwt_blk U U_tilde hU_sub hUt_sub
    hCstar' h_e τ_e h_et τ_et hh hht hrx1 hrx2 hwidthmix hsecant
  -- Combine Steps A, B, C, D and simplify the real prefactors!
  have hz_inv : (z_reg⁻¹) ^ m₁ = ENNReal.ofReal (((N ^ σ₀)⁻¹) ^ m₁) := by
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hNσ_pos.le), ← ENNReal.ofReal_inv_of_pos hNσ_pos]
  have hpow2_eq : (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ D_e.card = ENNReal.ofReal (2 * (2 : ℝ) ^ D_e.card) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hcomb_enn :
      (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ D_e.card *
        (∏ e ∈ D_e, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * edgeMoment k τ_star s e).toReal))) *
        (z_reg⁻¹) ^ m₁ *
        (∫⁻ t in {t : D_e → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D_e, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D_e t)) ≤
      ENNReal.ofReal (
        (2 * (2 : ℝ) ^ D_e.card) *
        ((Real.exp (4 * C_mom)) ^ D_e.card) *
        (((N ^ σ₀)⁻¹) ^ m₁) *
        ((max 1 T) ^ R * walkLn R D_e.card T *
          (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card *
          (2 * C_sec * A₀ * L_val) ^ D_e.card *
          Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                     supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star))) := by
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hexp_bd) le_rfl) hstepD).trans_eq ?_
    rw [hpow2_eq, hz_inv,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  refine (hstepA.trans hstepB).trans (hcomb_enn.trans (ENNReal.ofReal_le_ofReal ?_))
  -- Final real algebraic inequality: `(C_mix * max 1 ...) ^ |U ∪ Ũ| ≤ (max 1 (...)) ^ (2 R k')`
  -- and `2^n * exp(4 C_mom)^n * (2 C_sec A₀ L)^n = ((4 exp(4 C_mom) C_sec) A₀ L)^n`!
  have hT0 : 0 ≤ T := hs0.trans hsT
  have hexc_pow :
      (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card ≤
      (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k') := by
    have hbase : C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹) ≤
        max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) := le_max_right _ _
    have hnn : 0 ≤ C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹) :=
      mul_nonneg hCmix (le_trans zero_le_one (le_max_left _ _))
    calc (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card
        ≤ (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (U ∪ U_tilde).card :=
          pow_le_pow_left₀ hnn hbase _
      _ ≤ (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k') :=
          pow_le_pow_right₀ (le_max_left _ _) hU_card
  have hpow_base :
      (2 : ℝ) ^ D_e.card * (Real.exp (4 * C_mom)) ^ D_e.card * (2 * C_sec * A₀ * L_val) ^ D_e.card =
      ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card := by
    rw [← mul_pow, ← mul_pow]
    congr 1; ring
  have hLn_nn : 0 ≤ walkLn R D_e.card T := walkLn_nonneg R D_e.card hT0
  have hrem_nn : 0 ≤ 2 * (max 1 T) ^ R *
      ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
      walkLn R D_e.card T * ((N ^ σ₀)⁻¹) ^ m₁ *
      Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                 supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hexc_pow hrem_nn
  have hlhs_rew :
      (2 * (2 : ℝ) ^ D_e.card) *
        ((Real.exp (4 * C_mom)) ^ D_e.card) *
        (((N ^ σ₀)⁻¹) ^ m₁) *
        ((max 1 T) ^ R * walkLn R D_e.card T *
          (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card *
          (2 * C_sec * A₀ * L_val) ^ D_e.card *
          Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                     supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) =
      (2 * (max 1 T) ^ R *
        ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
        walkLn R D_e.card T * ((N ^ σ₀)⁻¹) ^ m₁ *
        Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                   supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) *
        (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹)) ^ (U ∪ U_tilde).card := by
    rw [← hpow_base]; ring
  rw [hlhs_rew]
  linarith [show (2 * (max 1 T) ^ R *
      ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
      walkLn R D_e.card T * ((N ^ σ₀)⁻¹) ^ m₁ *
      Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                 supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star)) *
      (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k') =
      (2 * (max 1 T) ^ R * (max 1 (C_mix * max 1 ((C_sec * A₀ * L_val)⁻¹))) ^ (2 * R * k')) *
      ((4 * Real.exp (4 * C_mom) * C_sec) * A₀ * L_val) ^ D_e.card *
      walkLn R D_e.card T * ((N ^ σ₀)⁻¹) ^ m₁ *
      Real.sqrt (supportF hm D (capFactor M_cap w_tot D) w_blk C_star *
                 supportF hm D (capFactor M_cap w_tilde_tot D) w_tilde_blk C_star) by ring]

end Section3
end CoulombR3

