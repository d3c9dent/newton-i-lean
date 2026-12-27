import CoulombR3.Section1.Secant
import CoulombR3.Section1.FirstMoment

/-!
# Section 1.5: A polynomial bound on the number of tests

This file works towards the deterministic net estimate of Lemma `l:poly` of
`Coulomb_R3_readable.tex`.

The proof of Proposition `p:test` uses the sharper, scale-`δ` version of the net bound
(`delta` below) rather than the `δ = 1` polynomial corollary.  We therefore expose the
stronger statement: for every `N⁻¹ ≤ δ ≤ 1`, a class of test groups with the same field,
index set and equivalence classes admits at most `exp (C (log N + δ⁻¹))` representatives
which approximate every member in `C¹` to position accuracy `C δ b` and velocity accuracy
`C b`.

## Implemented (fully proved)

* `pairDensity`, `intervalB`, and pointwise/`L^∞` bounds on `B(I)` from an a priori bound
  on `(N r_{ij})⁻¹` (in particular from Lemma `l:weight`);
* `exists_pair_of_intervalB_bad`: a "bad" dyadic interval contains a time at which an
  interacting pair has distance below `(2 k² |I|² / N)^{1/3}`;
* `exists_bad_dyadic_card_le`: at every dyadic level at which
  `|I|² (1 + L₀) ≤ 1/2`, there are only `O(1)` bad intervals.  This is the deterministic
  core of Step 1 of Lemma `l:poly` and is deduced from Proposition `p:occupation`
  (`proposition_1_1`);
* the elementary dyadic counting lemmas (`card_dyadic_meet_Icc_le`,
  `card_dyadic_meet_cover_le`, `CoveredByIntervals.biUnion_finset`) and the scaling
  identities `rpow_Q_eq`, `p_div_Q_sq` for the speed threshold
  `Q = (N p)^{-1/2}`.
* `exists_good_dyadic_partition`: the maximal good dyadic intervals form a covering
  partition of `[0, s]` by pairwise disjoint (interior-disjoint) intervals, with the
  explicit `O (1/δ + log N)` leaf-count bound;
* `leaf_stability`: on a leaf of scale `a`, two test groups with matching field, index
  set, classes, particle number and left-endpoint records stay within `O(a b)` in position
  and `O(b)` in velocity, via the pointwise secant estimate and the integral Gronwall
  inequality `integral_gronwall`.
* Step-3 infrastructure:
  - `DyadicTree.tv_bound`: for a full binary tree with `K` leaves, the total variation of
    the leaf-depth sequence is at most `2 K - (first depth) - (last depth) - 2`;
  - `scale_ratio_le_pow_dist`: the leaf scales `a_m = max(s / 2^m, N⁻¹)` satisfy
    `a_m / a_m' ≤ 2^{|m - m'|}`;
  - `boxCell`, `abs_sub_lt_of_boxCell_eq`, `exists_boxCell_finset`: finite coordinate grid
    cells, the fact that equal cells imply coordinate closeness `< h`, and a
    `(⌊2D/h⌋+3)^n`-type covering bound for any box of radius `D`;
  - `norm_le_sum_coords`, `norm_le_three_mul_of_coord_lt`: comparison between the
    Euclidean norm on `R3` and its three coordinate projections.
  - `adaptiveTree`, `adaptiveLeaves`, `adaptiveLeaves_toFinset_eq_goodSubLeaves`,
    `adaptiveLeaves_length_eq_goodDyadicLeaves`: the adaptive tree, the equality of its
    ordered leaves with the explicit good partition, and the resulting leaf-count bound;
  - `adaptiveTree_depths`, `adaptiveLeaves_nodup`, `adaptiveLeaves_chain`,
    `adaptiveLeaves_firstLeaf_left`, `adaptiveLeaves_lastLeaf_right`: the tree-depth
    relation, distinctness, left-to-right adjacency, and endpoint behaviour of the ordered
    leaves;
  - `adaptiveLeaves_eq_leafPositions`: the ordered leaf list is the leaf-position list of
    the associated `DyadicTree`;
  - `DyadicTree.preorder`, `DyadicTree.preorder_injective`,
    `DyadicTree.preorder_length`: a prefix-free encoding of tree shapes;
  - `PrefixCounting.prefSet_card_le` and `PrefixCounting.mem_prefSet_of_realized`: the
    generic finite-prefix/fiber cardinal bound used for the record count.
  - `DyadicTree.leafAt`, `DyadicTree.padTreeCode`,
    `DyadicTree.tree_eq_of_padTreeCode_eq`: indexed access to tree leaves and an injective
    padded tree code for grouping test groups by tree shape;
  - `posGrid`, `velGrid`, `StateToken`, `leafScale`, `stateTokenAt`,
    `stateTokenAt_eq_record`: the leaf-left-endpoint grid records and the implication that
    equal records give closeness within `a b` and `b`;
  - `leafScale_sq_mul_intervalB_le`: the leaf scale bound `a² B ≤ max 1 CB`.
  - `exists_initial_finset` and `exists_next_finset_of_prefix`: finite initial/transition
    token covers constructed from the grid-covering lemma and `leaf_transition_bound`;
  - `tree_token_count`: for a fixed tree, the number of realized leaf-token sequences is
    bounded by the product of `treeBound`, using `PrefixCounting`;
  - `treeBound_prod_le`: that product is bounded by
    `(8 M + 4)^(6k) N^(9k) (transConst * 2^(12k))^T.leaves`, using
    `scale_ratio_le_pow_dist`, `DyadicTree.tv_bound`, and `consecutiveProd_eq`;
  - `dyadicDepth_le_log_bound`: `dyadicDepth N CB ≤ C log N` for `N ≥ 3`;
  - `leaf_record_stability`: equal left records at a leaf imply `O(δ b)` position and
    `O(b)` velocity closeness throughout that leaf.

## Final code grouping and exponential count

* test groups are grouped by `codeOfTree` into the finite code space
  `Fin Kmax × (Fin (2 * Kmax) → Bool)`;
* for each code, `tree_token_count` supplies a Finset of realized leaf-token lists,
  which is then bounded uniformly by `treeBound_prod_le`;
* one representative is chosen from each realized `(code, token-list)` record, and
  every test group is compared with its representative leaf-by-leaf using
  `leaf_record_stability`;
* finally the record count is bounded by
  `(#codes) * Cinit * N^(9k) * Bcode^Kmax`, and `dyadicDepth_le_log_bound` together
  with the `Kmax` estimate yields a bound of the form
  `exp (Cexp * (log N + δ⁻¹))`, discharging `net_cover_strong`.
-/

open scoped BigOperators Classical
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-- Membership predicate for the class of test groups considered in Lemma `l:poly`:
the index set, equivalence classes, field `E`, and test-group parameters are fixed, and
the perturbation is uniformly bounded by `b`. -/
def IsNetGroup {k : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax b N s : ℝ)
    (cls : Fin k → ℕ) (TG : TestGroup k) : Prop :=
  TG.N = N ∧ TG.t₁ = s ∧ TG.L₀ = L₀ ∧ TG.C₀ = C₀ ∧ TG.Emax = Emax ∧
    TG.G = 1 ∧ TG.cls = cls ∧
    (∀ i t, TG.F i t = E t (TG.x i t)) ∧
    (∀ i, ∀ t ∈ TG.J, ‖TG.g i t‖ ≤ b)

/-! ### The interval quantity `B(I)` from \eqref{eq:steps} -/

/-- Ordered-pair version of the singular density
`∑_{i~j} 1/(N r_{ij}(t)³)`.  Each unordered interacting pair is counted twice, which only
affects absolute constants. -/
noncomputable def pairDensity {k : ℕ} (S : GroupSystem k) (t : ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ S.partners i, (S.N * S.r i j t ^ 3)⁻¹

lemma pairDensity_continuousOn {k : ℕ} (S : GroupSystem k) :
    ContinuousOn (pairDensity S) S.J := by
  unfold pairDensity
  refine continuousOn_finset_sum_real Finset.univ fun i _ => ?_
  refine continuousOn_finset_sum_real (S.partners i) fun j hj => ?_
  have hsim : S.sim i j := (S.mem_partners).mp hj
  have hr : ContinuousOn (fun t => S.r i j t ^ 3) S.J :=
    (((S.hx_cont i).sub (S.hx_cont j)).norm).pow 3
  have hne : ∀ t ∈ S.J, S.N * S.r i j t ^ 3 ≠ 0 := by
    intro t ht
    exact ne_of_gt (mul_pos S.hN (pow_pos (S.hsep i j hsim.1 hsim.2 t ht) 3))
  exact (continuousOn_const.mul hr).inv₀ hne

/-- The quantity `B(I) = 1 + L₀ + sup_{t ∈ I} ∑_{i~j} (N r_{ij}(t)³)⁻¹` of \eqref{eq:steps},
for the interval with endpoints `a ≤ b`. -/
noncomputable def intervalB {k : ℕ} (S : GroupSystem k) (a b : ℝ) : ℝ :=
  1 + S.L₀ + sSup ((fun t => pairDensity S t) '' Icc a b)

lemma bddAbove_pairDensity_image {k : ℕ} (S : GroupSystem k) {a b : ℝ}
    (hsub : Icc a b ⊆ S.J) :
    BddAbove ((fun t => pairDensity S t) '' Icc a b) :=
  isCompact_Icc.bddAbove_image ((pairDensity_continuousOn S).mono hsub)

lemma le_intervalB {k : ℕ} (S : GroupSystem k) {a b t : ℝ}
    (hsub : Icc a b ⊆ S.J) (ht : t ∈ Icc a b) :
    1 + S.L₀ + pairDensity S t ≤ intervalB S a b := by
  have hmem : pairDensity S t ∈ (fun t => pairDensity S t) '' Icc a b := ⟨t, ht, rfl⟩
  have hle : pairDensity S t ≤ sSup ((fun t => pairDensity S t) '' Icc a b) :=
    le_csSup (bddAbove_pairDensity_image S hsub) hmem
  unfold intervalB
  linarith

lemma intervalB_le {k : ℕ} (S : GroupSystem k) {a b M : ℝ} (hab : a ≤ b)
    (_hsub : Icc a b ⊆ S.J) (hM : ∀ t ∈ Icc a b, pairDensity S t ≤ M) :
    intervalB S a b ≤ 1 + S.L₀ + M := by
  have hne : ((fun t => pairDensity S t) '' Icc a b).Nonempty :=
    ⟨pairDensity S a, a, ⟨le_rfl, hab⟩, rfl⟩
  have hcs : sSup ((fun t => pairDensity S t) '' Icc a b) ≤ M := by
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hM t ht
  unfold intervalB
  linarith

lemma intervalB_mono {k : ℕ} (S : GroupSystem k) {a b c d : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc c d) (hJ : Icc c d ⊆ S.J) :
    intervalB S a b ≤ intervalB S c d := by
  have hne : ((fun t => pairDensity S t) '' Icc a b).Nonempty :=
    ⟨pairDensity S a, a, ⟨le_rfl, hab⟩, rfl⟩
  have hsup : sSup ((fun t => pairDensity S t) '' Icc a b) ≤
      sSup ((fun t => pairDensity S t) '' Icc c d) :=
    csSup_le_csSup (bddAbove_pairDensity_image S hJ) hne (Set.image_mono hsub)
  unfold intervalB
  linarith

lemma intervalB_nonneg {k : ℕ} (S : GroupSystem k) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ S.J) :
    0 ≤ intervalB S a b := by
  have hle := le_intervalB S hsub (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
  have hpair : 0 ≤ pairDensity S a := by
    unfold pairDensity
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
    have hs := (S.mem_partners).mp hj
    have hpos : 0 < S.N * S.r i j a ^ 3 :=
      mul_pos S.hN (pow_pos (S.hsep i j hs.1 hs.2 a (hsub ⟨le_rfl, hab⟩)) 3)
    exact inv_nonneg.mpr hpos.le
  linarith [hle, S.hL₀, hpair]

/-- Pointwise bound on `pairDensity` from an a priori bound on `(N r_{ij})⁻¹`. -/
lemma pairDensity_le_of_inv_bound {k : ℕ} (S : GroupSystem k) {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hr : ∀ i j, S.sim i j → ∀ t ∈ S.J, (S.N * S.r i j t)⁻¹ ≤ Cr)
    {t : ℝ} (ht : t ∈ S.J) :
    pairDensity S t ≤ (k : ℝ) ^ 2 * (S.N ^ 2 * Cr ^ 3) := by
  have hterm : ∀ (i j : Fin k), S.sim i j →
      (S.N * S.r i j t ^ 3)⁻¹ ≤ S.N ^ 2 * Cr ^ 3 := by
    intro i j hij
    have hpos : 0 < S.N * S.r i j t :=
      mul_pos S.hN (S.hsep i j hij.1 hij.2 t ht)
    have h1 : (S.N * S.r i j t)⁻¹ ≤ Cr := hr i j hij t ht
    have h2 : ((S.N * S.r i j t)⁻¹) ^ 3 ≤ Cr ^ 3 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) h1 3
    have heq : (S.N * S.r i j t ^ 3)⁻¹ = S.N ^ 2 * ((S.N * S.r i j t)⁻¹) ^ 3 := by
      field_simp [ne_of_gt hpos, ne_of_gt S.hN]
    rw [heq]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg S.hN.le 2)
  unfold pairDensity
  calc ∑ i : Fin k, ∑ j ∈ S.partners i, (S.N * S.r i j t ^ 3)⁻¹
      ≤ ∑ i : Fin k, ∑ j ∈ S.partners i, (S.N ^ 2 * Cr ^ 3) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact hterm i j ((S.mem_partners).mp hj)
    _ = (∑ i : Fin k, ((S.partners i).card : ℝ)) * (S.N ^ 2 * Cr ^ 3) := by
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_mul]
    _ ≤ (k : ℝ) ^ 2 * (S.N ^ 2 * Cr ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : ∀ i : Fin k, ((S.partners i).card : ℝ) ≤ (k : ℝ) := by
          intro i
          have h1 : (S.partners i).card ≤ k := by
            calc (S.partners i).card ≤ (Finset.univ : Finset (Fin k)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = k := by simp
          exact_mod_cast h1
        calc ∑ i : Fin k, ((S.partners i).card : ℝ) ≤ ∑ _i : Fin k, (k : ℝ) :=
              Finset.sum_le_sum fun i _ => hcard i
          _ = (k : ℝ) * (k : ℝ) := by simp
          _ = (k : ℝ) ^ 2 := by ring

lemma pairDensity_le_of_each_le {k : ℕ} (S : GroupSystem k) {t c : ℝ} (hc : 0 ≤ c)
    (hterm : ∀ i j, S.sim i j → (S.N * S.r i j t ^ 3)⁻¹ ≤ c) :
    pairDensity S t ≤ (k : ℝ) ^ 2 * c := by
  unfold pairDensity
  calc ∑ i : Fin k, ∑ j ∈ S.partners i, (S.N * S.r i j t ^ 3)⁻¹
      ≤ ∑ i : Fin k, ∑ j ∈ S.partners i, c := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact hterm i j ((S.mem_partners).mp hj)
    _ = (∑ i : Fin k, ((S.partners i).card : ℝ)) * c := by
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_mul]
    _ ≤ (k : ℝ) ^ 2 * c := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        have hcard : ∀ i : Fin k, ((S.partners i).card : ℝ) ≤ (k : ℝ) := by
          intro i
          have h1 : (S.partners i).card ≤ k := by
            calc (S.partners i).card ≤ (Finset.univ : Finset (Fin k)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = k := by simp
          exact_mod_cast h1
        calc ∑ i : Fin k, ((S.partners i).card : ℝ) ≤ ∑ _i : Fin k, (k : ℝ) :=
              Finset.sum_le_sum fun i _ => hcard i
          _ = (k : ℝ) * (k : ℝ) := by simp
          _ = (k : ℝ) ^ 2 := by ring

lemma intervalB_le_of_inv_bound {k : ℕ} (S : GroupSystem k) {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hr : ∀ i j, S.sim i j → ∀ t ∈ S.J, (S.N * S.r i j t)⁻¹ ≤ Cr)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ S.J) :
    intervalB S a b ≤ 1 + S.L₀ + (k : ℝ) ^ 2 * (S.N ^ 2 * Cr ^ 3) := by
  refine intervalB_le S hab hsub ?_
  intro t ht
  exact pairDensity_le_of_inv_bound S hCr hr (hsub ht)

lemma intervalB_le_N_sq {k : ℕ} (TG : TestGroup k) {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hr : ∀ i j, TG.sim i j → ∀ t ∈ TG.J, (TG.N * TG.r i j t)⁻¹ ≤ Cr)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ TG.J) :
    intervalB TG.toGroupSystem a b ≤
      (1 + TG.L₀ + (k : ℝ) ^ 2 * Cr ^ 3) * TG.N ^ 2 := by
  have h := intervalB_le_of_inv_bound (S := TG.toGroupSystem) hCr hr hab hsub
  have hN1 : (1 : ℝ) ≤ TG.N ^ 2 := by
    have : (1 : ℝ) ≤ TG.N := by linarith [TG.hN3]
    nlinarith
  have hnonneg : 0 ≤ 1 + TG.L₀ + (k : ℝ) ^ 2 * Cr ^ 3 := by
    have hL := TG.hL₀
    positivity
  calc intervalB TG.toGroupSystem a b
      ≤ 1 + TG.L₀ + (k : ℝ) ^ 2 * (TG.N ^ 2 * Cr ^ 3) := h
    _ = (1 + TG.L₀) + (k : ℝ) ^ 2 * Cr ^ 3 * TG.N ^ 2 := by ring
    _ ≤ (1 + TG.L₀) * TG.N ^ 2 + (k : ℝ) ^ 2 * Cr ^ 3 * TG.N ^ 2 := by
        have hkC : 0 ≤ (k : ℝ) ^ 2 * Cr ^ 3 := by positivity
        have hL0nn : 0 ≤ 1 + TG.L₀ := by linarith [TG.hL₀]
        have hmain : 1 + TG.L₀ ≤ (1 + TG.L₀) * TG.N ^ 2 := by
          simpa using mul_le_mul_of_nonneg_left hN1 hL0nn
        nlinarith [hmain, hkC]
    _ = (1 + TG.L₀ + (k : ℝ) ^ 2 * Cr ^ 3) * TG.N ^ 2 := by ring

/-- If a dyadic interval `I = [a, b]` is "bad", i.e. `1 < |I|² B(I)` while the base part
`1 + L₀` already contributes at most `1/2`, then `I` contains a time at which an interacting
pair has distance below `p = (2 k² |I|² / N)^{1/3}`. -/
lemma exists_pair_of_intervalB_bad {k : ℕ} (S : GroupSystem k) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ S.J)
    (hbase : (b - a) ^ 2 * (1 + S.L₀) ≤ 1 / 2)
    (hbad : 1 < (b - a) ^ 2 * intervalB S a b) :
    ∃ (i j : Fin k) (t : ℝ), S.sim i j ∧ t ∈ Icc a b ∧
      S.r i j t < (2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.N) ^ ((1 : ℝ) / 3) := by
  set X : Set ℝ := (fun t => pairDensity S t) '' Icc a b
  have hbad' : 1 < (b - a) ^ 2 * (1 + S.L₀ + sSup X) := by
    simpa [intervalB, X] using hbad
  have hne : b - a ≠ 0 := by
    intro h0
    rw [h0] at hbad'
    norm_num at hbad'
  have hsq : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero hne
  have hmul : (1 : ℝ) / 2 < (b - a) ^ 2 * sSup X := by
    nlinarith [hbad', hbase]
  have hsup_gt : 1 / (2 * (b - a) ^ 2) < sSup X := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (b - a) ^ 2)]
    nlinarith [hmul]
  have hneX : X.Nonempty := ⟨pairDensity S a, a, ⟨le_rfl, hab⟩, rfl⟩
  have hbddX : BddAbove X := bddAbove_pairDensity_image S hsub
  obtain ⟨y, hyX, hylt⟩ := (lt_csSup_iff hbddX hneX).mp hsup_gt
  rcases hyX with ⟨t, ht, rfl⟩
  have hPgt : 1 / (2 * (b - a) ^ 2) < pairDensity S t := hylt
  have hPpos : 0 < pairDensity S t := lt_trans (by positivity) hPgt
  have hk_ne : k ≠ 0 := by
    intro hk0
    subst hk0
    simp [pairDensity] at hPpos
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk_ne
  let c : ℝ := 1 / (2 * (k : ℝ) ^ 2 * (b - a) ^ 2)
  have hcpos : 0 < c := by positivity
  have hfacexists : ∃ (i j : Fin k) (t : ℝ), S.sim i j ∧ t ∈ Icc a b ∧
      c < (S.N * S.r i j t ^ 3)⁻¹ := by
    by_contra hno
    push Not at hno
    have hle : pairDensity S t ≤ (k : ℝ) ^ 2 * c :=
      pairDensity_le_of_each_le S (by positivity) fun i j hij => hno i j t hij ht
    have hc_eq : (k : ℝ) ^ 2 * c = 1 / (2 * (b - a) ^ 2) := by
      simp only [c]
      field_simp [hkR, ne_of_gt hsq]
    have : pairDensity S t ≤ 1 / (2 * (b - a) ^ 2) := by
      calc pairDensity S t ≤ (k : ℝ) ^ 2 * c := hle
        _ = 1 / (2 * (b - a) ^ 2) := hc_eq
    linarith
  obtain ⟨i, j, t, hsim, ht, hterm⟩ := hfacexists
  have hrpos : 0 < S.r i j t := S.hsep i j hsim.1 hsim.2 t (hsub ht)
  have hApos : 0 < S.N * S.r i j t ^ 3 :=
    mul_pos S.hN (pow_pos hrpos 3)
  have hA_lt : S.N * S.r i j t ^ 3 < c⁻¹ :=
    (lt_inv_comm₀ hcpos hApos).mp hterm
  have hc_inv : c⁻¹ = 2 * (k : ℝ) ^ 2 * (b - a) ^ 2 := by
    simp only [c]
    field_simp [hkR, ne_of_gt hsq]
  refine ⟨i, j, t, hsim, ht, ?_⟩
  by_contra hge
  push Not at hge
  have hc_nonneg : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2 * (b - a) ^ 2 := by positivity
  have hp_nonneg : 0 ≤ (2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.N) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (div_nonneg hc_nonneg S.hN.le) _
  have hr3_ge : ((2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.N) ^ ((1 : ℝ) / 3)) ^ 3 ≤
      S.r i j t ^ 3 := pow_le_pow_left₀ hp_nonneg hge 3
  have hp3 : ((2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.N) ^ ((1 : ℝ) / 3)) ^ 3 =
      2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.N := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hc_nonneg S.hN.le)]
    norm_num
  have hNp3 : S.N * ((2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.N) ^ ((1 : ℝ) / 3)) ^ 3 =
      2 * (k : ℝ) ^ 2 * (b - a) ^ 2 := by
    rw [hp3]
    field_simp [ne_of_gt S.hN]
  have hNle : S.N * ((2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.N) ^ ((1 : ℝ) / 3)) ^ 3 ≤
      S.N * S.r i j t ^ 3 :=
    mul_le_mul_of_nonneg_left hr3_ge S.hN.le
  rw [hNp3] at hNle
  rw [hc_inv] at hA_lt
  linarith

/-! ### Counting dyadic intervals meeting a small set -/

/-- The dyadic interval of level `m` and index `j` in the binary subdivision of `[0, s]`. -/
noncomputable def dyadInterval (s : ℝ) (m j : ℕ) : Set ℝ :=
  Icc (s * (j : ℝ) / (2 : ℝ) ^ m) (s * ((j : ℝ) + 1) / (2 : ℝ) ^ m)

/-- Left endpoint of the level-`m`, index-`j` dyadic interval of `[0, s]`. -/
noncomputable def dyadicLeft (s : ℝ) (m j : ℕ) : ℝ :=
  s * (j : ℝ) / (2 : ℝ) ^ m

/-- Right endpoint of the level-`m`, index-`j` dyadic interval of `[0, s]`. -/
noncomputable def dyadicRight (s : ℝ) (m j : ℕ) : ℝ :=
  s * ((j : ℝ) + 1) / (2 : ℝ) ^ m

/-- The interval `[dyadicLeft, dyadicRight]` is bad at level `m` index `j` if its `B`-value
fails the second leaf condition \eqref{eq:steps} with threshold `1`. -/
noncomputable def badDyadicInterval {k : ℕ} (TG : TestGroup k) (m j : ℕ) : Prop :=
  (1 : ℝ) < (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
    intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j)

/-- A dyadic interval is good (a possible leaf) if it satisfies both conditions of
\eqref{eq:steps}: length at most `δ` and `|I|² B(I) ≤ 1`. -/
noncomputable def goodDyadicInterval {k : ℕ} (TG : TestGroup k) (δ : ℝ) (m j : ℕ) : Prop :=
  (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ≤ δ ∧
    (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤ 1

lemma dyadInterval_eq_Icc_dyadic (s : ℝ) (m j : ℕ) :
    dyadInterval s m j = Icc (dyadicLeft s m j) (dyadicRight s m j) := rfl

lemma dyadic_length (s : ℝ) (m j : ℕ) :
    dyadicRight s m j - dyadicLeft s m j = s / (2 : ℝ) ^ m := by
  unfold dyadicRight dyadicLeft
  ring

lemma dyadicLeft_le_right {s : ℝ} (hs : 0 ≤ s) (m j : ℕ) :
    dyadicLeft s m j ≤ dyadicRight s m j := by
  unfold dyadicLeft dyadicRight
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_div_iff_of_pos_right hpos]
  have : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
  exact mul_le_mul_of_nonneg_left this hs

lemma dyadicLeft_nonneg {s : ℝ} (hs : 0 ≤ s) (m j : ℕ) :
    0 ≤ dyadicLeft s m j := by
  unfold dyadicLeft
  positivity

lemma dyadicRight_le_of_lt {s : ℝ} (hs : 0 ≤ s) {m j : ℕ} (hj : j < 2 ^ m) :
    dyadicRight s m j ≤ s := by
  unfold dyadicRight
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpos]
  have hjle : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
    have hnat : j + 1 ≤ 2 ^ m := Nat.succ_le_of_lt hj
    have : ((j + 1 : ℕ) : ℝ) ≤ ((2 : ℕ) ^ m : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using this
  nlinarith

lemma dyadInterval_subset_J {k : ℕ} (TG : TestGroup k) (hs : 0 < TG.t₁) {m j : ℕ}
    (hj : j < 2 ^ m) : dyadInterval TG.t₁ m j ⊆ TG.J := by
  rw [dyadInterval_eq_Icc_dyadic]
  intro t ht
  have ht0 : 0 ≤ t := le_trans (by
    unfold dyadicLeft
    exact div_nonneg (mul_nonneg hs.le (Nat.cast_nonneg j)) (by positivity)) ht.1
  have ht1 : t ≤ TG.t₁ := le_trans ht.2 (dyadicRight_le_of_lt hs.le hj)
  change t ∈ Icc TG.t₀ TG.t₁
  rw [TG.ht₀]
  exact ⟨ht0, ht1⟩

lemma exists_mem_dyadInterval {s : ℝ} (hs : 0 < s) (D : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) :
    ∃ j : Fin (2 ^ D), t ∈ dyadInterval s D j := by
  have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have h2D_nat_pos : 0 < 2 ^ D := Nat.pow_pos (by norm_num)
  let x : ℝ := t * (2 : ℝ) ^ D / s
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg ht0 h2D_pos.le) hs.le
  have hxle : x ≤ (2 : ℝ) ^ D := by
    have htdiv : t / s ≤ 1 := by
      rw [div_le_one hs]
      exact hts
    have hxeq : x = (t / s) * (2 : ℝ) ^ D := by
      simp only [x]
      field_simp [ne_of_gt hs]
    rw [hxeq]
    nlinarith [htdiv, show (0 : ℝ) ≤ (2 : ℝ) ^ D by positivity]
  let q : ℕ := Nat.floor x
  let j : ℕ := min (2 ^ D - 1) q
  have hqx : (q : ℝ) ≤ x := Nat.floor_le hx0
  have hxq : x < (q : ℝ) + 1 := Nat.lt_floor_add_one x
  have hjx : (j : ℝ) ≤ x := by
    have hjq : j ≤ q := min_le_right _ _
    exact (Nat.cast_le.mpr hjq).trans hqx
  have hxle_j : x ≤ (j : ℝ) + 1 := by
    by_cases hqle : q ≤ 2 ^ D - 1
    · have hjeq : j = q := min_eq_right hqle
      rw [hjeq]
      exact hxq.le
    · have hqge : 2 ^ D ≤ q := by omega
      have hqle' : q ≤ 2 ^ D := by
        have h : (q : ℝ) ≤ (2 : ℝ) ^ D := hqx.trans hxle
        exact_mod_cast h
      have hqeq : q = 2 ^ D := le_antisymm hqle' hqge
      have hxge : (2 : ℝ) ^ D ≤ x := by
        have hqx' : ((2 ^ D : ℕ) : ℝ) ≤ x := by
          rw [hqeq] at hqx
          exact hqx
        rwa [Nat.cast_pow] at hqx'
      have hxeq : x = (2 : ℝ) ^ D := le_antisymm hxle hxge
      have hjeq : j = 2 ^ D - 1 := min_eq_left (by omega)
      rw [hjeq, hxeq]
      have hcast : (((2 ^ D - 1 : ℕ) : ℝ) + 1) = ((2 ^ D : ℕ) : ℝ) := by
        have h1 : 1 ≤ 2 ^ D := h2D_nat_pos
        exact_mod_cast (Nat.sub_add_cancel h1)
      rw [hcast, Nat.cast_pow]
      norm_num
  have hjlt : j < 2 ^ D := by
    have h1 : j ≤ 2 ^ D - 1 := min_le_left _ _
    omega
  have hxexpr : s * x / (2 : ℝ) ^ D = t := by
    simp only [x]
    field_simp [ne_of_gt hs, ne_of_gt h2D_pos]
  refine ⟨⟨j, hjlt⟩, ?_⟩
  rw [dyadInterval_eq_Icc_dyadic]
  refine ⟨?_, ?_⟩
  · change s * (j : ℝ) / (2 : ℝ) ^ D ≤ t
    calc s * (j : ℝ) / (2 : ℝ) ^ D ≤ s * x / (2 : ℝ) ^ D := by
          refine div_le_div_of_nonneg_right ?_ h2D_pos.le
          exact mul_le_mul_of_nonneg_left hjx hs.le
      _ = t := hxexpr
  · change t ≤ s * ((j : ℝ) + 1) / (2 : ℝ) ^ D
    calc t = s * x / (2 : ℝ) ^ D := hxexpr.symm
      _ ≤ s * ((j : ℝ) + 1) / (2 : ℝ) ^ D := by
          refine div_le_div_of_nonneg_right ?_ h2D_pos.le
          exact mul_le_mul_of_nonneg_left hxle_j hs.le

lemma dyadInterval_subset_parent {s : ℝ} (hs : 0 ≤ s) {m j : ℕ}
    (hm : 1 ≤ m) (hj : j < 2 ^ m) :
    dyadInterval s m j ⊆ dyadInterval s (m - 1) (j / 2) := by
  have hpowm : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    have hm' : m = (m - 1) + 1 := by omega
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ ((m - 1) + 1) := congrArg (fun n => (2 : ℝ) ^ n) hm'
      _ = (2 : ℝ) ^ (m - 1) * 2 := pow_succ _ _
      _ = 2 * (2 : ℝ) ^ (m - 1) := by ring
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m1 : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  intro t ht
  rw [dyadInterval_eq_Icc_dyadic] at ht ⊢
  refine ⟨?_, ?_⟩
  · have hq : 2 * (j / 2) ≤ j := Nat.mul_div_le j 2
    have hcast : (2 : ℝ) * ((j / 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hq
    have hcoef : dyadicLeft s (m - 1) (j / 2) =
        s * (2 * ((j / 2 : ℕ) : ℝ)) / (2 : ℝ) ^ m := by
      unfold dyadicLeft
      rw [hpowm]
      field_simp [h2m1.ne']
    rw [hcoef]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hs) h2m.le).trans ht.1
  · have hq : j + 1 ≤ 2 * (j / 2 + 1) := by
      have hdm := Nat.div_add_mod j 2
      have hmod : j % 2 < 2 := Nat.mod_lt j (by norm_num)
      omega
    have hcast : (j : ℝ) + 1 ≤ (2 : ℝ) * (((j / 2 : ℕ) : ℝ) + 1) := by
      have h : ((j + 1 : ℕ) : ℝ) ≤ ((2 * (j / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hq
      push_cast at h
      simpa using h
    have hcoef : dyadicRight s (m - 1) (j / 2) =
        s * (2 * (((j / 2 : ℕ) : ℝ) + 1)) / (2 : ℝ) ^ m := by
      unfold dyadicRight
      rw [hpowm]
      field_simp [h2m1.ne']
    rw [hcoef]
    exact ht.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hs) h2m.le)

lemma dyadInterval_subset_ancestor {s : ℝ} (hs : 0 ≤ s) {m d j : ℕ}
    (hj : j < 2 ^ (m + d)) :
    dyadInterval s (m + d) j ⊆ dyadInterval s m (j / 2 ^ d) := by
  induction d generalizing j with
  | zero =>
      simpa using (Set.Subset.refl (dyadInterval s m j))
  | succ d ih =>
      have hm : 1 ≤ m + (d + 1) := by omega
      have hparent : dyadInterval s (m + (d + 1)) j ⊆
          dyadInterval s (m + (d + 1) - 1) (j / 2) :=
        dyadInterval_subset_parent hs hm hj
      have hlevel : m + (d + 1) - 1 = m + d := by omega
      rw [hlevel] at hparent
      have hj2 : j / 2 < 2 ^ (m + d) := by
        apply Nat.div_lt_of_lt_mul
        have hpow : 2 ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by
          rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ, mul_comm]
        rwa [hpow] at hj
      have hanc := ih (j := j / 2) hj2
      have hdiv : (j / 2) / 2 ^ d = j / 2 ^ (d + 1) := by
        rw [Nat.div_div_eq_div_mul,
          show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ, mul_comm]]
      rw [hdiv] at hanc
      exact hparent.trans hanc

lemma goodDyadicInterval_of_parent {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {m j : ℕ} (hm : 1 ≤ m) (hj : j < 2 ^ m)
    (h : goodDyadicInterval TG δ (m - 1) (j / 2)) :
    goodDyadicInterval TG δ m j := by
  obtain ⟨hlen_parent, hB_parent⟩ := h
  have hle : dyadicLeft TG.t₁ m j ≤ dyadicRight TG.t₁ m j :=
    dyadicLeft_le_right hs.le m j
  have hsub : dyadInterval TG.t₁ m j ⊆ dyadInterval TG.t₁ (m - 1) (j / 2) :=
    dyadInterval_subset_parent hs.le hm hj
  have hlen_le : dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j ≤
      dyadicRight TG.t₁ (m - 1) (j / 2) - dyadicLeft TG.t₁ (m - 1) (j / 2) := by
    rw [dyadic_length, dyadic_length]
    have hpow : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.sub_le m 1)
    exact div_le_div_of_nonneg_left hs.le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m - 1)) hpow
  have hjparent : j / 2 < 2 ^ (m - 1) := by
    apply Nat.div_lt_of_lt_mul
    have hpowm : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm' : m = (m - 1) + 1 := by omega
      calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (fun n => 2 ^ n) hm'
        _ = 2 ^ (m - 1) * 2 := pow_succ _ _
        _ = 2 * 2 ^ (m - 1) := by ring
    rw [← hpowm]
    exact hj
  have hJchild : Icc (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ⊆ TG.J := by
    rw [← dyadInterval_eq_Icc_dyadic]
    exact dyadInterval_subset_J TG hs hj
  have hJparent : Icc (dyadicLeft TG.t₁ (m - 1) (j / 2))
      (dyadicRight TG.t₁ (m - 1) (j / 2)) ⊆ TG.J := by
    rw [← dyadInterval_eq_Icc_dyadic]
    exact dyadInterval_subset_J TG hs hjparent
  have hBmono : intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ (m - 1) (j / 2))
        (dyadicRight TG.t₁ (m - 1) (j / 2)) := by
    refine intervalB_mono TG.toGroupSystem hle ?_ hJparent
    rwa [dyadInterval_eq_Icc_dyadic, dyadInterval_eq_Icc_dyadic] at hsub
  have hBchild_nn : 0 ≤ intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j)
      (dyadicRight TG.t₁ m j) := intervalB_nonneg TG.toGroupSystem hle hJchild
  have hBparent_nn : 0 ≤ intervalB TG.toGroupSystem (dyadicLeft TG.t₁ (m - 1) (j / 2))
      (dyadicRight TG.t₁ (m - 1) (j / 2)) :=
    intervalB_nonneg TG.toGroupSystem (dyadicLeft_le_right hs.le (m - 1) (j / 2)) hJparent
  have hprod : (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
        intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤
      (dyadicRight TG.t₁ (m - 1) (j / 2) - dyadicLeft TG.t₁ (m - 1) (j / 2)) ^ 2 *
        intervalB TG.toGroupSystem (dyadicLeft TG.t₁ (m - 1) (j / 2))
          (dyadicRight TG.t₁ (m - 1) (j / 2)) := by
    have hlen_nn : 0 ≤ dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j := by
      rw [dyadic_length]; positivity
    calc (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j)
        ≤ (dyadicRight TG.t₁ (m - 1) (j / 2) - dyadicLeft TG.t₁ (m - 1) (j / 2)) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) := by
            refine mul_le_mul_of_nonneg_right ?_ hBchild_nn
            exact pow_le_pow_left₀ hlen_nn hlen_le 2
      _ ≤ (dyadicRight TG.t₁ (m - 1) (j / 2) - dyadicLeft TG.t₁ (m - 1) (j / 2)) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ (m - 1) (j / 2))
            (dyadicRight TG.t₁ (m - 1) (j / 2)) := by
            refine mul_le_mul_of_nonneg_left hBmono (by positivity)
  exact ⟨hlen_le.trans hlen_parent, hprod.trans hB_parent⟩

lemma goodDyadicInterval_of_ancestor_add {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {m d j : ℕ} (hj : j < 2 ^ (m + d))
    (hgood : goodDyadicInterval TG δ m (j / 2 ^ d)) :
    goodDyadicInterval TG δ (m + d) j := by
  induction d generalizing j with
  | zero =>
      simpa using hgood
  | succ d ih =>
      have hpow : 2 ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by
        rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ, mul_comm]
      have hj2 : j / 2 < 2 ^ (m + d) := by
        apply Nat.div_lt_of_lt_mul
        rwa [hpow] at hj
      have hanc : (j / 2) / 2 ^ d = j / 2 ^ (d + 1) := by
        rw [Nat.div_div_eq_div_mul,
          show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ, mul_comm]]
      have hgoodparent : goodDyadicInterval TG δ m ((j / 2) / 2 ^ d) := by
        rw [hanc]
        exact hgood
      have hparent := ih (j := j / 2) hj2 hgoodparent
      have hlevel : 1 ≤ m + (d + 1) := by omega
      have hparchild : goodDyadicInterval TG δ (m + (d + 1) - 1) (j / 2) := by
        have hleveleq : m + (d + 1) - 1 = m + d := by omega
        rw [hleveleq]
        exact hparent
      exact goodDyadicInterval_of_parent TG hs hlevel hj hparchild

lemma Ioo_subset_Ioo_of_Icc_subset {a b c d : ℝ} (hab : a ≤ b)
    (h : Icc a b ⊆ Icc c d) : Ioo a b ⊆ Ioo c d := by
  have hca : c ≤ a := (h (show a ∈ Icc a b from ⟨le_rfl, hab⟩)).1
  have hbd : b ≤ d := (h (show b ∈ Icc a b from ⟨hab, le_rfl⟩)).2
  intro x hx
  exact ⟨lt_of_le_of_lt hca hx.1, lt_of_lt_of_le hx.2 hbd⟩

lemma dyadInterval_disjoint_of_ne {s : ℝ} (hs : 0 < s) {m j j' : ℕ} (hne : j ≠ j') :
    Disjoint (Ioo (dyadicLeft s m j) (dyadicRight s m j))
      (Ioo (dyadicLeft s m j') (dyadicRight s m j')) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : dyadicRight s m j ≤ dyadicLeft s m j' := by
      unfold dyadicRight dyadicLeft
      rw [div_le_div_iff_of_pos_right hpos]
      have hstep : (j : ℝ) + 1 ≤ (j' : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact mul_le_mul_of_nonneg_left hstep hs.le
    linarith [hx1.2, hx2.1, hle]
  · have hle : dyadicRight s m j' ≤ dyadicLeft s m j := by
      unfold dyadicRight dyadicLeft
      rw [div_le_div_iff_of_pos_right hpos]
      have hstep : (j' : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      exact mul_le_mul_of_nonneg_left hstep hs.le
    linarith [hx2.2, hx1.1, hle]

lemma dyadInterval_subset_of_interior_inter {s : ℝ} (hs : 0 < s)
    {m m' j j' : ℕ} (hmm : m ≤ m') (hj : j < 2 ^ m) (hj' : j' < 2 ^ m')
    (hinter : (Ioo (dyadicLeft s m j) (dyadicRight s m j) ∩
      Ioo (dyadicLeft s m' j') (dyadicRight s m' j')).Nonempty) :
    dyadInterval s m' j' ⊆ dyadInterval s m j := by
  let d := m' - m
  let k := j' / 2 ^ d
  have hmd : m + d = m' := by omega
  have hsub : dyadInterval s m' j' ⊆ dyadInterval s m k := by
    have h := dyadInterval_subset_ancestor (s := s) hs.le (m := m) (d := d) (j := j')
      (by rwa [hmd])
    rwa [hmd] at h
  rcases hinter with ⟨x, hx⟩
  rcases hx with ⟨hx1, hx2⟩
  have hIoo_sub : Ioo (dyadicLeft s m' j') (dyadicRight s m' j') ⊆
      Ioo (dyadicLeft s m k) (dyadicRight s m k) := by
    apply Ioo_subset_Ioo_of_Icc_subset (dyadicLeft_le_right hs.le m' j')
    simpa only [dyadInterval_eq_Icc_dyadic] using hsub
  have hxk : x ∈ Ioo (dyadicLeft s m k) (dyadicRight s m k) := hIoo_sub hx2
  have hkj : k = j := by
    by_contra hne
    have hdisj := dyadInterval_disjoint_of_ne (s := s) hs (m := m) (j := j) (j' := k)
      (Ne.symm hne)
    exact (Set.disjoint_left.mp hdisj hx1) hxk
  rwa [hkj] at hsub

lemma dyadic_ancestor_eq_of_interval_subset {s : ℝ} (hs : 0 < s)
    {m m' j j' : ℕ} (hm : m ≤ m') (hj' : j' < 2 ^ m')
    (hsub : dyadInterval s m' j' ⊆ dyadInterval s m j) :
    j' / 2 ^ (m' - m) = j := by
  let d := m' - m
  let k := j' / 2 ^ d
  have hmd : m + d = m' := by omega
  have hj'pow : j' < 2 ^ (m + d) := by rwa [hmd]
  have hsubk : dyadInterval s m' j' ⊆ dyadInterval s m k := by
    have h := dyadInterval_subset_ancestor (s := s) hs.le (m := m) (d := d) (j := j') hj'pow
    rwa [hmd] at h
  have hposlen : 0 < dyadicRight s m' j' - dyadicLeft s m' j' := by
    rw [dyadic_length]
    positivity
  have hlt : dyadicLeft s m' j' < dyadicRight s m' j' := by linarith
  let x := (dyadicLeft s m' j' + dyadicRight s m' j') / 2
  have hx' : x ∈ Ioo (dyadicLeft s m' j') (dyadicRight s m' j') := by
    constructor <;> dsimp [x] <;> linarith
  have hx'icc : x ∈ dyadInterval s m' j' := by
    rw [dyadInterval_eq_Icc_dyadic]
    exact ⟨hx'.1.le, hx'.2.le⟩
  have hstrict : ∀ l : ℕ, dyadInterval s m' j' ⊆ dyadInterval s m l →
      x ∈ Ioo (dyadicLeft s m l) (dyadicRight s m l) := by
    intro l hsubI
    have hleft_le : dyadicLeft s m l ≤ dyadicLeft s m' j' := by
      have hleftmem : dyadicLeft s m' j' ∈ dyadInterval s m' j' := by
        rw [dyadInterval_eq_Icc_dyadic]
        exact ⟨le_rfl, dyadicLeft_le_right hs.le _ _⟩
      have hmem := hsubI hleftmem
      rw [dyadInterval_eq_Icc_dyadic] at hmem
      exact hmem.1
    have hright_ge : dyadicRight s m' j' ≤ dyadicRight s m l := by
      have hrightmem : dyadicRight s m' j' ∈ dyadInterval s m' j' := by
        rw [dyadInterval_eq_Icc_dyadic]
        exact ⟨dyadicLeft_le_right hs.le _ _, le_rfl⟩
      have hmem := hsubI hrightmem
      rw [dyadInterval_eq_Icc_dyadic] at hmem
      exact hmem.2
    exact ⟨by linarith [hx'.1, hleft_le], by linarith [hx'.2, hright_ge]⟩
  have hx := hstrict j hsub
  have hxk := hstrict k hsubk
  by_contra hne
  have hdisj := dyadInterval_disjoint_of_ne (s := s) hs (m := m) (j := j) (j' := k)
    (Ne.symm hne)
  exact (Set.disjoint_left.mp hdisj hx) hxk

lemma goodDyadic_leaves_disjoint_of_level_le {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {p q : ℕ × ℕ}
    (hpj : p.2 < 2 ^ p.1) (hqj : q.2 < 2 ^ q.1)
    (hgp : goodDyadicInterval TG δ p.1 p.2)
    (hppar : p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2))
    (hgq : goodDyadicInterval TG δ q.1 q.2)
    (hqpar : q.1 = 0 ∨ ¬ goodDyadicInterval TG δ (q.1 - 1) (q.2 / 2))
    (hle : p.1 ≤ q.1) (hpq : p ≠ q) :
    Disjoint (Ioo (dyadicLeft TG.t₁ p.1 p.2) (dyadicRight TG.t₁ p.1 p.2))
      (Ioo (dyadicLeft TG.t₁ q.1 q.2) (dyadicRight TG.t₁ q.1 q.2)) := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  rcases eq_or_lt_of_le hle with hEq | hLt
  · rw [← hEq] at hxq
    have hij : p.2 = q.2 := by
      by_contra hne
      have hdisj := dyadInterval_disjoint_of_ne (s := TG.t₁) hs (m := p.1)
        (j := p.2) (j' := q.2) hne
      exact (Set.disjoint_left.mp hdisj hxp) hxq
    exact hpq (Prod.ext hEq hij)
  · have hq1 : 1 ≤ q.1 := by omega
    have hqpar_lt : q.2 / 2 < 2 ^ (q.1 - 1) := by
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ q.1 = 2 * 2 ^ (q.1 - 1) := by
        have hq : q.1 = (q.1 - 1) + 1 := by omega
        calc 2 ^ q.1 = 2 ^ ((q.1 - 1) + 1) := congrArg (fun n => 2 ^ n) hq
          _ = 2 ^ (q.1 - 1) * 2 := pow_succ _ _
          _ = 2 * 2 ^ (q.1 - 1) := by ring
      simpa [hpow] using hqj
    have hpar_sub : dyadInterval TG.t₁ q.1 q.2 ⊆
        dyadInterval TG.t₁ (q.1 - 1) (q.2 / 2) :=
      dyadInterval_subset_parent hs.le hq1 hqj
    have hIoo_qpar : x ∈ Ioo (dyadicLeft TG.t₁ (q.1 - 1) (q.2 / 2))
        (dyadicRight TG.t₁ (q.1 - 1) (q.2 / 2)) := by
      have hsubIoo := Ioo_subset_Ioo_of_Icc_subset
        (dyadicLeft_le_right hs.le q.1 q.2)
        (by simpa only [dyadInterval_eq_Icc_dyadic] using hpar_sub)
      exact hsubIoo hxq
    let d := (q.1 - 1) - p.1
    let k := (q.2 / 2) / 2 ^ d
    have hake : q.2 / 2 < 2 ^ (p.1 + d) := by
      have hd : p.1 + d = q.1 - 1 := by omega
      rwa [hd]
    have hanc_qpar : dyadInterval TG.t₁ (q.1 - 1) (q.2 / 2) ⊆
        dyadInterval TG.t₁ p.1 k := by
      have h := dyadInterval_subset_ancestor (s := TG.t₁) hs.le
        (m := p.1) (d := d) (j := q.2 / 2) hake
      rwa [show p.1 + d = q.1 - 1 by omega] at h
    have hIoo_k : x ∈ Ioo (dyadicLeft TG.t₁ p.1 k) (dyadicRight TG.t₁ p.1 k) := by
      have hsubIoo := Ioo_subset_Ioo_of_Icc_subset
        (dyadicLeft_le_right hs.le (q.1 - 1) (q.2 / 2))
        (by simpa only [dyadInterval_eq_Icc_dyadic] using hanc_qpar)
      exact hsubIoo hIoo_qpar
    have hk : k = p.2 := by
      by_contra hne
      have hdisj := dyadInterval_disjoint_of_ne (s := TG.t₁) hs (m := p.1)
        (j := p.2) (j' := k) (Ne.symm hne)
      exact (Set.disjoint_left.mp hdisj hxp) hIoo_k
    have hgoodpar : goodDyadicInterval TG δ (q.1 - 1) (q.2 / 2) := by
      have hgoodanc : goodDyadicInterval TG δ p.1 k := by
        rw [hk]
        exact hgp
      have h := goodDyadicInterval_of_ancestor_add TG hs
        (m := p.1) (d := d) (j := q.2 / 2) hake hgoodanc
      rwa [show p.1 + d = q.1 - 1 by omega] at h
    rcases hqpar with hq0 | hqnot
    · omega
    · exact hqnot hgoodpar

lemma badDyadicInterval_exists_pair {k : ℕ} (TG : TestGroup k) {m j : ℕ}
    (hs : 0 < TG.t₁) (hj : j < 2 ^ m)
    (hbase : (TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2)
    (hbad : badDyadicInterval TG m j) :
    ∃ (i j' : Fin k) (t : ℝ), TG.sim i j' ∧
      t ∈ dyadInterval TG.t₁ m j ∧
      TG.r i j' t < (2 * (k : ℝ) ^ 2 * (TG.t₁ / (2 : ℝ) ^ m) ^ 2 / TG.N) ^ ((1 : ℝ) / 3) := by
  have hle : dyadicLeft TG.t₁ m j ≤ dyadicRight TG.t₁ m j :=
    dyadicLeft_le_right hs.le m j
  have hsub : Icc (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ⊆ TG.J := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by
      unfold dyadicLeft
      exact div_nonneg (mul_nonneg hs.le (Nat.cast_nonneg j)) (by positivity)) ht.1
    have ht1 : t ≤ TG.t₁ := le_trans ht.2 (dyadicRight_le_of_lt hs.le hj)
    change t ∈ Icc TG.t₀ TG.t₁
    rw [TG.ht₀]
    exact ⟨ht0, ht1⟩
  have hbase' : (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 * (1 + TG.L₀) ≤ 1 / 2 := by
    rw [dyadic_length]; exact hbase
  have hbad' : 1 < (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) := hbad
  obtain ⟨i, j', t, hsim, ht, hr⟩ :=
    exists_pair_of_intervalB_bad TG.toGroupSystem hle hsub hbase' hbad'
  refine ⟨i, j', t, hsim, ?_, ?_⟩
  · rw [dyadInterval_eq_Icc_dyadic]
    exact ht
  · have hℓ : dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j = TG.t₁ / (2 : ℝ) ^ m :=
      dyadic_length TG.t₁ m j
    simpa [hℓ] using hr

/-- If an interval `[u, v]` of length at most `K L` is hit by `M` consecutive intervals of the
form `[j L, (j+1) L]`, then `M ≤ ⌈K⌉ + 3`.  This is a purely elementary lattice count. -/
lemma card_Icc_ceil_floor_le {u v L K : ℝ} (hL : 0 < L) (hu : 0 ≤ u) (huv : u ≤ v)
    (hK : v - u ≤ K * L) :
    (Finset.Icc (Nat.ceil (u / L) - 1) (Nat.floor (v / L))).card ≤ Nat.ceil K + 3 := by
  set c : ℕ := Nat.ceil (u / L)
  set f : ℕ := Nat.floor (v / L)
  have hc : u / L ≤ (c : ℝ) := Nat.le_ceil _
  have hf : (f : ℝ) ≤ v / L := Nat.floor_le (div_nonneg (hu.trans huv) hL.le)
  by_cases hc0 : c = 0
  · have hcard : (Finset.Icc (c - 1) f).card = f + 1 := by
      rw [show c - 1 = 0 by omega, Nat.card_Icc]; simp
    have hu0 : u = 0 := by
      have hul : u / L ≤ 0 := by
        simpa [c, hc0] using hc
      have hz : u / L = 0 := le_antisymm hul (by positivity)
      rw [div_eq_zero_iff] at hz
      rcases hz with h | h
      · exact h
      · exact absurd h (ne_of_gt hL)
    have hfK : (f : ℝ) ≤ K := by
      have h1 : (f : ℝ) ≤ v / L := hf
      have h2 : v / L ≤ K := by
        rw [div_le_iff₀ hL]
        simpa [hu0] using hK
      linarith
    have hfK' : f ≤ Nat.ceil K := by
      have h4 : (K : ℝ) ≤ (Nat.ceil K : ℝ) := by exact_mod_cast Nat.le_ceil K
      have : (f : ℝ) ≤ (Nat.ceil K : ℝ) := hfK.trans h4
      exact_mod_cast this
    rw [hcard]
    omega
  · have hcpos : 1 ≤ c := Nat.pos_of_ne_zero hc0
    have hcard : (Finset.Icc (c - 1) f).card = f + 1 - (c - 1) := Nat.card_Icc _ _
    by_cases hle : c - 1 ≤ f + 1
    · have hcast : ((Finset.Icc (c - 1) f).card : ℝ) = (f : ℝ) + 1 - ((c : ℝ) - 1) := by
        rw [hcard, Nat.cast_sub hle]
        have hc1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
          rw [Nat.cast_sub hcpos]; norm_num
        rw [hc1]
        push_cast
        ring
      have hc' : (u / L) - 1 ≤ (c : ℝ) - 1 := by linarith
      have h1 : (f : ℝ) + 1 - ((c : ℝ) - 1) ≤ (v / L) + 1 - (u / L - 1) := by linarith
      have h2 : (v / L) + 1 - (u / L - 1) = (v - u) / L + 2 := by
        field_simp [ne_of_gt hL]; ring
      have h3 : (v - u) / L ≤ K := by rw [div_le_iff₀ hL]; exact hK
      have h4 : (K : ℝ) ≤ (Nat.ceil K : ℝ) := by exact_mod_cast Nat.le_ceil K
      have hbound : ((Finset.Icc (c - 1) f).card : ℝ) ≤ (Nat.ceil K : ℝ) + 3 := by
        linarith [hcast, h1, h2, h3, h4]
      have : (Finset.Icc (c - 1) f).card ≤ Nat.ceil K + 3 := by exact_mod_cast hbound
      exact this
    · have hempty : Finset.Icc (c - 1) f = ∅ := by
        rw [Finset.Icc_eq_empty_iff]; omega
      simp [hempty]

/-- At most `⌈K⌉ + 3` level-`m` dyadic intervals of `[0, s]` meet a given interval
`[u, v] ⊆ [0, s]` of length at most `K * (s / 2^m)`. -/
lemma card_dyadic_meet_Icc_le {s : ℝ} (hs : 0 < s) (m : ℕ) {u v K : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hK : v - u ≤ K * (s / (2 : ℝ) ^ m)) :
    (Finset.univ.filter (fun j : Fin (2 ^ m) =>
        (Icc u v ∩ dyadInterval s m j).Nonempty)).card ≤ Nat.ceil K + 3 := by
  classical
  set L : ℝ := s / (2 : ℝ) ^ m
  have hL : 0 < L := by
    have : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    exact div_pos hs this
  have hsub : (Finset.univ.filter (fun j : Fin (2 ^ m) =>
        (Icc u v ∩ dyadInterval s m j).Nonempty)).image
          (fun j : Fin (2 ^ m) => (j : ℕ)) ⊆
      Finset.Icc (Nat.ceil (u / L) - 1) (Nat.floor (v / L)) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨j', hj'P, hj'eq⟩
    rcases Finset.mem_filter.mp hj'P with ⟨_, hP⟩
    rcases hP with ⟨t, htuv, htd⟩
    have hlow : (j' : ℝ) * L ≤ t := by
      have h := htd.1
      have heq : s * (j' : ℝ) / (2 : ℝ) ^ m = (j' : ℝ) * L := by
        simp only [L]; ring
      rwa [heq] at h
    have hup : t ≤ ((j' : ℝ) + 1) * L := by
      have h := htd.2
      have heq : s * ((j' : ℝ) + 1) / (2 : ℝ) ^ m = ((j' : ℝ) + 1) * L := by
        simp only [L]; ring
      rwa [heq] at h
    have hc_le : Nat.ceil (u / L) ≤ (j' : ℕ) + 1 := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ hL]
      push_cast
      linarith [htuv.1, hup]
    have hj_le : (j' : ℕ) ≤ Nat.floor (v / L) := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hL]
      linarith [hlow, htuv.2]
    have hmem : (j' : ℕ) ∈ Finset.Icc (Nat.ceil (u / L) - 1) (Nat.floor (v / L)) := by
      rw [Finset.mem_Icc]
      constructor <;> omega
    rw [← hj'eq]
    exact hmem
  have hinj : Function.Injective (fun j : Fin (2 ^ m) => (j : ℕ)) :=
    fun a b h => Fin.ext h
  have hcard : (Finset.univ.filter (fun j : Fin (2 ^ m) =>
        (Icc u v ∩ dyadInterval s m j).Nonempty)).card =
      ((Finset.univ.filter (fun j : Fin (2 ^ m) =>
        (Icc u v ∩ dyadInterval s m j).Nonempty)).image
          (fun j : Fin (2 ^ m) => (j : ℕ))).card := by
    rw [Finset.card_image_of_injective _ hinj]
  rw [hcard]
  refine (Finset.card_le_card hsub).trans ?_
  refine card_Icc_ceil_floor_le hL hu0 huv ?_
  simpa [L] using hK

/-- If a subset `E ⊆ [0, s]` is covered by `C` intervals of length at most
`K * (s / 2^m)`, then at most `C * (⌈K⌉ + 3)` level-`m` dyadic intervals of `[0, s]` meet `E`. -/
lemma card_dyadic_meet_cover_le {s : ℝ} (hs : 0 < s) (m : ℕ) {E : Set ℝ}
    (hE : E ⊆ Icc 0 s) {C : ℕ} {K : ℝ} (_hK : 0 ≤ K)
    (h : CoveredByIntervals E C (K * (s / (2 : ℝ) ^ m))) :
    (Finset.univ.filter (fun j : Fin (2 ^ m) =>
        (E ∩ dyadInterval s m j).Nonempty)).card ≤ C * (Nat.ceil K + 3) := by
  classical
  rcases h with ⟨n, I, hn, hlen, hcov⟩
  let A : Fin n → Finset (Fin (2 ^ m)) := fun r =>
    Finset.univ.filter (fun j : Fin (2 ^ m) =>
      (Icc (max 0 (I r).1) (min s (I r).2) ∩ dyadInterval s m j).Nonempty)
  have hA_card : ∀ r : Fin n, (A r).card ≤ Nat.ceil K + 3 := by
    intro r
    by_cases hab : max 0 (I r).1 ≤ min s (I r).2
    · have hlen_r : min s (I r).2 - max 0 (I r).1 ≤ K * (s / (2 : ℝ) ^ m) := by
        have h1 : (I r).1 ≤ max 0 (I r).1 := le_max_right _ _
        have h2 : min s (I r).2 ≤ (I r).2 := min_le_right _ _
        have h3 : min s (I r).2 - max 0 (I r).1 ≤ (I r).2 - (I r).1 := by linarith
        exact h3.trans ((hlen r).2)
      exact card_dyadic_meet_Icc_le hs m (le_max_left _ _) hab hlen_r
    · have hempty : Icc (max 0 (I r).1) (min s (I r).2) = ∅ := Set.Icc_eq_empty hab
      have : A r = ∅ := by ext j; simp [A, hempty]
      simp [this]
  let B : Finset (Fin (2 ^ m)) :=
    Finset.univ.filter (fun j : Fin (2 ^ m) => (E ∩ dyadInterval s m j).Nonempty)
  have hsub : B ⊆ Finset.univ.biUnion A := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hP⟩
    rcases hP with ⟨t, htE, htd⟩
    have ht0s : t ∈ Icc 0 s := hE htE
    rcases Set.mem_iUnion.mp (hcov htE) with ⟨r, htr⟩
    have hAmem : j ∈ A r := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨t, ⟨⟨max_le ht0s.1 htr.1, le_min ht0s.2 htr.2⟩, htd⟩⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hAmem⟩
  calc B.card ≤ (Finset.univ.biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ r : Fin n, (A r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin n, (Nat.ceil K + 3) :=
        Finset.sum_le_sum fun r _ => hA_card r
    _ = n * (Nat.ceil K + 3) := by simp
    _ ≤ C * (Nat.ceil K + 3) := Nat.mul_le_mul_right _ hn

/-- Finite union of interval-covering statements, with the covering constants added. -/
lemma CoveredByIntervals.biUnion_finset {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    {C : ι → ℕ} {len : ℝ}
    (h : ∀ i ∈ s, CoveredByIntervals (E i) (C i) len) :
    CoveredByIntervals (⋃ i ∈ s, E i) (∑ i ∈ s, C i) len := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using CoveredByIntervals.empty len
  | insert a s ha ih =>
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
        ext x
        simp only [mem_iUnion, Finset.mem_insert, mem_union, exists_prop]
        constructor
        · rintro ⟨i, rfl | hi, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨i, hi, hx⟩
        · rintro (hx | ⟨i, hi, hx⟩)
          · exact ⟨a, Or.inl rfl, hx⟩
          · exact ⟨i, Or.inr hi, hx⟩
      rw [hunion, Finset.sum_insert ha]
      exact CoveredByIntervals.union h1 h2

/-- The real-power identity
`(N * (2 k² ℓ² / N)^{1/3})^{-1/2} = N^{-1/3} * (2 k² ℓ²)^{-1/6}` used to control the speed
threshold `Q` below. -/
lemma rpow_Q_eq (N k ℓ : ℝ) (hN : 0 < N) :
    (N * (2 * k ^ 2 * ℓ ^ 2 / N) ^ ((1 : ℝ) / 3)) ^ (-(1 : ℝ) / 2)
      = N ^ (-(1 : ℝ) / 3) * (2 * k ^ 2 * ℓ ^ 2) ^ (-(1 : ℝ) / 6) := by
  have hC : 0 ≤ 2 * k ^ 2 * ℓ ^ 2 := by positivity
  have hNle : 0 ≤ N := hN.le
  have h1 : (2 * k ^ 2 * ℓ ^ 2 / N) ^ ((1 : ℝ) / 3) =
      (2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3) :=
    Real.div_rpow hC hNle _
  rw [h1]
  have h2 : N * ((2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)) =
      N ^ ((2 : ℝ) / 3) * (2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3) := by
    have hNdiv : N / N ^ ((1 : ℝ) / 3) = N ^ ((2 : ℝ) / 3) := by
      have hpow_add : N ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3) = N := by
        rw [← Real.rpow_add hN]
        norm_num
      field_simp [Real.rpow_pos_of_pos hN _]
      simpa [mul_comm] using hpow_add.symm
    calc N * ((2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3))
        = (N / N ^ ((1 : ℝ) / 3)) * (2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3) := by ring
      _ = N ^ ((2 : ℝ) / 3) * (2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3) := by rw [hNdiv]
  rw [h2]
  have h3 : (N ^ ((2 : ℝ) / 3) * (2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3)) ^ (-(1 : ℝ) / 2) =
      (N ^ ((2 : ℝ) / 3)) ^ (-(1 : ℝ) / 2) *
        ((2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3)) ^ (-(1 : ℝ) / 2) :=
    Real.mul_rpow (Real.rpow_nonneg hNle _) (Real.rpow_nonneg hC _)
  rw [h3]
  have h4 : (N ^ ((2 : ℝ) / 3)) ^ (-(1 : ℝ) / 2) = N ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_mul hNle]
    norm_num
  have h5 : ((2 * k ^ 2 * ℓ ^ 2) ^ ((1 : ℝ) / 3)) ^ (-(1 : ℝ) / 2) =
      (2 * k ^ 2 * ℓ ^ 2) ^ (-(1 : ℝ) / 6) := by
    rw [← Real.rpow_mul hC]
    norm_num
  rw [h4, h5]

/-- The square identity `(p/Q)^2 = 2 k² ℓ²` for `p = (2 k² ℓ² / N)^{1/3}` and
`Q = (N p)^{-1/2}`. -/
lemma p_div_Q_sq (N k ℓ : ℝ) (hN : 0 < N) (hk : 0 < k) (hℓ : 0 < ℓ) :
    ((2 * k ^ 2 * ℓ ^ 2 / N) ^ ((1 : ℝ) / 3) /
      (N * (2 * k ^ 2 * ℓ ^ 2 / N) ^ ((1 : ℝ) / 3)) ^ (-(1 : ℝ) / 2)) ^ 2
      = 2 * k ^ 2 * ℓ ^ 2 := by
  set p : ℝ := (2 * k ^ 2 * ℓ ^ 2 / N) ^ ((1 : ℝ) / 3)
  set Q : ℝ := (N * p) ^ (-(1 : ℝ) / 2)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos (div_pos (by positivity) hN) _
  have hNp_pos : 0 < N * p := mul_pos hN hp_pos
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hNp_pos _
  have hQ2 : Q ^ 2 = (N * p)⁻¹ := by
    simp only [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp_pos.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv, mul_comm]
  have hp3 : p ^ 3 = 2 * k ^ 2 * ℓ ^ 2 / N := by
    simp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * k ^ 2 * ℓ ^ 2 / N)]
    norm_num
  have hdiv : (p / Q) ^ 2 = p ^ 2 / Q ^ 2 := by field_simp
  rw [hdiv, hQ2]
  have : p ^ 2 / (N * p)⁻¹ = N * p ^ 3 := by
    field_simp [ne_of_gt hN, ne_of_gt hp_pos]
  rw [this, hp3]
  field_simp [ne_of_gt hN]

/-! ### Elementary dyadic depth and node counting lemmas -/

lemma le_pow_two_of_logb {x : ℝ} (hx : 0 < x) :
    x ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) := by
  have hle : Real.logb 2 x ≤ (Nat.ceil (Real.logb 2 x) : ℝ) := Nat.le_ceil _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hx, Real.rpow_natCast] at hpow

lemma two_pow_ceil_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) ≤ 2 * x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlogb_nn : 0 ≤ Real.logb 2 x := by
    rw [Real.logb]
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_nonneg hlogx hlog2.le
  have hlt : ((Nat.ceil (Real.logb 2 x) : ℕ) : ℝ) < Real.logb 2 x + 1 :=
    Nat.ceil_lt_add_one hlogb_nn
  have hpow : (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) ≤
      (2 : ℝ) ^ (Real.logb 2 x + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
  have hcalc : (2 : ℝ) ^ (Real.logb 2 x + 1) = 2 * x := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hxpos]
    norm_num
    ring
  linarith

lemma sum_range_two_pow (n : ℕ) :
    (∑ m ∈ Finset.range n, 2 ^ m) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have h : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega

/-- Nodes with dyadic interval length exceeding `c` number at most `2 s / c`; this is the
elementary geometric-series count behind the adaptive partition. -/
lemma sum_long_levels_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (D : ℕ) :
    (∑ m ∈ Finset.range (D + 1), if c < s / (2 : ℝ) ^ m then ((2 : ℕ) ^ m : ℝ) else 0)
      ≤ 2 * s / c := by
  rw [← Finset.sum_filter]
  by_cases hsc : s ≤ c
  · have hzero : (Finset.range (D + 1)).filter (fun m => c < s / (2 : ℝ) ^ m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
        have : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        exact_mod_cast this
      have hdiv : s / (2 : ℝ) ^ m ≤ s := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
        nlinarith [hs.le, hpow1]
      linarith
    rw [hzero]
    simp
    exact div_nonneg (mul_nonneg (by norm_num) hs.le) hc.le
  · push Not at hsc
    let x : ℝ := s / c
    have hx1 : 1 ≤ x := by
      rw [le_div_iff₀ hc]
      linarith
    let M := Nat.ceil (Real.logb 2 x)
    have hMge : x ≤ (2 : ℝ) ^ M := le_pow_two_of_logb (div_pos hs hc)
    have hMle : (2 : ℝ) ^ M ≤ 2 * x := two_pow_ceil_logb_le hx1
    have hsubset : (Finset.range (D + 1)).filter (fun m => c < s / (2 : ℝ) ^ m) ⊆
        Finset.range M := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_range]
      rcases hm with ⟨_, hlt⟩
      by_contra hnot
      have hMm : M ≤ m := by omega
      have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hMm
      have hdiv : s / (2 : ℝ) ^ m ≤ s / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_left hs.le (by positivity) h2
      have hdivx : s / x = c := by
        simp only [x]
        field_simp [ne_of_gt hc]
      have hxle : s / (2 : ℝ) ^ M ≤ c := by
        have : s / (2 : ℝ) ^ M ≤ s / x :=
          div_le_div_of_nonneg_left hs.le (div_pos hs hc) hMge
        rwa [hdivx] at this
      linarith
    calc (∑ m ∈ (Finset.range (D + 1)).filter (fun m => c < s / (2 : ℝ) ^ m),
            ((2 : ℕ) ^ m : ℝ))
        ≤ ∑ m ∈ Finset.range M, ((2 : ℕ) ^ m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun i _ _ => by positivity)
      _ = ((2 ^ M - 1 : ℕ) : ℝ) := by
            have h := sum_range_two_pow M
            have hcast : (∑ m ∈ Finset.range M, ((2 : ℕ) ^ m : ℝ))
                = ((∑ m ∈ Finset.range M, (2 : ℕ) ^ m : ℕ) : ℝ) := by
              push_cast
              rfl
            rw [hcast, h]
      _ ≤ 2 * s / c := by
            have hsub : ((2 ^ M - 1 : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le (2 ^ M) 1
            have hcast2 : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by
              norm_num [Nat.cast_pow]
            calc ((2 ^ M - 1 : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := hsub
              _ = (2 : ℝ) ^ M := hcast2
              _ ≤ 2 * x := hMle
              _ = 2 * s / c := by simp [x]; ring

/-- The depth at which every dyadic interval is certainly good, assuming a uniform upper bound
`B(I) ≤ CB N²`. -/
noncomputable def dyadicDepth (N CB : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (N * (1 + Real.sqrt CB)))

lemma good_dyadic_level_depth {k : ℕ} (TG : TestGroup k) {δ CB : ℝ}
    (hs : 0 < TG.t₁) (hδ1 : TG.N⁻¹ ≤ δ) (hCB : 0 ≤ CB)
    (hBbound : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤ CB * TG.N ^ 2)
    {j : ℕ} (hj : j < 2 ^ dyadicDepth TG.N CB) :
    goodDyadicInterval TG δ (dyadicDepth TG.N CB) j := by
  let D := dyadicDepth TG.N CB
  let X : ℝ := TG.N * (1 + Real.sqrt CB)
  have hNpos : 0 < TG.N := TG.hN
  have hXpos : 0 < X := by
    have hsqrt : 0 ≤ Real.sqrt CB := Real.sqrt_nonneg CB
    have h1 : (0 : ℝ) < 1 + Real.sqrt CB := by linarith
    exact mul_pos hNpos h1
  have hXpow : X ≤ (2 : ℝ) ^ D := le_pow_two_of_logb hXpos
  have h2Dpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have h2DgeN : TG.N ≤ (2 : ℝ) ^ D := by
    have hsqrt : 0 ≤ Real.sqrt CB := Real.sqrt_nonneg CB
    have h1 : TG.N ≤ X := by
      have : X = TG.N * (1 + Real.sqrt CB) := rfl
      nlinarith
    exact h1.trans hXpow
  have hδN : 1 ≤ δ * TG.N := by
    have := mul_le_mul_of_nonneg_right hδ1 hNpos.le
    rwa [inv_mul_cancel₀ (ne_of_gt hNpos)] at this
  have hlen_le_delta : dyadicRight TG.t₁ D j - dyadicLeft TG.t₁ D j ≤ δ := by
    rw [dyadic_length]
    have h1 : TG.t₁ / (2 : ℝ) ^ D ≤ TG.t₁ / TG.N :=
      div_le_div_of_nonneg_left hs.le hNpos h2DgeN
    have h2 : TG.t₁ / TG.N ≤ 1 / TG.N :=
      div_le_div_of_nonneg_right TG.s_le_one hNpos.le
    have h3 : 1 / TG.N ≤ δ := by
      rw [div_le_iff₀ hNpos]
      exact hδN
    exact h1.trans (h2.trans h3)
  have hIle : intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j) (dyadicRight TG.t₁ D j) ≤
      CB * TG.N ^ 2 := hBbound D j hj
  have hlen_sq_le : (dyadicRight TG.t₁ D j - dyadicLeft TG.t₁ D j) ^ 2 ≤
      (1 / (2 : ℝ) ^ D) ^ 2 := by
    rw [dyadic_length]
    have hdiv : TG.t₁ / (2 : ℝ) ^ D ≤ 1 / (2 : ℝ) ^ D :=
      div_le_div_of_nonneg_right TG.s_le_one h2Dpos.le
    have hnonneg : 0 ≤ TG.t₁ / (2 : ℝ) ^ D := by positivity
    exact pow_le_pow_left₀ hnonneg hdiv 2
  have hBnn : 0 ≤ intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j)
      (dyadicRight TG.t₁ D j) := by
    refine intervalB_nonneg TG.toGroupSystem (dyadicLeft_le_right hs.le D j) ?_
    rw [← dyadInterval_eq_Icc_dyadic]
    exact dyadInterval_subset_J TG hs hj
  have hprod_le : (dyadicRight TG.t₁ D j - dyadicLeft TG.t₁ D j) ^ 2 *
        intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j) (dyadicRight TG.t₁ D j) ≤
      (1 / (2 : ℝ) ^ D) ^ 2 * (CB * TG.N ^ 2) := by
    calc (dyadicRight TG.t₁ D j - dyadicLeft TG.t₁ D j) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j) (dyadicRight TG.t₁ D j)
        ≤ (1 / (2 : ℝ) ^ D) ^ 2 *
          intervalB TG.toGroupSystem (dyadicLeft TG.t₁ D j) (dyadicRight TG.t₁ D j) := by
            exact mul_le_mul_of_nonneg_right hlen_sq_le hBnn
      _ ≤ (1 / (2 : ℝ) ^ D) ^ 2 * (CB * TG.N ^ 2) := by
            exact mul_le_mul_of_nonneg_left hIle (by positivity)
  have hfinal : (1 / (2 : ℝ) ^ D) ^ 2 * (CB * TG.N ^ 2) ≤ 1 := by
    have hsq : TG.N * Real.sqrt CB ≤ (2 : ℝ) ^ D := by
      have hsqrt : 0 ≤ Real.sqrt CB := Real.sqrt_nonneg CB
      have hle1 : TG.N * Real.sqrt CB ≤ TG.N * (1 + Real.sqrt CB) := by
        have : TG.N * (1 + Real.sqrt CB) = TG.N + TG.N * Real.sqrt CB := by ring
        nlinarith
      exact hle1.trans hXpow
    have hNsqCB : TG.N ^ 2 * CB ≤ ((2 : ℝ) ^ D) ^ 2 := by
      have hnonneg : 0 ≤ TG.N * Real.sqrt CB := by positivity
      have hsq2 : (TG.N * Real.sqrt CB) ^ 2 ≤ ((2 : ℝ) ^ D) ^ 2 :=
        pow_le_pow_left₀ hnonneg hsq 2
      have hsqrt_sq : (Real.sqrt CB) ^ 2 = CB := Real.sq_sqrt hCB
      nlinarith [hsq2, hsqrt_sq]
    have hden : (0 : ℝ) < ((2 : ℝ) ^ D) ^ 2 := by positivity
    have heq : (1 / (2 : ℝ) ^ D) ^ 2 * (CB * TG.N ^ 2) =
        (CB * TG.N ^ 2) / ((2 : ℝ) ^ D) ^ 2 := by
      field_simp [ne_of_gt h2Dpos]
    rw [heq, div_le_one hden]
    nlinarith [hNsqCB]
  exact ⟨hlen_le_delta, hprod_le.trans hfinal⟩

/-- The `2^m` dyadic intervals at level `m`, indexed by `m × ℕ`. -/
noncomputable def dyadicLevelNodes (m : ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.image (fun j : Fin (2 ^ m) => (m, (j : ℕ)))

/-- All dyadic nodes at levels `0, ..., D`. -/
noncomputable def dyadicNodes (D : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (D + 1)).biUnion (fun m => dyadicLevelNodes m)

lemma card_dyadicLevelNodes (m : ℕ) : (dyadicLevelNodes m).card = 2 ^ m := by
  unfold dyadicLevelNodes
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Fin.ext (by simpa using congrArg Prod.snd h)

lemma mem_dyadicLevelNodes {m j : ℕ} :
    (m, j) ∈ dyadicLevelNodes m ↔ j < 2 ^ m := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨a, _, ha⟩
    have hj : (a : ℕ) = j := by simpa using congrArg Prod.snd ha
    rw [← hj]
    exact a.isLt
  · intro hj
    exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

lemma mem_dyadicNodes {D m j : ℕ} :
    (m, j) ∈ dyadicNodes D ↔ m ≤ D ∧ j < 2 ^ m := by
  unfold dyadicNodes
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨m', hm', hmem⟩
    rw [Finset.mem_range] at hm'
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    have hfirst : m' = m := by simpa using congrArg Prod.fst ha
    subst hfirst
    have hj : (a : ℕ) = j := by simpa using congrArg Prod.snd ha
    refine ⟨by omega, ?_⟩
    rw [← hj]
    exact a.isLt
  · rintro ⟨hmD, hj⟩
    refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmD), ?_⟩
    exact (mem_dyadicLevelNodes).mpr hj

lemma card_bad_dyadicLevelNodes_le {k : ℕ} (TG : TestGroup k) (m : ℕ) (Cbad : ℕ)
    (h : (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card ≤
      Cbad) :
    ((dyadicLevelNodes m).filter
      (fun p : ℕ × ℕ => badDyadicInterval TG p.1 p.2)).card ≤ Cbad := by
  have hEq : (dyadicLevelNodes m).filter
      (fun p : ℕ × ℕ => badDyadicInterval TG p.1 p.2) =
      (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).image
        (fun j : Fin (2 ^ m) => (m, (j : ℕ))) := by
    unfold dyadicLevelNodes
    rw [Finset.filter_image]
  rw [hEq, Finset.card_image_of_injective]
  · exact h
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Prod.snd hab)

lemma card_nodes_length_gt_le (D : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ((dyadicNodes D).filter (fun p : ℕ × ℕ => c < s / (2 : ℝ) ^ p.1)).card ≤ 2 * s / c := by
  let U : Finset (ℕ × ℕ) := (Finset.range (D + 1)).biUnion (fun m =>
    if c < s / (2 : ℝ) ^ m then dyadicLevelNodes m else ∅)
  have hsub : (dyadicNodes D).filter (fun p : ℕ × ℕ => c < s / (2 : ℝ) ^ p.1) ⊆ U := by
    rintro ⟨m, j⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpNodes, hpCond⟩
    rw [mem_dyadicNodes] at hpNodes
    rcases hpNodes with ⟨hmD, hj⟩
    refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · rw [if_pos hpCond]
      exact (mem_dyadicLevelNodes).mpr hj
  have hcard_U : U.card ≤
      ∑ m ∈ Finset.range (D + 1),
        (if c < s / (2 : ℝ) ^ m then dyadicLevelNodes m else ∅).card :=
    Finset.card_biUnion_le
  have hsum_eq : (∑ m ∈ Finset.range (D + 1),
        (if c < s / (2 : ℝ) ^ m then dyadicLevelNodes m else ∅).card) =
      ∑ m ∈ Finset.range (D + 1), (if c < s / (2 : ℝ) ^ m then (2 : ℕ) ^ m else 0) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hcond : c < s / (2 : ℝ) ^ m <;> simp [hcond, card_dyadicLevelNodes]
  have hreal : (U.card : ℝ) ≤
      ∑ m ∈ Finset.range (D + 1),
        (if c < s / (2 : ℝ) ^ m then ((2 : ℕ) ^ m : ℝ) else 0) := by
    have h1 : (U.card : ℝ) ≤
        ((∑ m ∈ Finset.range (D + 1),
          (if c < s / (2 : ℝ) ^ m then (2 : ℕ) ^ m else 0) : ℕ) : ℝ) := by
      exact_mod_cast (hcard_U.trans_eq hsum_eq)
    have hcast : ((∑ m ∈ Finset.range (D + 1),
          (if c < s / (2 : ℝ) ^ m then (2 : ℕ) ^ m else 0) : ℕ) : ℝ) =
        ∑ m ∈ Finset.range (D + 1),
          (if c < s / (2 : ℝ) ^ m then ((2 : ℕ) ^ m : ℝ) else 0) := by
      push_cast
      rfl
    linarith
  have hfilt : ((dyadicNodes D).filter
      (fun p : ℕ × ℕ => c < s / (2 : ℝ) ^ p.1)).card ≤ U.card :=
    Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hfilt).trans (hreal.trans (sum_long_levels_le hs hc D))

/-- **At each dyadic level there are only `O(1)` bad intervals**
(the deterministic core of Step 1 of Lemma `l:poly`).  The constant is independent of the
level `m`, of `N`, and of the test group. -/
theorem exists_bad_dyadic_card_le (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ Cbad : ℕ, ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k), TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
      ∀ (hs : 0 < TG.t₁) (m : ℕ),
        ((TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + L₀) ≤ 1 / 2) →
        (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card ≤ Cbad := by
  classical
  by_cases hks0 : k_star = 0
  · refine ⟨1, ?_⟩
    intro k hk TG hL hG_eq hC hE hs m hbase
    have hk0 : k = 0 := by omega
    subst hk0
    have hempty : Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ hbad
      obtain ⟨i, _, _, _, _, _⟩ :=
        badDyadicInterval_exists_pair TG hs j.isLt (by simpa [hL] using hbase) hbad
      exact Fin.elim0 i
    rw [hempty]
    simp
  · have hks_pos : 1 ≤ k_star := Nat.pos_of_ne_zero hks0
    let a_occ : ℝ := (2 * (k_star : ℝ) ^ 2) ^ (-(1 : ℝ) / 6)
    have ha_occ_pos : 0 < a_occ := by
      unfold a_occ
      exact Real.rpow_pos_of_pos (by positivity) _
    have ha_occ_le_one : a_occ ≤ 1 := by
      unfold a_occ
      have hksR : (1 : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hks_pos
      have hbase : (1 : ℝ) ≤ 2 * (k_star : ℝ) ^ 2 := by nlinarith [sq_nonneg (k_star : ℝ)]
      have h := Real.rpow_le_rpow_of_exponent_le hbase
        (show (-(1 : ℝ) / 6) ≤ 0 by norm_num)
      simpa using h
    obtain ⟨Cocc, hCocc⟩ := proposition_1_1 k_star L₀ G 0 a_occ hL₀ hG le_rfl ha_occ_pos
    let K : ℝ := Real.sqrt 2 * (k_star : ℝ)
    have hK_nonneg : 0 ≤ K := by
      unfold K
      positivity
    let Cbad : ℕ := k_star ^ 2 * Cocc * (Nat.ceil K + 3)
    refine ⟨Cbad, ?_⟩
    intro k hk TG hL hG_eq hC hE hs m hbase
    by_cases hk0 : k = 0
    · subst hk0
      have hempty : Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hbad
        obtain ⟨i, _, _, _, _, _⟩ :=
          badDyadicInterval_exists_pair TG hs j.isLt (by simpa [hL] using hbase) hbad
        exact Fin.elim0 i
      rw [hempty]
      simp
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkR_pos : 0 < (k : ℝ) := by exact_mod_cast hk_pos
    have hk_le_ksR : (k : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hk
    let ℓ : ℝ := TG.t₁ / (2 : ℝ) ^ m
    let p : ℝ := (2 * (k : ℝ) ^ 2 * ℓ ^ 2 / TG.N) ^ ((1 : ℝ) / 3)
    let Q : ℝ := (TG.N * p) ^ (-(1 : ℝ) / 2)
    have hℓ_pos : 0 < ℓ := div_pos hs (by positivity)
    have hℓ_le_one : ℓ ≤ 1 := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
        have : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        exact_mod_cast this
      calc ℓ = TG.t₁ / (2 : ℝ) ^ m := rfl
        _ ≤ 1 / (2 : ℝ) ^ m := div_le_div_of_nonneg_right TG.s_le_one (by positivity)
        _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact hpow
    have hp_pos : 0 < p := by
      have hbase : 0 < 2 * (k : ℝ) ^ 2 * ℓ ^ 2 := by
        have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        have hℓ2 : (0 : ℝ) < ℓ ^ 2 := by positivity
        nlinarith
      exact Real.rpow_pos_of_pos (div_pos hbase TG.hN) _
    have hQ_pos : 0 < Q := Real.rpow_pos_of_pos (mul_pos TG.hN hp_pos) _
    have hQ2 : Q ^ 2 = (TG.N * p)⁻¹ := by
      simp only [Q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos TG.hN hp_pos).le]
      norm_num
      rw [Real.rpow_neg_one, mul_inv, mul_comm]
    have hNQ2p : TG.N * Q ^ 2 * p = 1 := by
      rw [hQ2]
      field_simp [ne_of_gt TG.hN, ne_of_gt hp_pos]
    have hQ_eq : Q = TG.N ^ (-(1 / 3 : ℝ)) * (2 * (k : ℝ) ^ 2 * ℓ ^ 2) ^ (-(1 : ℝ) / 6) := by
      simp only [Q, p]
      rw [rpow_Q_eq TG.N (k : ℝ) ℓ TG.hN]
      rw [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by norm_num]
    have ha_occ_le_base : a_occ ≤ (2 * (k : ℝ) ^ 2) ^ (-(1 : ℝ) / 6) := by
      have hkbasepos : 0 ≤ 2 * (k : ℝ) ^ 2 := by positivity
      have hksbasepos : 0 ≤ 2 * (k_star : ℝ) ^ 2 := by positivity
      have hkbase_pos : 0 < 2 * (k : ℝ) ^ 2 := by
        have hk2 : 0 < (k : ℝ) ^ 2 := pow_pos hkR_pos 2
        nlinarith
      have hksbase_pos : 0 < 2 * (k_star : ℝ) ^ 2 := by
        have hksR : 0 < (k_star : ℝ) := by exact_mod_cast hks_pos
        have hks2 : 0 < (k_star : ℝ) ^ 2 := pow_pos hksR 2
        nlinarith
      have hbase_le : 2 * (k : ℝ) ^ 2 ≤ 2 * (k_star : ℝ) ^ 2 := by
        nlinarith [hkR_pos, hk_le_ksR, sq_nonneg (k : ℝ), sq_nonneg (k_star : ℝ)]
      have hpow1 : (2 * (k : ℝ) ^ 2) ^ ((1 : ℝ) / 6) ≤
          (2 * (k_star : ℝ) ^ 2) ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow hkbasepos hbase_le (by norm_num)
      have hinv : ((2 * (k_star : ℝ) ^ 2) ^ ((1 : ℝ) / 6))⁻¹ ≤
          ((2 * (k : ℝ) ^ 2) ^ ((1 : ℝ) / 6))⁻¹ :=
        (inv_le_inv₀ (Real.rpow_pos_of_pos hksbase_pos _)
          (Real.rpow_pos_of_pos hkbase_pos _)).mpr hpow1
      have h1 : a_occ = ((2 * (k_star : ℝ) ^ 2) ^ ((1 : ℝ) / 6))⁻¹ := by
        unfold a_occ
        rw [show (-(1 : ℝ) / 6) = -(1 / 6 : ℝ) by norm_num, Real.rpow_neg hksbasepos]
      have h2 : (2 * (k : ℝ) ^ 2) ^ (-(1 : ℝ) / 6) =
          ((2 * (k : ℝ) ^ 2) ^ ((1 : ℝ) / 6))⁻¹ := by
        rw [show (-(1 : ℝ) / 6) = -(1 / 6 : ℝ) by norm_num, Real.rpow_neg hkbasepos]
      rw [h1, h2]
      exact hinv
    have hℓpow_ge_one : 1 ≤ ℓ ^ (-(1 : ℝ) / 3) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hℓ_pos hℓ_le_one
        (show (-(1 : ℝ) / 3) ≤ 0 by norm_num)
      simpa using h
    have hCeq : (2 * (k : ℝ) ^ 2 * ℓ ^ 2) ^ (-(1 : ℝ) / 6) =
        (2 * (k : ℝ) ^ 2) ^ (-(1 : ℝ) / 6) * ℓ ^ (-(1 : ℝ) / 3) := by
      have hbase : 0 ≤ 2 * (k : ℝ) ^ 2 := by positivity
      have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
      have hℓpart : (ℓ ^ 2) ^ (-(1 : ℝ) / 6) = ℓ ^ (-(1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ_pos.le]
        norm_num
      rw [show 2 * (k : ℝ) ^ 2 * ℓ ^ 2 = (2 * (k : ℝ) ^ 2) * ℓ ^ 2 by ring,
        Real.mul_rpow hbase hℓ2, hℓpart]
    have hQ_ge : a_occ * TG.N ^ (-(1 / 3 : ℝ)) ≤ Q := by
      rw [hQ_eq]
      have hNnn : 0 ≤ TG.N ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg TG.hN.le _
      have hCle : a_occ ≤ (2 * (k : ℝ) ^ 2 * ℓ ^ 2) ^ (-(1 : ℝ) / 6) := by
        rw [hCeq]
        have hbase_nn : 0 ≤ (2 * (k : ℝ) ^ 2) ^ (-(1 : ℝ) / 6) :=
          Real.rpow_nonneg (by positivity) _
        have hmul := mul_le_mul_of_nonneg_left hℓpow_ge_one hbase_nn
        calc a_occ ≤ (2 * (k : ℝ) ^ 2) ^ (-(1 : ℝ) / 6) := ha_occ_le_base
          _ = (2 * (k : ℝ) ^ 2) ^ (-(1 : ℝ) / 6) * 1 := by rw [mul_one]
          _ ≤ (2 * (k : ℝ) ^ 2) ^ (-(1 : ℝ) / 6) * ℓ ^ (-(1 : ℝ) / 3) := hmul
      have hmul := mul_le_mul_of_nonneg_right hCle hNnn
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have hp_ge : a_occ / (TG.N * Q ^ 2) ≤ p := by
      have hNQ2_pos : 0 < TG.N * Q ^ 2 := mul_pos TG.hN (pow_pos hQ_pos 2)
      have hNQ2_inv : (TG.N * Q ^ 2)⁻¹ = p := by
        calc (TG.N * Q ^ 2)⁻¹ = (TG.N * Q ^ 2)⁻¹ * 1 := by ring
          _ = (TG.N * Q ^ 2)⁻¹ * (TG.N * Q ^ 2 * p) := by rw [hNQ2p]
          _ = ((TG.N * Q ^ 2)⁻¹ * (TG.N * Q ^ 2)) * p := by ring
          _ = p := by rw [inv_mul_cancel₀ (ne_of_gt hNQ2_pos), one_mul]
      rw [div_eq_mul_inv, hNQ2_inv]
      calc a_occ * p ≤ 1 * p := mul_le_mul_of_nonneg_right ha_occ_le_one hp_pos.le
        _ = p := one_mul p
    let pairs : Finset (Fin k × Fin k) :=
      Finset.univ.filter (fun pr : Fin k × Fin k => pr.1 ≠ pr.2)
    have hpair_cover : ∀ pr ∈ pairs,
        CoveredByIntervals (TG.visitSet p Q pr.1 pr.2) Cocc (p / Q) := by
      intro pr hpr
      have hne : pr.1 ≠ pr.2 := by
        simpa [pairs] using hpr
      have hlen : TG.toGroupSystem.t₁ - TG.toGroupSystem.t₀ ≤ 1 := by
        have h1 : TG.toGroupSystem.t₁ = TG.t₁ := rfl
        have h0 : TG.toGroupSystem.t₀ = 0 := TG.ht₀
        rw [h1, h0, sub_zero]
        exact TG.s_le_one
      have hg : ∀ i, ∀ t ∈ TG.toGroupSystem.J,
          ‖TG.toGroupSystem.g i t‖ ≤ G * TG.toGroupSystem.N ^ (-(1 / 3 : ℝ)) := by
        intro i t ht
        have hgt := TG.hg_bound i t ht
        simpa [hG_eq] using hgt
      have hB : ∀ i, ∫ t in TG.toGroupSystem.t₀..TG.toGroupSystem.t₁,
          ‖TG.toGroupSystem.B i t‖ ≤ 0 * Q := by
        intro i
        have hzero : (fun t => ‖TG.toGroupSystem.B i t‖) = fun _ => (0 : ℝ) := by
          funext t
          rw [TG.hB_zero i t]
          simp
        rw [hzero]
        simp
      exact hCocc k hk TG.toGroupSystem p Q (by simpa using hL) hlen hQ_ge hp_ge hg hB
        pr.1 pr.2 hne
    have hUnionCover : CoveredByIntervals
        (⋃ pr ∈ pairs, TG.visitSet p Q pr.1 pr.2)
        (∑ pr ∈ pairs, Cocc) (p / Q) :=
      CoveredByIntervals.biUnion_finset pairs hpair_cover
    let E : Set ℝ := {t | t ∈ TG.J ∧ ∃ (i j : Fin k), TG.sim i j ∧ TG.r i j t ≤ p}
    have hE_sub : E ⊆ ⋃ pr ∈ pairs, TG.visitSet p Q pr.1 pr.2 := by
      rintro t ⟨htJ, i, j, hsim, hrle⟩
      have hne : i ≠ j := hsim.2
      have hpmem : (i, j) ∈ pairs := by
        simp [pairs, hne]
      refine Set.mem_iUnion₂.mpr ⟨(i, j), hpmem, ?_⟩
      refine ⟨htJ, hrle, Or.inr ⟨hsim, ?_⟩⟩
      have hNQ2_nn : 0 ≤ TG.N * Q ^ 2 := mul_nonneg TG.hN.le (sq_nonneg Q)
      calc TG.N * Q ^ 2 * TG.r i j t ≤ TG.N * Q ^ 2 * p :=
            mul_le_mul_of_nonneg_left hrle hNQ2_nn
        _ = 1 := hNQ2p
    have hEcover : CoveredByIntervals E (∑ pr ∈ pairs, Cocc) (p / Q) :=
      CoveredByIntervals.mono_set hE_sub hUnionCover
    have hpQ_le : p / Q ≤ K * ℓ := by
      have hsq : (p / Q) ^ 2 = 2 * (k : ℝ) ^ 2 * ℓ ^ 2 := by
        simpa only [p, Q] using p_div_Q_sq TG.N (k : ℝ) ℓ TG.hN hkR_pos hℓ_pos
      have hb_sq : (K * ℓ) ^ 2 = 2 * (k_star : ℝ) ^ 2 * ℓ ^ 2 := by
        unfold K
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [mul_pow, mul_pow, h2]
      have hle_sq : (p / Q) ^ 2 ≤ (K * ℓ) ^ 2 := by
        rw [hsq, hb_sq]
        have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
        have hksq : (k : ℝ) ^ 2 ≤ (k_star : ℝ) ^ 2 := by nlinarith [hkR_pos, hk_le_ksR]
        nlinarith
      exact le_of_sq_le_sq hle_sq (by positivity)
    have hEcover' : CoveredByIntervals E (∑ pr ∈ pairs, Cocc) (K * ℓ) :=
      CoveredByIntervals.mono_len hpQ_le hEcover
    have hE_Icc : E ⊆ Icc 0 TG.t₁ := by
      intro t ht
      have htJ : t ∈ TG.J := ht.1
      change t ∈ Icc TG.t₀ TG.t₁ at htJ
      rw [TG.ht₀] at htJ
      exact htJ
    have hcard_meet : (Finset.univ.filter (fun j : Fin (2 ^ m) =>
        (E ∩ dyadInterval TG.t₁ m j).Nonempty)).card ≤
        (∑ pr ∈ pairs, Cocc) * (Nat.ceil K + 3) := by
      refine card_dyadic_meet_cover_le (s := TG.t₁) hs m hE_Icc hK_nonneg ?_
      simpa only [ℓ] using hEcover'
    have hBad_sub_meet : (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)) ⊆
        (Finset.univ.filter (fun j : Fin (2 ^ m) =>
          (E ∩ dyadInterval TG.t₁ m j).Nonempty)) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨_, hbad⟩ := hj
      obtain ⟨i, j', t, hsim, ht_dyad, hrlt⟩ :=
        badDyadicInterval_exists_pair TG hs j.isLt (by simpa [hL] using hbase) hbad
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      have htJ : t ∈ TG.J := dyadInterval_subset_J TG hs j.isLt ht_dyad
      have hrle : TG.r i j' t ≤ p := by simpa only [p, ℓ] using hrlt.le
      exact ⟨t, ⟨htJ, i, j', hsim, hrle⟩, ht_dyad⟩
    have hCbad_le : (∑ pr ∈ pairs, Cocc) * (Nat.ceil K + 3) ≤ Cbad := by
      have hsum : (∑ pr ∈ pairs, Cocc) = pairs.card * Cocc := by simp
      rw [hsum]
      have hpairs_card : pairs.card ≤ k_star ^ 2 := by
        have h1 : pairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (Finset.univ : Finset (Fin k × Fin k)).card = k ^ 2 := by
          simp [Fintype.card_prod]
          ring
        have h3 : k ^ 2 ≤ k_star ^ 2 := Nat.pow_le_pow_left hk 2
        exact h1.trans (h2.trans_le h3)
      unfold Cbad
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Cocc hpairs_card)
    calc (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card
        ≤ (Finset.univ.filter (fun j : Fin (2 ^ m) =>
            (E ∩ dyadInterval TG.t₁ m j).Nonempty)).card := Finset.card_le_card hBad_sub_meet
      _ ≤ (∑ pr ∈ pairs, Cocc) * (Nat.ceil K + 3) := hcard_meet
      _ ≤ Cbad := hCbad_le

/-- The maximal good dyadic intervals at levels `0, ..., D`: good nodes whose parent is
not good (or the root).  This is the explicit leaf set constructed in
`exists_good_dyadic_partition`. -/
noncomputable def goodDyadicLeaves {k : ℕ} (TG : TestGroup k) (δ : ℝ) (D : ℕ) :
    Finset (ℕ × ℕ) :=
  (dyadicNodes D).filter (fun p : ℕ × ℕ =>
    goodDyadicInterval TG δ p.1 p.2 ∧
      (p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2)))

/-- **Existence of the adaptive dyadic covering and its leaf count.**

Under a uniform bound `B(I) ≤ CB N²` and the per-level bad-interval estimate, the maximal
good dyadic intervals form a covering of `[0, s]` with at most
`1 + 2 (2s/δ + 2s/√(1/(2(1+L₀))) + Cbad (D+1))` members, where
`D = dyadicDepth N CB = ⌈log₂ (N (1 + √CB))⌉`. -/
theorem goodDyadicLeaves_props
    {k : ℕ} (TG : TestGroup k) {δ CB : ℝ}
    (hs : 0 < TG.t₁) (hδ1 : TG.N⁻¹ ≤ δ) (hδ2 : δ ≤ 1)
    (hCB : 0 ≤ CB)
    (hBbound : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤
        CB * TG.N ^ 2)
    (Cbad : ℕ)
    (hBad : ∀ (m : ℕ), ((TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2) →
        (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card ≤ Cbad) :
      (∀ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), p.2 < 2 ^ p.1) ∧
      (∀ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), goodDyadicInterval TG δ p.1 p.2) ∧
      (∀ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2)) ∧
      (∀ t ∈ Icc 0 TG.t₁, ∃ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), t ∈ dyadInterval TG.t₁ p.1 p.2) ∧
      (((goodDyadicLeaves TG δ (dyadicDepth TG.N CB)).card : ℝ) ≤ 1 + 2 * (2 * TG.t₁ / δ +
        2 * TG.t₁ / Real.sqrt (1 / (2 * (1 + TG.L₀))) +
        (Cbad : ℝ) * (dyadicDepth TG.N CB + 1))) ∧
      (∀ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), ∀ q ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), p ≠ q →
        Disjoint (Ioo (dyadicLeft TG.t₁ p.1 p.2) (dyadicRight TG.t₁ p.1 p.2))
          (Ioo (dyadicLeft TG.t₁ q.1 q.2) (dyadicRight TG.t₁ q.1 q.2))) := by
  classical
  let D := dyadicDepth TG.N CB
  let nodes := dyadicNodes D
  let leaves := goodDyadicLeaves TG δ D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpnode : p ∈ nodes := (Finset.mem_filter.mp hp).1
    exact (mem_dyadicNodes.mp hpnode).2
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  · intro t ht
    rcases exists_mem_dyadInterval hs D ht.1 ht.2 with ⟨jD, htD⟩
    let jd : ℕ := (jD : ℕ)
    have hjd : jd < 2 ^ D := jD.isLt
    have hgoodD : goodDyadicInterval TG δ D jd :=
      good_dyadic_level_depth TG hs hδ1 hCB hBbound hjd
    let P : ℕ → Prop := fun m => m ≤ D ∧ goodDyadicInterval TG δ m (jd / 2 ^ (D - m))
    have hPD : P D := by
      refine ⟨le_rfl, ?_⟩
      simpa [P] using hgoodD
    have hPex : ∃ m, P m := ⟨D, hPD⟩
    let m0 := Nat.find hPex
    have hm0P : P m0 := Nat.find_spec hPex
    have hmin : ∀ m < m0, ¬ P m := fun m hm => Nat.find_min hPex hm
    have hj0 : jd / 2 ^ (D - m0) < 2 ^ m0 := by
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ (D - m0) * 2 ^ m0 = 2 ^ D := by
        rw [← pow_add, Nat.sub_add_cancel hm0P.1]
      rwa [hpow]
    have hparent_notgood : m0 = 0 ∨
        ¬ goodDyadicInterval TG δ (m0 - 1) ((jd / 2 ^ (D - m0)) / 2) := by
      by_cases hm0 : m0 = 0
      · exact Or.inl hm0
      · right
        have hm0pos : 1 ≤ m0 := Nat.pos_of_ne_zero hm0
        have hnotP := hmin (m0 - 1) (by omega)
        have hidx : jd / 2 ^ (D - (m0 - 1)) = (jd / 2 ^ (D - m0)) / 2 := by
          have hd : D - (m0 - 1) = (D - m0) + 1 := by omega
          calc jd / 2 ^ (D - (m0 - 1)) = jd / (2 ^ (D - m0) * 2) := by
                rw [hd, pow_succ]
            _ = (jd / 2 ^ (D - m0)) / 2 := by
                rw [← Nat.div_div_eq_div_mul]
        intro hg
        apply hnotP
        refine ⟨by omega, ?_⟩
        rw [hidx]
        exact hg
    have hpnode : (m0, jd / 2 ^ (D - m0)) ∈ nodes := by
      rw [mem_dyadicNodes]
      exact ⟨hm0P.1, hj0⟩
    have hpleaf : (m0, jd / 2 ^ (D - m0)) ∈ leaves := by
      change (m0, jd / 2 ^ (D - m0)) ∈
        nodes.filter (fun p : ℕ × ℕ =>
          goodDyadicInterval TG δ p.1 p.2 ∧
            (p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2)))
      rw [Finset.mem_filter]
      exact ⟨hpnode, hm0P.2, hparent_notgood⟩
    have hjanc : jd < 2 ^ (m0 + (D - m0)) := by
      rw [Nat.add_sub_of_le hm0P.1]
      exact hjd
    have hanc := dyadInterval_subset_ancestor (s := TG.t₁) hs.le
      (m := m0) (d := D - m0) (j := jd) hjanc
    rw [Nat.add_sub_of_le hm0P.1] at hanc
    exact ⟨(m0, jd / 2 ^ (D - m0)), hpleaf, hanc htD⟩
  · -- leaf count
    let badNodes : Finset (ℕ × ℕ) :=
      nodes.filter (fun p : ℕ × ℕ => ¬ goodDyadicInterval TG δ p.1 p.2)
    have hleaves_le : leaves.card ≤ badNodes.card * 2 + 1 := by
      let nonRoot := leaves.filter (fun p : ℕ × ℕ => p.1 ≠ 0)
      have hsubset : leaves ⊆ nonRoot ∪ {(0, 0)} := by
        intro p hp
        by_cases h0 : p.1 = 0
        · rw [Finset.mem_union]
          right
          have hpnode : p ∈ nodes := (Finset.mem_filter.mp hp).1
          have hlt := (mem_dyadicNodes.mp hpnode).2
          have h2 : p.2 = 0 := by
            have hlt0 : p.2 < 2 ^ 0 := by simpa [h0] using hlt
            simp at hlt0
            omega
          exact Finset.mem_singleton.mpr (Prod.ext h0 h2)
        · rw [Finset.mem_union]
          left
          exact Finset.mem_filter.mpr ⟨hp, h0⟩
      have hcard1 : leaves.card ≤ nonRoot.card + 1 := by
        have h1 := Finset.card_le_card hsubset
        have h2 : (nonRoot ∪ ({(0, 0)} : Finset (ℕ × ℕ))).card ≤ nonRoot.card + 1 := by
          simpa using Finset.card_union_le nonRoot ({(0, 0)} : Finset (ℕ × ℕ))
        omega
      let childSet : ℕ × ℕ → Finset (ℕ × ℕ) := fun q =>
        {(q.1 + 1, 2 * q.2), (q.1 + 1, 2 * q.2 + 1)}
      let childrenBad : Finset (ℕ × ℕ) := badNodes.biUnion childSet
      have hnonroot_sub : nonRoot ⊆ childrenBad := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpleaf, hne0⟩
        rcases Finset.mem_filter.mp hpleaf with ⟨hpnode, hgood, hparent⟩
        have hbadparent : ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2) := by
          rcases hparent with h0 | hnot
          · exact absurd h0 hne0
          · exact hnot
        have hpInfo := mem_dyadicNodes.mp hpnode
        have hparentnode : (p.1 - 1, p.2 / 2) ∈ badNodes := by
          rw [Finset.mem_filter]
          refine ⟨?_, hbadparent⟩
          rw [mem_dyadicNodes]
          constructor
          · omega
          · apply Nat.div_lt_of_lt_mul
            have hpow : 2 ^ p.1 = 2 * 2 ^ (p.1 - 1) := by
              have hp1 : p.1 = (p.1 - 1) + 1 := by omega
              calc 2 ^ p.1 = 2 ^ ((p.1 - 1) + 1) := congrArg (fun n => 2 ^ n) hp1
                _ = 2 ^ (p.1 - 1) * 2 := pow_succ _ _
                _ = 2 * 2 ^ (p.1 - 1) := by ring
            simpa [hpow] using hpInfo.2
        have hpchild : p ∈ childSet (p.1 - 1, p.2 / 2) := by
          have hq1 : (p.1 - 1) + 1 = p.1 := by omega
          have hq2 : p.2 = 2 * (p.2 / 2) + p.2 % 2 := by
            have := Nat.div_add_mod p.2 2
            omega
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases Nat.mod_two_eq_zero_or_one p.2 with hmod0 | hmod1
          · left
            apply Prod.ext
            · exact hq1.symm
            · have : p.2 = 2 * (p.2 / 2) := by omega
              exact this
          · right
            apply Prod.ext
            · exact hq1.symm
            · have : p.2 = 2 * (p.2 / 2) + 1 := by omega
              exact this
        exact Finset.mem_biUnion.mpr ⟨(p.1 - 1, p.2 / 2), hparentnode, hpchild⟩
      have hchildren_card : childrenBad.card ≤ badNodes.card * 2 := by
        calc childrenBad.card ≤ ∑ q ∈ badNodes, (childSet q).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ badNodes, 2 := by
                refine Finset.sum_le_sum fun q _ => ?_
                simp [childSet]
          _ = badNodes.card * 2 := by simp
      have hnonroot_card : nonRoot.card ≤ badNodes.card * 2 :=
        (Finset.card_le_card hnonroot_sub).trans hchildren_card
      omega
    -- decompose bad nodes
    let longNodes := nodes.filter (fun p : ℕ × ℕ => δ < TG.t₁ / (2 : ℝ) ^ p.1)
    let c0 : ℝ := Real.sqrt (1 / (2 * (1 + TG.L₀)))
    let baseNodes := nodes.filter (fun p : ℕ × ℕ => c0 < TG.t₁ / (2 : ℝ) ^ p.1)
    let deepNodes := nodes.filter (fun p : ℕ × ℕ =>
      ((TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 * (1 + TG.L₀) ≤ 1 / 2) ∧
        badDyadicInterval TG p.1 p.2)
    have hbad_sub : badNodes ⊆ (longNodes ∪ baseNodes) ∪ deepNodes := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpnode, hnotgood⟩
      have hpInfo := mem_dyadicNodes.mp hpnode
      by_cases hlong : δ < TG.t₁ / (2 : ℝ) ^ p.1
      · rw [Finset.mem_union]
        left
        rw [Finset.mem_union]
        left
        exact Finset.mem_filter.mpr ⟨hpnode, hlong⟩
      · push Not at hlong
        have hlen_eq : dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2 =
            TG.t₁ / (2 : ℝ) ^ p.1 := dyadic_length TG.t₁ p.1 p.2
        have hleδ : dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2 ≤ δ := by
          rw [hlen_eq]
          exact hlong
        have hnotB : ¬ ((dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2) ^ 2 *
            intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
              (dyadicRight TG.t₁ p.1 p.2) ≤ 1) := by
          intro hB
          exact hnotgood ⟨hleδ, hB⟩
        have hBgt : 1 < (dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2) ^ 2 *
            intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
              (dyadicRight TG.t₁ p.1 p.2) := lt_of_not_ge hnotB
        have hbadB : badDyadicInterval TG p.1 p.2 := hBgt
        by_cases hbase : (TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 * (1 + TG.L₀) ≤ 1 / 2
        · rw [Finset.mem_union]
          right
          refine Finset.mem_filter.mpr ⟨hpnode, hbase, ?_⟩
          simpa [hlen_eq] using hbadB
        · push Not at hbase
          rw [Finset.mem_union]
          left
          rw [Finset.mem_union]
          right
          refine Finset.mem_filter.mpr ⟨hpnode, ?_⟩
          have hpos : (0 : ℝ) < 1 + TG.L₀ := by linarith [TG.hL₀]
          have hsq : 1 / (2 * (1 + TG.L₀)) < (TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 := by
            field_simp [ne_of_gt hpos] at hbase ⊢
            nlinarith
          have hlen_nn : 0 ≤ TG.t₁ / (2 : ℝ) ^ p.1 := by positivity
          exact (Real.sqrt_lt (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 + TG.L₀)))
            hlen_nn).mpr hsq
    have hlong_card : (longNodes.card : ℝ) ≤ 2 * TG.t₁ / δ := by
      have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr TG.hN) hδ1
      exact card_nodes_length_gt_le D hs hδpos
    have hbase_card : (baseNodes.card : ℝ) ≤ 2 * TG.t₁ / c0 := by
      have hc0pos : 0 < c0 := by
        have hpos : (0 : ℝ) < 1 / (2 * (1 + TG.L₀)) := by
          have : (0 : ℝ) < 1 + TG.L₀ := by linarith [TG.hL₀]
          positivity
        exact Real.sqrt_pos.mpr hpos
      exact card_nodes_length_gt_le D hs hc0pos
    have hdeep_card : deepNodes.card ≤ Cbad * (D + 1) := by
      let baseCond : ℕ → Prop := fun m =>
        ((TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2)
      let levelDeep : ℕ → Finset (ℕ × ℕ) := fun m =>
        if baseCond m then
          (dyadicLevelNodes m).filter (fun p => badDyadicInterval TG p.1 p.2)
        else ∅
      have hdeep_sub : deepNodes ⊆ (Finset.range (D + 1)).biUnion levelDeep := by
        rintro ⟨m, j⟩ hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpnode, hbaseCond, hbad⟩
        have hmj := mem_dyadicNodes.mp hpnode
        refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · have hbaseCond' : baseCond m := hbaseCond
          simp only [levelDeep, hbaseCond', if_true]
          rw [Finset.mem_filter]
          exact ⟨(mem_dyadicLevelNodes).mpr hmj.2, hbad⟩
      have hlevel_card : ∀ m, (levelDeep m).card ≤ Cbad := by
        intro m
        by_cases hcond : baseCond m
        · simp only [levelDeep, hcond, if_true]
          exact card_bad_dyadicLevelNodes_le TG m Cbad (hBad m hcond)
        · simp [levelDeep, hcond]
      have h1 : deepNodes.card ≤ ((Finset.range (D + 1)).biUnion levelDeep).card :=
        Finset.card_le_card hdeep_sub
      have h2 : ((Finset.range (D + 1)).biUnion levelDeep).card ≤
          ∑ m ∈ Finset.range (D + 1), (levelDeep m).card := Finset.card_biUnion_le
      have h3 : (∑ m ∈ Finset.range (D + 1), (levelDeep m).card) ≤
          ∑ _m ∈ Finset.range (D + 1), Cbad :=
        Finset.sum_le_sum fun m _ => hlevel_card m
      have h4 : (∑ _m ∈ Finset.range (D + 1), Cbad) = Cbad * (D + 1) := by
        rw [mul_comm]
        simp
      exact h1.trans (h2.trans (h3.trans_eq h4))
    have hbad_card_nat : badNodes.card ≤ longNodes.card + baseNodes.card + deepNodes.card := by
      have h1 : badNodes.card ≤ ((longNodes ∪ baseNodes) ∪ deepNodes).card :=
        Finset.card_le_card hbad_sub
      have h2 : ((longNodes ∪ baseNodes) ∪ deepNodes).card ≤
          (longNodes ∪ baseNodes).card + deepNodes.card := Finset.card_union_le _ _
      have h3 : (longNodes ∪ baseNodes).card ≤ longNodes.card + baseNodes.card :=
        Finset.card_union_le _ _
      omega
    have hleavesR : (leaves.card : ℝ) ≤ (badNodes.card : ℝ) * 2 + 1 := by
      exact_mod_cast hleaves_le
    have hbadR : (badNodes.card : ℝ) ≤ 2 * TG.t₁ / δ + 2 * TG.t₁ / c0 +
        (Cbad : ℝ) * (D + 1) := by
      have hdeepR : (deepNodes.card : ℝ) ≤ (Cbad : ℝ) * (D + 1) := by
        exact_mod_cast hdeep_card
      have hcast : (badNodes.card : ℝ) ≤
          (longNodes.card : ℝ) + (baseNodes.card : ℝ) + (deepNodes.card : ℝ) := by
        exact_mod_cast hbad_card_nat
      linarith [hlong_card, hbase_card, hdeepR, hcast]
    have hconv : 1 + 2 * (2 * TG.t₁ / δ + 2 * TG.t₁ / c0 +
        (Cbad : ℝ) * (D + 1)) =
        2 * (2 * TG.t₁ / δ + 2 * TG.t₁ / c0 + (Cbad : ℝ) * (D + 1)) + 1 := by ring
    rw [hconv]
    linarith
  · intro p hp q hq hpq
    have hpnode : p ∈ nodes := (Finset.mem_filter.mp hp).1
    have hqnode : q ∈ nodes := (Finset.mem_filter.mp hq).1
    have hpj : p.2 < 2 ^ p.1 := (mem_dyadicNodes.mp hpnode).2
    have hqj : q.2 < 2 ^ q.1 := (mem_dyadicNodes.mp hqnode).2
    have hgp : goodDyadicInterval TG δ p.1 p.2 := (Finset.mem_filter.mp hp).2.1
    have hppar : p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2) :=
      (Finset.mem_filter.mp hp).2.2
    have hgq : goodDyadicInterval TG δ q.1 q.2 := (Finset.mem_filter.mp hq).2.1
    have hqpar : q.1 = 0 ∨ ¬ goodDyadicInterval TG δ (q.1 - 1) (q.2 / 2) :=
      (Finset.mem_filter.mp hq).2.2
    by_cases hle : p.1 ≤ q.1
    · exact goodDyadic_leaves_disjoint_of_level_le (δ := δ) TG hs hpj hqj hgp hppar hgq hqpar hle hpq
    · have hle' : q.1 ≤ p.1 := le_of_lt (lt_of_not_ge hle)
      have h := goodDyadic_leaves_disjoint_of_level_le (δ := δ) TG hs hqj hpj hgq hqpar
        hgp hppar hle' hpq.symm
      exact disjoint_comm.mpr h

/-- Existence form of `goodDyadicLeaves_props`. -/
theorem exists_good_dyadic_partition
    {k : ℕ} (TG : TestGroup k) {δ CB : ℝ}
    (hs : 0 < TG.t₁) (hδ1 : TG.N⁻¹ ≤ δ) (hδ2 : δ ≤ 1)
    (hCB : 0 ≤ CB)
    (hBbound : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤
        CB * TG.N ^ 2)
    (Cbad : ℕ)
    (hBad : ∀ (m : ℕ), ((TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2) →
        (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card ≤ Cbad) :
    ∃ (leaves : Finset (ℕ × ℕ)),
      (∀ p ∈ leaves, p.2 < 2 ^ p.1) ∧
      (∀ p ∈ leaves, goodDyadicInterval TG δ p.1 p.2) ∧
      (∀ p ∈ leaves, p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2)) ∧
      (∀ t ∈ Icc 0 TG.t₁, ∃ p ∈ leaves, t ∈ dyadInterval TG.t₁ p.1 p.2) ∧
      ((leaves.card : ℝ) ≤ 1 + 2 * (2 * TG.t₁ / δ +
        2 * TG.t₁ / Real.sqrt (1 / (2 * (1 + TG.L₀))) +
        (Cbad : ℝ) * (dyadicDepth TG.N CB + 1))) ∧
      (∀ p ∈ leaves, ∀ q ∈ leaves, p ≠ q →
        Disjoint (Ioo (dyadicLeft TG.t₁ p.1 p.2) (dyadicRight TG.t₁ p.1 p.2))
          (Ioo (dyadicLeft TG.t₁ q.1 q.2) (dyadicRight TG.t₁ q.1 q.2))) := by
  refine ⟨goodDyadicLeaves TG δ (dyadicDepth TG.N CB), ?_⟩
  exact goodDyadicLeaves_props TG hs hδ1 hδ2 hCB hBbound Cbad hBad

/-! ### Leaf stability: pointwise secant bounds -/

lemma rpow_third_cube {C : ℝ} (hC : 0 ≤ C) : (C ^ ((1 : ℝ) / 3)) ^ 3 = C := by
  rw [← Real.rpow_natCast (C ^ ((1 : ℝ) / 3)) 3]
  rw [← Real.rpow_mul hC]
  norm_num

lemma inv_le_cuberoot_of_cube_le {x C : ℝ} (hC : 0 ≤ C) (h : x ^ 3 ≤ C) :
    x ≤ C ^ ((1 : ℝ) / 3) := by
  have hb_nn : 0 ≤ C ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hC _
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hb_nn
  rwa [rpow_third_cube hC]

lemma secantKernel_le_of_inv_le {N M r r' : ℝ} (hN : 0 < N) (hr : 0 < r) (hr' : 0 < r')
    (hx : r⁻¹ ≤ M) (hy : r'⁻¹ ≤ M) (hM : 0 ≤ M) :
    secantKernel 2 N r r' ≤ 4 * M ^ 3 / N := by
  have hx0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hy0 : 0 ≤ r'⁻¹ := inv_nonneg.mpr hr'.le
  have hsum : r⁻¹ + r'⁻¹ ≤ M + M := add_le_add hx hy
  have hprod1 : r⁻¹ * r'⁻¹ ≤ M * M := mul_le_mul hx hy hy0 (by positivity)
  have hprod2 : r⁻¹ * r'⁻¹ * (r⁻¹ + r'⁻¹) ≤ M * M * (M + M) :=
    mul_le_mul hprod1 hsum (by positivity) (by positivity)
  have heq : secantKernel 2 N r r' =
      (2 / N) * (r⁻¹ * r'⁻¹ * (r⁻¹ + r'⁻¹)) := by
    unfold secantKernel
    field_simp [ne_of_gt hN, ne_of_gt hr, ne_of_gt hr']
  rw [heq]
  calc (2 / N) * (r⁻¹ * r'⁻¹ * (r⁻¹ + r'⁻¹))
      ≤ (2 / N) * (M * M * (M + M)) := by
        exact mul_le_mul_of_nonneg_left hprod2 (by positivity)
    _ = 4 * M ^ 3 / N := by ring

lemma inv_r_le_cuberoot_of_intervalB_bound {k : ℕ} (TG : TestGroup k)
    {a Ca α β : ℝ} (ha : 0 < a) (hCa : 0 ≤ Ca)
    (hI : Icc α β ⊆ TG.J)
    (hB : a ^ 2 * intervalB TG.toGroupSystem α β ≤ Ca)
    {t : ℝ} (ht : t ∈ Icc α β) {i j : Fin k} (hsim : TG.sim i j) :
    (TG.r i j t)⁻¹ ≤ (TG.N * Ca / a ^ 2) ^ ((1 : ℝ) / 3) := by
  have hle := le_intervalB TG.toGroupSystem hI ht
  have hterm_le_pair : (TG.N * TG.r i j t ^ 3)⁻¹ ≤ pairDensity TG.toGroupSystem t := by
    unfold pairDensity
    have hinner : (TG.N * TG.r i j t ^ 3)⁻¹ ≤
        ∑ j' ∈ TG.partners i, (TG.N * TG.r i j' t ^ 3)⁻¹ := by
      refine Finset.single_le_sum (f := fun j' => (TG.N * TG.r i j' t ^ 3)⁻¹) ?_
        ((TG.mem_partners).mpr hsim)
      intro j' hj'
      have hsim' := (TG.mem_partners).mp hj'
      exact inv_nonneg.mpr (mul_pos TG.hN
        (pow_pos (TG.hsep i j' hsim'.1 hsim'.2 t (hI ht)) 3)).le
    have houter : (∑ j' ∈ TG.partners i, (TG.N * TG.r i j' t ^ 3)⁻¹) ≤
        ∑ i' : Fin k, ∑ j' ∈ TG.partners i', (TG.N * TG.r i' j' t ^ 3)⁻¹ := by
      refine Finset.single_le_sum (f := fun i' =>
        ∑ j' ∈ TG.partners i', (TG.N * TG.r i' j' t ^ 3)⁻¹) ?_ (Finset.mem_univ i)
      intro i' _
      refine Finset.sum_nonneg fun j' hj' => ?_
      have hsim' := (TG.mem_partners).mp hj'
      exact inv_nonneg.mpr (mul_pos TG.hN
        (pow_pos (TG.hsep i' j' hsim'.1 hsim'.2 t (hI ht)) 3)).le
    exact hinner.trans houter
  have hB_div : intervalB TG.toGroupSystem α β ≤ Ca / a ^ 2 := by
    rw [le_div_iff₀ (pow_pos ha 2)]
    nlinarith [hB]
  have hpair_le : (TG.N * TG.r i j t ^ 3)⁻¹ ≤ Ca / a ^ 2 := by
    have hL0 := TG.hL₀
    have hle2 : pairDensity TG.toGroupSystem t ≤ intervalB TG.toGroupSystem α β := by linarith
    exact hterm_le_pair.trans (hle2.trans hB_div)
  have hC : 0 ≤ TG.N * Ca / a ^ 2 :=
    div_nonneg (mul_nonneg TG.hN.le hCa) (sq_nonneg a)
  apply inv_le_cuberoot_of_cube_le hC
  have hmul := mul_le_mul_of_nonneg_left hpair_le TG.hN.le
  have hleft : TG.N * (TG.N * TG.r i j t ^ 3)⁻¹ = (TG.r i j t)⁻¹ ^ 3 := by
    have hr := TG.hsep i j hsim.1 hsim.2 t (hI ht)
    field_simp [ne_of_gt TG.hN, ne_of_gt hr]
  have hright : TG.N * (Ca / a ^ 2) = TG.N * Ca / a ^ 2 := by ring
  rwa [hleft, hright] at hmul

lemma secantKernel_le_of_intervalB_bound {k : ℕ} (TG₁ TG₂ : TestGroup k)
    (hN : TG₁.N = TG₂.N) {a Ca α β : ℝ} (ha : 0 < a) (hCa : 0 ≤ Ca)
    (hI₁ : Icc α β ⊆ TG₁.J) (hI₂ : Icc α β ⊆ TG₂.J)
    (hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca)
    (hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca)
    {t : ℝ} (ht : t ∈ Icc α β) {i j : Fin k}
    (hsim₁ : TG₁.sim i j) (hsim₂ : TG₂.sim i j) :
    secantKernel 2 TG₁.N (TG₁.r i j t) (TG₂.r i j t) ≤ 4 * Ca / a ^ 2 := by
  let M : ℝ := (TG₁.N * Ca / a ^ 2) ^ ((1 : ℝ) / 3)
  have hC : 0 ≤ TG₁.N * Ca / a ^ 2 :=
    div_nonneg (mul_nonneg TG₁.hN.le hCa) (sq_nonneg a)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg hC _
  have hx : (TG₁.r i j t)⁻¹ ≤ M :=
    inv_r_le_cuberoot_of_intervalB_bound TG₁ ha hCa hI₁ hB₁ ht hsim₁
  have hy₂ : (TG₂.r i j t)⁻¹ ≤ (TG₂.N * Ca / a ^ 2) ^ ((1 : ℝ) / 3) :=
    inv_r_le_cuberoot_of_intervalB_bound TG₂ ha hCa hI₂ hB₂ ht hsim₂
  have hy : (TG₂.r i j t)⁻¹ ≤ M := by
    rwa [← hN] at hy₂
  have hr₁ : 0 < TG₁.r i j t := TG₁.hsep i j hsim₁.1 hsim₁.2 t (hI₁ ht)
  have hr₂ : 0 < TG₂.r i j t := TG₂.hsep i j hsim₂.1 hsim₂.2 t (hI₂ ht)
  have hsec := secantKernel_le_of_inv_le (N := TG₁.N) (M := M)
    TG₁.hN hr₁ hr₂ hx hy hM_nn
  have hM3 : M ^ 3 = TG₁.N * Ca / a ^ 2 := rpow_third_cube hC
  rw [hM3] at hsec
  have hsimp : 4 * (TG₁.N * Ca / a ^ 2) / TG₁.N = 4 * Ca / a ^ 2 := by
    field_simp [ne_of_gt TG₁.hN]
  rwa [hsimp] at hsec

/-- The weighted `C¹` distance used on a leaf:
`W(t) = max_i (|x_i(t)-x̃_i(t)|/a + |u_i(t)-ũ_i(t)|)`. -/
noncomputable def leafW {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) (a t : ℝ) : ℝ :=
  Finset.univ.sup' (⟨⟨0, hk⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k)).Nonempty)
    (fun i => ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖)

lemma le_leafW {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) (a t : ℝ) (i : Fin k) :
    ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖ ≤
      leafW hk TG₁ TG₂ a t := by
  unfold leafW
  exact Finset.le_sup' (s := Finset.univ)
    (f := fun i : Fin k => ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖)
    (Finset.mem_univ i)

lemma leafW_le {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) (a t C : ℝ)
    (h : ∀ i : Fin k,
      ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖ ≤ C) :
    leafW hk TG₁ TG₂ a t ≤ C := by
  unfold leafW
  exact Finset.sup'_le _ _ fun i _ => h i

lemma leafW_nonneg {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) {a : ℝ} (ha : 0 < a)
    (t : ℝ) : 0 ≤ leafW hk TG₁ TG₂ a t := by
  have h := le_leafW hk TG₁ TG₂ a t ⟨0, hk⟩
  have h0 : 0 ≤ ‖TG₁.x (⟨0, hk⟩ : Fin k) t - TG₂.x (⟨0, hk⟩ : Fin k) t‖ / a +
      ‖TG₁.u (⟨0, hk⟩ : Fin k) t - TG₂.u (⟨0, hk⟩ : Fin k) t‖ := by
    exact add_nonneg (div_nonneg (norm_nonneg _) ha.le) (norm_nonneg _)
  linarith

lemma norm_x_sub_le_leafW {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (i : Fin k) :
    ‖TG₁.x i t - TG₂.x i t‖ ≤ a * leafW hk TG₁ TG₂ a t := by
  have h := le_leafW hk TG₁ TG₂ a t i
  have hxdiv : ‖TG₁.x i t - TG₂.x i t‖ / a ≤ leafW hk TG₁ TG₂ a t := by
    have hnn : 0 ≤ ‖TG₁.u i t - TG₂.u i t‖ := norm_nonneg _
    linarith
  have h' := (div_le_iff₀ ha).mp hxdiv
  rwa [mul_comm] at h'

lemma norm_u_sub_le_leafW {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (i : Fin k) :
    ‖TG₁.u i t - TG₂.u i t‖ ≤ leafW hk TG₁ TG₂ a t := by
  have h := le_leafW hk TG₁ TG₂ a t i
  have hnn : 0 ≤ ‖TG₁.x i t - TG₂.x i t‖ / a := div_nonneg (norm_nonneg _) ha.le
  linarith

lemma leafW_continuousOn {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) (a : ℝ)
    {α β : ℝ} (hI₁ : Icc α β ⊆ TG₁.J) (hI₂ : Icc α β ⊆ TG₂.J) :
    ContinuousOn (leafW hk TG₁ TG₂ a) (Icc α β) := by
  unfold leafW
  refine ContinuousOn.finset_sup'_apply (s := Finset.univ)
    (hne := ⟨⟨0, hk⟩, Finset.mem_univ _⟩) ?_
  intro i _
  have hx : ContinuousOn (fun t => TG₁.x i t - TG₂.x i t) (Icc α β) :=
    ((TG₁.hx_cont i).mono hI₁).sub ((TG₂.hx_cont i).mono hI₂)
  have hu : ContinuousOn (fun t => TG₁.u i t - TG₂.u i t) (Icc α β) :=
    ((TG₁.hu_cont i).mono hI₁).sub ((TG₂.hu_cont i).mono hI₂)
  exact (hx.norm.div_const a).add hu.norm

lemma norm_uDeriv_sub_le {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k)
    (hN : TG₁.N = TG₂.N) (hcls : TG₁.cls = TG₂.cls)
    (E : ℝ → R3 → R3) (hE₁ : ∀ i t, TG₁.F i t = E t (TG₁.x i t))
    (hE₂ : ∀ i t, TG₂.F i t = E t (TG₂.x i t))
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ TG₁.L₀ * ‖x - y‖)
    {a Ca α β : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hCa : 0 ≤ Ca)
    (hI₁ : Icc α β ⊆ TG₁.J) (hI₂ : Icc α β ⊆ TG₂.J)
    (hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca)
    (hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca)
    {t : ℝ} (ht : t ∈ Icc α β) (i : Fin k) :
    ‖TG₁.uDeriv i t - TG₂.uDeriv i t‖ ≤
      (8 * (k : ℝ) * Ca + TG₁.L₀) * leafW hk TG₁ TG₂ a t / a := by
  let W : ℝ := leafW hk TG₁ TG₂ a t
  change ‖TG₁.uDeriv i t - TG₂.uDeriv i t‖ ≤
    (8 * (k : ℝ) * Ca + TG₁.L₀) * W / a
  have hWnn : 0 ≤ W := leafW_nonneg hk TG₁ TG₂ ha t
  have hdiff : TG₁.uDeriv i t - TG₂.uDeriv i t =
      ∑ j ∈ TG₁.partners i,
        TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t)) +
        (E t (TG₁.x i t) - E t (TG₂.x i t)) := by
    have hp2 : TG₂.partners i = TG₁.partners i := by
      ext j
      rw [GroupSystem.mem_partners, GroupSystem.mem_partners]
      simp [GroupSystem.sim, hcls]
    simp only [GroupSystem.uDeriv]
    rw [← hN, hp2]
    simp only [hE₁, hE₂, TG₁.hB_zero i t, TG₂.hB_zero i t, add_zero]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub]
    abel
  have hterm : ∀ j ∈ TG₁.partners i,
      ‖TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
        coulombK (TG₂.x i t - TG₂.x j t))‖ ≤ 8 * Ca * W / a := by
    intro j hj
    have hsim₁ : TG₁.sim i j := (TG₁.mem_partners).mp hj
    have hsim₂ : TG₂.sim i j := by
      rcases hsim₁ with ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      simpa [hcls] using h1
    have hsec := secantKernel_le_of_intervalB_bound TG₁ TG₂ hN ha hCa hI₁ hI₂
      hB₁ hB₂ ht hsim₁ hsim₂
    have hy1 : TG₁.x i t - TG₁.x j t ≠ 0 := by
      intro h0
      have hpos := TG₁.hsep i j hsim₁.1 hsim₁.2 t (hI₁ ht)
      rw [h0, norm_zero] at hpos
      linarith
    have hy2 : TG₂.x i t - TG₂.x j t ≠ 0 := by
      intro h0
      have hpos := TG₂.hsep i j hsim₂.1 hsim₂.2 t (hI₂ ht)
      rw [h0, norm_zero] at hpos
      linarith
    have hn := norm_coulombK_sub_le TG₁.hN hy1 hy2
    have hdist : ‖(TG₁.x i t - TG₁.x j t) - (TG₂.x i t - TG₂.x j t)‖ ≤ 2 * a * W := by
      have hxi : ‖TG₁.x i t - TG₂.x i t‖ ≤ a * W :=
        norm_x_sub_le_leafW hk TG₁ TG₂ ha t i
      have hxj : ‖TG₁.x j t - TG₂.x j t‖ ≤ a * W :=
        norm_x_sub_le_leafW hk TG₁ TG₂ ha t j
      have hEq : (TG₁.x i t - TG₁.x j t) - (TG₂.x i t - TG₂.x j t) =
          (TG₁.x i t - TG₂.x i t) - (TG₁.x j t - TG₂.x j t) := by abel
      rw [hEq]
      calc ‖(TG₁.x i t - TG₂.x i t) - (TG₁.x j t - TG₂.x j t)‖
          ≤ ‖TG₁.x i t - TG₂.x i t‖ + ‖TG₁.x j t - TG₂.x j t‖ := norm_sub_le _ _
        _ ≤ a * W + a * W := add_le_add hxi hxj
        _ = 2 * a * W := by ring
    calc ‖TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖
        ≤ secantKernel 2 TG₁.N (TG₁.r i j t) (TG₂.r i j t) *
            ‖(TG₁.x i t - TG₁.x j t) - (TG₂.x i t - TG₂.x j t)‖ := by
          simpa [GroupSystem.r] using hn
      _ ≤ (4 * Ca / a ^ 2) * (2 * a * W) := by
          refine mul_le_mul hsec hdist (norm_nonneg _) ?_
          exact div_nonneg (mul_nonneg (by norm_num) hCa) (by positivity)
      _ = 8 * Ca * W / a := by
          field_simp [ne_of_gt ha]
          ring
  have hsum_bound : ‖∑ j ∈ TG₁.partners i,
        TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖ ≤ 8 * (k : ℝ) * Ca * W / a := by
    have h1 : ‖∑ j ∈ TG₁.partners i,
        TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖ ≤
        ∑ j ∈ TG₁.partners i, ‖TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖ := norm_sum_le _ _
    have h2 : (∑ j ∈ TG₁.partners i, ‖TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖) ≤
        ∑ _j ∈ TG₁.partners i, (8 * Ca * W / a) :=
      Finset.sum_le_sum hterm
    have h3 : (∑ _j ∈ TG₁.partners i, (8 * Ca * W / a)) =
        ((TG₁.partners i).card : ℝ) * (8 * Ca * W / a) := by simp
    have hcard : ((TG₁.partners i).card : ℝ) ≤ (k : ℝ) := by
      have h1' : (TG₁.partners i).card ≤ k := by
        calc (TG₁.partners i).card ≤ (Finset.univ : Finset (Fin k)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = k := by simp
      exact_mod_cast h1'
    have hconst_nn : 0 ≤ 8 * Ca * W / a := by positivity
    calc ‖∑ j ∈ TG₁.partners i,
          TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
            coulombK (TG₂.x i t - TG₂.x j t))‖
        ≤ ∑ j ∈ TG₁.partners i, ‖TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
            coulombK (TG₂.x i t - TG₂.x j t))‖ := h1
      _ ≤ ∑ _j ∈ TG₁.partners i, (8 * Ca * W / a) := h2
      _ = ((TG₁.partners i).card : ℝ) * (8 * Ca * W / a) := h3
      _ ≤ (k : ℝ) * (8 * Ca * W / a) :=
          mul_le_mul_of_nonneg_right hcard hconst_nn
      _ = 8 * (k : ℝ) * Ca * W / a := by ring
  have hE_bound : ‖E t (TG₁.x i t) - E t (TG₂.x i t)‖ ≤ TG₁.L₀ * W / a := by
    have hle := hE_lip t (TG₁.x i t) (TG₂.x i t)
    have hx := norm_x_sub_le_leafW hk TG₁ TG₂ ha t i
    have hL0 := TG₁.hL₀
    have haW : a * W ≤ W / a := by
      rw [le_div_iff₀ ha]
      have haa : a * a ≤ 1 := by nlinarith [ha1, ha.le]
      nlinarith [mul_le_mul_of_nonneg_right haa hWnn]
    calc ‖E t (TG₁.x i t) - E t (TG₂.x i t)‖
        ≤ TG₁.L₀ * ‖TG₁.x i t - TG₂.x i t‖ := hle
      _ ≤ TG₁.L₀ * (a * W) := mul_le_mul_of_nonneg_left hx hL0
      _ ≤ TG₁.L₀ * (W / a) := mul_le_mul_of_nonneg_left haW hL0
      _ = TG₁.L₀ * W / a := by ring
  rw [hdiff]
  calc ‖(∑ j ∈ TG₁.partners i,
        TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))) +
        (E t (TG₁.x i t) - E t (TG₂.x i t))‖
      ≤ ‖∑ j ∈ TG₁.partners i,
        TG₁.N⁻¹ • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖ +
        ‖E t (TG₁.x i t) - E t (TG₂.x i t)‖ := norm_add_le _ _
    _ ≤ 8 * (k : ℝ) * Ca * W / a + TG₁.L₀ * W / a := add_le_add hsum_bound hE_bound
    _ = (8 * (k : ℝ) * Ca + TG₁.L₀) * W / a := by ring

lemma uDeriv_intervalIntegrable_I {k : ℕ} (TG : TestGroup k) {α β : ℝ}
    (hαβ : α ≤ β) (hI : Icc α β ⊆ TG.J) (i : Fin k) :
    IntervalIntegrable (TG.uDeriv i) volume α β := by
  have h := TG.uDeriv_intervalIntegrable i
  have hI' : Icc α β ⊆ Icc TG.t₀ TG.t₁ := by simpa [GroupSystem.J] using hI
  refine h.mono_set ?_
  rw [uIcc_of_le hαβ, uIcc_of_le TG.ht]
  exact hI'

lemma v_intervalIntegrable_I {k : ℕ} (TG : TestGroup k) {α β : ℝ}
    (hαβ : α ≤ β) (hI : Icc α β ⊆ TG.J) (i : Fin k) :
    IntervalIntegrable (TG.v i) volume α β := by
  have hcont : ContinuousOn (TG.v i) (Icc α β) := (TG.hv_cont i).mono hI
  exact hcont.intervalIntegrable_of_Icc hαβ

noncomputable def leafStabilityConst (k : ℕ) (Ca L0 : ℝ) : ℝ :=
  4 * Real.exp (8 * (k : ℝ) * Ca + L0 + 1) + 2

lemma leafStabilityConst_pos (k : ℕ) (Ca L0 : ℝ) :
    0 < leafStabilityConst k Ca L0 := by
  unfold leafStabilityConst
  positivity

set_option maxHeartbeats 4000000 in
/-- **Stability on a leaf.**  Two test groups with the same field, index set, classes and
particle number, whose `B`-values on `[α, β]` are controlled by `Ca/a²`, and whose left-endpoint
records agree to `ab` in position and `b` in corrected velocity, remain within `C a b` in
position and `C b` in velocity throughout `[α, β]`, where `C` is `leafStabilityConst`. -/
theorem leaf_stability {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k)
    (hN : TG₁.N = TG₂.N) (hcls : TG₁.cls = TG₂.cls)
    (E : ℝ → R3 → R3) (hE₁ : ∀ i t, TG₁.F i t = E t (TG₁.x i t))
    (hE₂ : ∀ i t, TG₂.F i t = E t (TG₂.x i t))
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ TG₁.L₀ * ‖x - y‖)
    {a Ca b α β : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hCa : 0 ≤ Ca) (hb : 0 ≤ b)
    (hαβ : α ≤ β) (hlenI : β - α ≤ a)
    (hI₁ : Icc α β ⊆ TG₁.J) (hI₂ : Icc α β ⊆ TG₂.J)
    (hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca)
    (hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca)
    (hg₁ : ∀ i, ∀ t ∈ Icc α β, ‖TG₁.g i t‖ ≤ b)
    (hg₂ : ∀ i, ∀ t ∈ Icc α β, ‖TG₂.g i t‖ ≤ b)
    (hrecx : ∀ i, ‖TG₁.x i α - TG₂.x i α‖ ≤ a * b)
    (hrecu : ∀ i, ‖TG₁.u i α - TG₂.u i α‖ ≤ b) :
    (∀ i, ∀ t ∈ Icc α β, ‖TG₁.x i t - TG₂.x i t‖ ≤
        leafStabilityConst k Ca TG₁.L₀ * a * b) ∧
      (∀ i, ∀ t ∈ Icc α β, ‖TG₁.v i t - TG₂.v i t‖ ≤
        leafStabilityConst k Ca TG₁.L₀ * b) := by
  let W : ℝ → ℝ := fun t => leafW hk TG₁ TG₂ a t
  let C0 : ℝ := 8 * (k : ℝ) * Ca + TG₁.L₀
  let C1 : ℝ := C0 + 1
  have hC0nn : 0 ≤ C0 := by
    unfold C0
    have h1 : 0 ≤ 8 * (k : ℝ) * Ca := by positivity
    have h2 := TG₁.hL₀
    linarith
  have hC1pos : 0 < C1 := by
    unfold C1
    linarith
  have hWcont : ContinuousOn W (Icc α β) :=
    leafW_continuousOn hk TG₁ TG₂ a hI₁ hI₂
  have hαJ₁ : α ∈ TG₁.J := hI₁ ⟨le_rfl, hαβ⟩
  have hαJ₂ : α ∈ TG₂.J := hI₂ ⟨le_rfl, hαβ⟩
  have hW_integral_ineq : ∀ t ∈ Icc α β,
      W t ≤ 4 * b + (C1 / a) * ∫ s in α..t, W s := by
    intro t ht
    have hαt : α ≤ t := ht.1
    have htβ : t ≤ β := ht.2
    have hIt₁ : Icc α t ⊆ TG₁.J := (Icc_subset_Icc le_rfl htβ).trans hI₁
    have hIt₂ : Icc α t ⊆ TG₂.J := (Icc_subset_Icc le_rfl htβ).trans hI₂
    have hWint : IntervalIntegrable W volume α t := by
      have hcont : ContinuousOn W (Icc α t) := hWcont.mono (Icc_subset_Icc le_rfl htβ)
      exact hcont.intervalIntegrable_of_Icc hαt
    let Jint : ℝ := ∫ s in α..t, W s
    have hαJ₁t : α ∈ TG₁.J := hαJ₁
    have hαJ₂t : α ∈ TG₂.J := hαJ₂
    have htJ₁ : t ∈ TG₁.J := hI₁ ht
    have htJ₂ : t ∈ TG₂.J := hI₂ ht
    have hu_all : ∀ i, ‖TG₁.u i t - TG₂.u i t‖ ≤ b + (C0 / a) * Jint := by
      intro i
      have hu1 := TG₁.hu_int i α hαJ₁t t htJ₁
      have hu2 := TG₂.hu_int i α hαJ₂t t htJ₂
      have hu1' : TG₁.u i t - TG₁.u i α = ∫ s in α..t, TG₁.uDeriv i s := by
        simpa only [GroupSystem.uDeriv, GroupSystem.partners] using hu1
      have hu2' : TG₂.u i t - TG₂.u i α = ∫ s in α..t, TG₂.uDeriv i s := by
        simpa only [GroupSystem.uDeriv, GroupSystem.partners] using hu2
      have hint_u1 : IntervalIntegrable (TG₁.uDeriv i) volume α t :=
        uDeriv_intervalIntegrable_I TG₁ hαt hIt₁ i
      have hint_u2 : IntervalIntegrable (TG₂.uDeriv i) volume α t :=
        uDeriv_intervalIntegrable_I TG₂ hαt hIt₂ i
      have hdiff_int : (TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α) =
          ∫ s in α..t, (TG₁.uDeriv i s - TG₂.uDeriv i s) := by
        calc (TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α)
            = (TG₁.u i t - TG₁.u i α) - (TG₂.u i t - TG₂.u i α) := by abel
          _ = (∫ s in α..t, TG₁.uDeriv i s) - ∫ s in α..t, TG₂.uDeriv i s := by
              rw [hu1', hu2']
          _ = ∫ s in α..t, (TG₁.uDeriv i s - TG₂.uDeriv i s) :=
              (intervalIntegral.integral_sub hint_u1 hint_u2).symm
      have hpoint : ∀ s ∈ Icc α t,
          ‖TG₁.uDeriv i s - TG₂.uDeriv i s‖ ≤ (C0 / a) * W s := by
        intro s hs
        have hsI : s ∈ Icc α β := ⟨hs.1, le_trans hs.2 htβ⟩
        have h := norm_uDeriv_sub_le hk TG₁ TG₂ hN hcls E hE₁ hE₂ hE_lip
          ha ha1 hCa hI₁ hI₂ hB₁ hB₂ hsI i
        have h1 : (8 * (k : ℝ) * Ca + TG₁.L₀) = C0 := by rfl
        have h2 : leafW hk TG₁ TG₂ a s = W s := rfl
        rw [h1, h2] at h
        have h3 : C0 * W s / a = (C0 / a) * W s := by ring
        rwa [h3] at h
      have hint_norm : IntervalIntegrable
          (fun s => ‖TG₁.uDeriv i s - TG₂.uDeriv i s‖) volume α t :=
        (hint_u1.sub hint_u2).norm
      have hInt_le : ∫ s in α..t, ‖TG₁.uDeriv i s - TG₂.uDeriv i s‖ ≤
          ∫ s in α..t, (C0 / a) * W s :=
        intervalIntegral.integral_mono_on hαt hint_norm (hWint.const_mul (C0 / a)) hpoint
      have hconst_int : ∫ s in α..t, (C0 / a) * W s = (C0 / a) * Jint := by
        rw [intervalIntegral.integral_const_mul]
      have hInt_norm := intervalIntegral.norm_integral_le_integral_norm hαt
        (f := fun s => TG₁.uDeriv i s - TG₂.uDeriv i s) (μ := volume)
      have hdecomp : TG₁.u i t - TG₂.u i t =
          ((TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α)) +
            (TG₁.u i α - TG₂.u i α) := by abel
      calc ‖TG₁.u i t - TG₂.u i t‖
          = ‖((TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α)) +
              (TG₁.u i α - TG₂.u i α)‖ := congrArg norm hdecomp
        _ ≤ ‖(TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α)‖ +
              ‖TG₁.u i α - TG₂.u i α‖ := norm_add_le _ _
        _ = ‖∫ s in α..t, (TG₁.uDeriv i s - TG₂.uDeriv i s)‖ +
              ‖TG₁.u i α - TG₂.u i α‖ := by rw [hdiff_int]
        _ ≤ (∫ s in α..t, ‖TG₁.uDeriv i s - TG₂.uDeriv i s‖) +
              ‖TG₁.u i α - TG₂.u i α‖ := add_le_add_left hInt_norm _
        _ ≤ (∫ s in α..t, (C0 / a) * W s) + ‖TG₁.u i α - TG₂.u i α‖ :=
              add_le_add_left hInt_le _
        _ = (C0 / a) * Jint + ‖TG₁.u i α - TG₂.u i α‖ := by rw [hconst_int]
        _ ≤ (C0 / a) * Jint + b := by
              have hrec := hrecu i
              linarith
        _ = b + (C0 / a) * Jint := by ring
    have hx_all : ∀ i, ‖TG₁.x i t - TG₂.x i t‖ / a ≤ 3 * b + Jint / a := by
      intro i
      have hx1 := TG₁.hx_int i α hαJ₁t t htJ₁
      have hx2 := TG₂.hx_int i α hαJ₂t t htJ₂
      have hint_v1 : IntervalIntegrable (TG₁.v i) volume α t :=
        v_intervalIntegrable_I TG₁ hαt hIt₁ i
      have hint_v2 : IntervalIntegrable (TG₂.v i) volume α t :=
        v_intervalIntegrable_I TG₂ hαt hIt₂ i
      have hdiff_int : (TG₁.x i t - TG₂.x i t) - (TG₁.x i α - TG₂.x i α) =
          ∫ s in α..t, (TG₁.v i s - TG₂.v i s) := by
        calc (TG₁.x i t - TG₂.x i t) - (TG₁.x i α - TG₂.x i α)
            = (TG₁.x i t - TG₁.x i α) - (TG₂.x i t - TG₂.x i α) := by abel
          _ = (∫ s in α..t, TG₁.v i s) - ∫ s in α..t, TG₂.v i s := by
              rw [hx1, hx2]
          _ = ∫ s in α..t, (TG₁.v i s - TG₂.v i s) :=
              (intervalIntegral.integral_sub hint_v1 hint_v2).symm
      have hpoint : ∀ s ∈ Icc α t,
          ‖TG₁.v i s - TG₂.v i s‖ ≤ W s + 2 * b := by
        intro s hs
        have hsI : s ∈ Icc α β := ⟨hs.1, le_trans hs.2 htβ⟩
        have hv1 := TG₁.hv_eq i s (hI₁ hsI)
        have hv2 := TG₂.hv_eq i s (hI₂ hsI)
        have hvEq : TG₁.v i s - TG₂.v i s =
            (TG₁.u i s - TG₂.u i s) + (TG₁.g i s - TG₂.g i s) := by
          rw [hv1, hv2]
          abel
        have hu := norm_u_sub_le_leafW hk TG₁ TG₂ ha s i
        have hg : ‖TG₁.g i s - TG₂.g i s‖ ≤ 2 * b := by
          have h1 := hg₁ i s hsI
          have h2 := hg₂ i s hsI
          calc ‖TG₁.g i s - TG₂.g i s‖ ≤ ‖TG₁.g i s‖ + ‖TG₂.g i s‖ := norm_sub_le _ _
            _ ≤ b + b := add_le_add h1 h2
            _ = 2 * b := by ring
        have hu' : ‖TG₁.u i s - TG₂.u i s‖ ≤ W s := by
          have hWdef : leafW hk TG₁ TG₂ a s = W s := rfl
          rwa [hWdef] at hu
        calc ‖TG₁.v i s - TG₂.v i s‖
            = ‖(TG₁.u i s - TG₂.u i s) + (TG₁.g i s - TG₂.g i s)‖ := by rw [hvEq]
          _ ≤ ‖TG₁.u i s - TG₂.u i s‖ + ‖TG₁.g i s - TG₂.g i s‖ := norm_add_le _ _
          _ ≤ W s + 2 * b := add_le_add hu' hg
      have hint_vdiff : IntervalIntegrable (fun s => TG₁.v i s - TG₂.v i s) volume α t :=
        hint_v1.sub hint_v2
      have hint_normv : IntervalIntegrable
          (fun s => ‖TG₁.v i s - TG₂.v i s‖) volume α t := hint_vdiff.norm
      have hint_W2b : IntervalIntegrable (fun s => W s + 2 * b) volume α t :=
        hWint.add intervalIntegrable_const
      have hInt_le : ∫ s in α..t, ‖TG₁.v i s - TG₂.v i s‖ ≤
          ∫ s in α..t, (W s + 2 * b) :=
        intervalIntegral.integral_mono_on hαt hint_normv hint_W2b hpoint
      have hIntW2b : ∫ s in α..t, (W s + 2 * b) = Jint + 2 * b * (t - α) := by
        rw [intervalIntegral.integral_add hWint intervalIntegrable_const,
          intervalIntegral.integral_const]
        ring
      have hInt_norm := intervalIntegral.norm_integral_le_integral_norm hαt
        (f := fun s => TG₁.v i s - TG₂.v i s) (μ := volume)
      have hdecomp : TG₁.x i t - TG₂.x i t =
          ((TG₁.x i t - TG₂.x i t) - (TG₁.x i α - TG₂.x i α)) +
            (TG₁.x i α - TG₂.x i α) := by abel
      have hxbound : ‖TG₁.x i t - TG₂.x i t‖ ≤
          a * b + Jint + 2 * b * (t - α) := by
        have htri : ‖TG₁.x i t - TG₂.x i t‖ ≤
            ‖(TG₁.x i t - TG₂.x i t) - (TG₁.x i α - TG₂.x i α)‖ +
              ‖TG₁.x i α - TG₂.x i α‖ := by
          conv_lhs => rw [hdecomp]
          exact norm_add_le _ _
        calc ‖TG₁.x i t - TG₂.x i t‖
            ≤ ‖∫ s in α..t, (TG₁.v i s - TG₂.v i s)‖ +
                ‖TG₁.x i α - TG₂.x i α‖ := by
              simpa [hdiff_int] using htri
          _ ≤ (∫ s in α..t, ‖TG₁.v i s - TG₂.v i s‖) +
                ‖TG₁.x i α - TG₂.x i α‖ := add_le_add_left hInt_norm _
          _ ≤ (∫ s in α..t, (W s + 2 * b)) + ‖TG₁.x i α - TG₂.x i α‖ :=
                add_le_add_left hInt_le _
          _ = Jint + 2 * b * (t - α) + ‖TG₁.x i α - TG₂.x i α‖ := by rw [hIntW2b]
          _ ≤ Jint + 2 * b * (t - α) + a * b := by
                have hrec := hrecx i
                linarith
          _ = a * b + Jint + 2 * b * (t - α) := by ring
      have hta : t - α ≤ a := by linarith [hlenI, htβ]
      have h2b : 2 * b * (t - α) ≤ 2 * b * a :=
        mul_le_mul_of_nonneg_left hta (by positivity)
      have hxbound' : ‖TG₁.x i t - TG₂.x i t‖ ≤ a * b + Jint + 2 * b * a := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hxbound' ha.le
      have heq : (a * b + Jint + 2 * b * a) / a = 3 * b + Jint / a := by
        field_simp [ne_of_gt ha]
        ring
      rwa [heq] at hdiv
    have hWle : W t ≤ 4 * b + (C1 / a) * Jint := by
      change leafW hk TG₁ TG₂ a t ≤ 4 * b + (C1 / a) * Jint
      apply leafW_le hk TG₁ TG₂ a t (4 * b + (C1 / a) * Jint)
      intro i
      have hx := hx_all i
      have hu := hu_all i
      have hsum : ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖ ≤
          (3 * b + Jint / a) + (b + (C0 / a) * Jint) := add_le_add hx hu
      have heq : (3 * b + Jint / a) + (b + (C0 / a) * Jint) =
          4 * b + (C1 / a) * Jint := by
        unfold C1
        field_simp [ne_of_gt ha]
        ring
      linarith
    rwa [show Jint = ∫ s in α..t, W s from rfl] at hWle
  have hW_bound : ∀ t ∈ Icc α β, W t ≤ 4 * b * Real.exp C1 := by
    intro t ht
    have hαt : α ≤ t := ht.1
    have hWint : IntervalIntegrable W volume α t := by
      have hcont : ContinuousOn W (Icc α t) :=
        hWcont.mono (Icc_subset_Icc le_rfl ht.2)
      exact hcont.intervalIntegrable_of_Icc hαt
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc α t, W s ≤ M := by
      have hcont : ContinuousOn W (Icc α t) :=
        hWcont.mono (Icc_subset_Icc le_rfl ht.2)
      have hbddImage : BddAbove (W '' Icc α t) := isCompact_Icc.bddAbove_image hcont
      refine ⟨max (sSup (W '' Icc α t)) 0, le_max_right _ _, ?_⟩
      intro s hs
      have hmem : W s ∈ W '' Icc α t := ⟨s, hs, rfl⟩
      exact (le_csSup hbddImage hmem).trans (le_max_left _ _)
    have hgron : ∀ s ∈ Icc α t, W s ≤ 4 * b + ∫ u in α..s, (C1 / a) * W u := by
      intro s hs
      have hsI : s ∈ Icc α β := ⟨hs.1, le_trans hs.2 ht.2⟩
      have h := hW_integral_ineq s hsI
      have hconst : (C1 / a) * ∫ u in α..s, W u = ∫ u in α..s, (C1 / a) * W u := by
        rw [intervalIntegral.integral_const_mul]
      rwa [hconst] at h
    have hw_nn : ∀ s ∈ Icc α t, 0 ≤ (C1 / a) := fun _ _ =>
      div_nonneg hC1pos.le ha.le
    have hWphi_int : IntervalIntegrable (fun s => (C1 / a) * W s) volume α t :=
      hWint.const_mul (C1 / a)
    have hA_nn : 0 ≤ 4 * b := by linarith
    have hgronwall := integral_gronwall (a := α) (b := t) hαt hA_nn
      (w := fun _ : ℝ => C1 / a) (φ := W) intervalIntegrable_const hw_nn hbdd hWphi_int hgron
    have htmem : t ∈ Icc α t := ⟨hαt, le_rfl⟩
    have hWt := hgronwall t htmem
    have hexp_le : Real.exp (∫ s in α..t, (C1 / a)) ≤ Real.exp C1 := by
      apply Real.exp_le_exp.mpr
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have hta : t - α ≤ a := by linarith [hlenI, ht.2]
      have hC1a_nn : 0 ≤ C1 / a := div_nonneg hC1pos.le ha.le
      calc (C1 / a) * (t - α) ≤ (C1 / a) * a := mul_le_mul_of_nonneg_left hta hC1a_nn
        _ = C1 := by field_simp [ne_of_gt ha]
    have hWt' : W t ≤ 4 * b * Real.exp C1 := by
      calc W t ≤ 4 * b * Real.exp (∫ s in α..t, (C1 / a)) := hWt
        _ ≤ 4 * b * Real.exp C1 := by
            exact mul_le_mul_of_nonneg_left hexp_le (by linarith)
    exact hWt'
  constructor
  · intro i t ht
    have hW := hW_bound t ht
    have hx := norm_x_sub_le_leafW hk TG₁ TG₂ ha t i
    have hxW : ‖TG₁.x i t - TG₂.x i t‖ ≤ a * W t := by simpa [W] using hx
    have hCge : 4 * Real.exp C1 ≤ leafStabilityConst k Ca TG₁.L₀ := by
      unfold leafStabilityConst
      have he : 8 * (k : ℝ) * Ca + TG₁.L₀ + 1 = C1 := by
        unfold C1 C0
        ring
      rw [← he]
      linarith [Real.exp_pos C1]
    calc ‖TG₁.x i t - TG₂.x i t‖
        ≤ a * W t := hxW
      _ ≤ a * (4 * b * Real.exp C1) := mul_le_mul_of_nonneg_left hW ha.le
      _ = (4 * Real.exp C1) * a * b := by ring
      _ ≤ leafStabilityConst k Ca TG₁.L₀ * a * b := by
          have h1 : 4 * Real.exp C1 * a ≤ leafStabilityConst k Ca TG₁.L₀ * a :=
            mul_le_mul_of_nonneg_right hCge ha.le
          exact mul_le_mul_of_nonneg_right h1 hb
  · intro i t ht
    have hW := hW_bound t ht
    have hu := norm_u_sub_le_leafW hk TG₁ TG₂ ha t i
    have huW : ‖TG₁.u i t - TG₂.u i t‖ ≤ W t := by simpa [W] using hu
    have hv1 := TG₁.hv_eq i t (hI₁ ht)
    have hv2 := TG₂.hv_eq i t (hI₂ ht)
    have hvEq : TG₁.v i t - TG₂.v i t =
        (TG₁.u i t - TG₂.u i t) + (TG₁.g i t - TG₂.g i t) := by
      rw [hv1, hv2]
      abel
    have hg : ‖TG₁.g i t - TG₂.g i t‖ ≤ 2 * b := by
      have h1 := hg₁ i t ht
      have h2 := hg₂ i t ht
      calc ‖TG₁.g i t - TG₂.g i t‖ ≤ ‖TG₁.g i t‖ + ‖TG₂.g i t‖ := norm_sub_le _ _
        _ ≤ b + b := add_le_add h1 h2
        _ = 2 * b := by ring
    have hCstab_eq : 4 * Real.exp C1 + 2 = leafStabilityConst k Ca TG₁.L₀ := by
      unfold leafStabilityConst
      have he : 8 * (k : ℝ) * Ca + TG₁.L₀ + 1 = C1 := by
        unfold C1 C0
        ring
      rw [← he]
    calc ‖TG₁.v i t - TG₂.v i t‖
        = ‖(TG₁.u i t - TG₂.u i t) + (TG₁.g i t - TG₂.g i t)‖ := by rw [hvEq]
      _ ≤ ‖TG₁.u i t - TG₂.u i t‖ + ‖TG₁.g i t - TG₂.g i t‖ := norm_add_le _ _
      _ ≤ W t + 2 * b := add_le_add huW hg
      _ ≤ 4 * b * Real.exp C1 + 2 * b := by linarith
      _ = (4 * Real.exp C1 + 2) * b := by ring
      _ = leafStabilityConst k Ca TG₁.L₀ * b := by rw [hCstab_eq]


inductive DyadicTree
| leaf : DyadicTree
| node : DyadicTree → DyadicTree → DyadicTree

namespace DyadicTree

def leaves : DyadicTree → ℕ
| leaf => 1
| node l r => l.leaves + r.leaves

def depths : DyadicTree → List ℕ
| leaf => [0]
| node l r => (l.depths.map (· + 1)) ++ (r.depths.map (· + 1))

def first : DyadicTree → ℕ
| leaf => 0
| node l _ => l.first + 1

def last : DyadicTree → ℕ
| leaf => 0
| node _ r => r.last + 1

lemma headD_append_of_left_ne_nil (l1 l2 : List ℕ) (h : l1 ≠ []) (d : ℕ) :
    (l1 ++ l2).headD d = l1.headD d := by
  rcases List.exists_cons_of_ne_nil h with ⟨a, t, rfl⟩
  simp

lemma getLastD_defaults_eq (l : List ℕ) (h : l ≠ []) (d d' : ℕ) :
    l.getLastD d = l.getLastD d' := by
  rcases List.exists_cons_of_ne_nil h with ⟨a, t, rfl⟩
  rw [List.getLastD_cons, List.getLastD_cons]

lemma getLastD_append_of_right_ne_nil (l1 l2 : List ℕ) (h : l2 ≠ []) (d : ℕ) :
    (l1 ++ l2).getLastD d = l2.getLastD d := by
  induction l1 generalizing d with
  | nil => simp
  | cons a t ih =>
      rw [List.cons_append]
      simp only [List.getLastD_cons]
      rw [ih (d := a)]
      exact getLastD_defaults_eq l2 h a d

lemma map_succ_headD (l : List ℕ) (h : l ≠ []) :
    (l.map (· + 1)).headD 0 = l.headD 0 + 1 := by
  rcases List.exists_cons_of_ne_nil h with ⟨a, t, rfl⟩
  simp

lemma map_succ_getLastD_gen (t : List ℕ) (d : ℕ) :
    (t.map (· + 1)).getLastD (d + 1) = t.getLastD d + 1 := by
  induction t generalizing d with
  | nil => simp
  | cons b u ih =>
      simp only [List.map_cons, List.getLastD_cons]
      exact ih (d := b)

lemma map_succ_getLastD (l : List ℕ) (h : l ≠ []) :
    (l.map (· + 1)).getLastD 0 = l.getLastD 0 + 1 := by
  rcases List.exists_cons_of_ne_nil h with ⟨a, t, rfl⟩
  simp only [List.map_cons]
  rw [List.getLastD_cons, map_succ_getLastD_gen t a]
  rw [List.getLastD_cons]

lemma depths_ne_nil : ∀ T : DyadicTree, T.depths ≠ [] := by
  intro T
  induction T with
  | leaf => simp [depths]
  | node l r ihl ihr =>
      rcases List.exists_cons_of_ne_nil ihl with ⟨a, t, ht⟩
      simp [depths, ht]

lemma headD_depths : ∀ T : DyadicTree, T.depths.headD 0 = T.first := by
  intro T
  induction T with
  | leaf => simp [depths, first]
  | node l r ihl ihr =>
      have hl := depths_ne_nil l
      simp only [depths]
      rw [headD_append_of_left_ne_nil _ _ (by simpa using hl) 0]
      rw [map_succ_headD l.depths hl, ihl]
      simp [first]

lemma getLastD_depths : ∀ T : DyadicTree, T.depths.getLastD 0 = T.last := by
  intro T
  induction T with
  | leaf => simp [depths, last]
  | node l r ihl ihr =>
      have hr := depths_ne_nil r
      simp only [depths]
      rw [getLastD_append_of_right_ne_nil _ _ (by simpa using hr) 0]
      rw [map_succ_getLastD r.depths hr, ihr]
      simp [last]

def listTV : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => Nat.dist a b + listTV (b :: rest)

lemma listTV_map_succ (l : List ℕ) : listTV (l.map (· + 1)) = listTV l := by
  induction l with
  | nil => simp [listTV]
  | cons a t ih =>
      cases t with
      | nil => simp [listTV]
      | cons b rest =>
          simp only [List.map_cons, listTV]
          have hmap : ((b + 1) :: List.map (fun x => x + 1) rest) =
              List.map (fun x => x + 1) (b :: rest) := rfl
          rw [hmap, ih, Nat.dist_add_add_right]

lemma listTV_append (l1 l2 : List ℕ) (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    listTV (l1 ++ l2) = listTV l1 + listTV l2 +
      Nat.dist (l1.getLastD 0) (l2.headD 0) := by
  induction l1 with
  | nil => contradiction
  | cons a t ih =>
      cases t with
      | nil =>
          rcases List.exists_cons_of_ne_nil h2 with ⟨b, u, rfl⟩
          simp [listTV]
          ring
      | cons b rest =>
          have hlast : (a :: b :: rest).getLastD 0 = (b :: rest).getLastD 0 := by
            rw [List.getLastD_cons]
            exact (getLastD_defaults_eq (b :: rest) (by simp) a 0).symm
          have ih' := ih (by simp)
          simp only [List.cons_append, listTV]
          rw [← List.cons_append, ih', hlast]
          ring

def tv (T : DyadicTree) : ℕ := listTV T.depths

lemma tv_node (l r : DyadicTree) :
    (node l r).tv = l.tv + r.tv + Nat.dist l.last r.first := by
  have hl := depths_ne_nil l
  have hr := depths_ne_nil r
  have h1 : (l.depths.map (· + 1)) ≠ [] := by simpa using hl
  have h2 : (r.depths.map (· + 1)) ≠ [] := by simpa using hr
  unfold tv
  simp only [depths]
  rw [listTV_append _ _ h1 h2]
  have hlastmap : (l.depths.map (· + 1)).getLastD 0 = l.last + 1 := by
    rw [map_succ_getLastD l.depths hl, getLastD_depths]
  have hheadmap : (r.depths.map (· + 1)).headD 0 = r.first + 1 := by
    rw [map_succ_headD r.depths hr, headD_depths]
  rw [hlastmap, hheadmap, Nat.dist_add_add_right]
  simp [tv, listTV_map_succ]

lemma dist_le_add (a b : ℕ) : Nat.dist a b ≤ a + b := by
  by_cases h : a ≤ b
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · have hb : b ≤ a := le_of_lt (lt_of_not_ge h)
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hb]
    omega

lemma tv_bound : ∀ T : DyadicTree, T.tv + T.first + T.last + 2 ≤ 2 * T.leaves := by
  intro T
  induction T with
  | leaf => simp [tv, listTV, depths, first, last, leaves]
  | node l r ihl ihr =>
      rw [tv_node]
      simp only [first, last, leaves]
      have hd := dist_le_add l.last r.first
      omega

lemma length_depths : ∀ T : DyadicTree, T.depths.length = T.leaves := by
  intro T
  induction T with
  | leaf => simp [depths, leaves]
  | node l r ihl ihr =>
      simp [depths, leaves, List.length_append, ihl, ihr]

def preorder : DyadicTree → List Bool
| leaf => [true]
| node l r => false :: (l.preorder ++ r.preorder)

lemma leaves_pos : ∀ T : DyadicTree, 0 < T.leaves := by
  intro T
  induction T with
  | leaf => simp [leaves]
  | node l r ihl ihr =>
      simp [leaves]
      omega

lemma preorder_length : ∀ T : DyadicTree, T.preorder.length = 2 * T.leaves - 1 := by
  intro T
  induction T with
  | leaf => simp [preorder, leaves]
  | node l r ihl ihr =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      simp [preorder, leaves, ihl, ihr]
      omega

def parseFuel : ℕ → List Bool → Option (DyadicTree × List Bool)
  | 0, _ => none
  | fuel + 1, [] => none
  | fuel + 1, true :: rest => some (leaf, rest)
  | fuel + 1, false :: rest =>
      match parseFuel fuel rest with
      | none => none
      | some (l, rest1) =>
          match parseFuel fuel rest1 with
          | none => none
          | some (r, rest2) => some (node l r, rest2)

lemma parseFuel_succ : ∀ (fuel : ℕ) (w : List Bool) (r : DyadicTree × List Bool),
    parseFuel fuel w = some r → parseFuel (fuel + 1) w = some r := by
  intro fuel
  induction fuel with
  | zero =>
      intro w r h
      simp [parseFuel] at h
  | succ fuel ih =>
      intro w r h
      cases w with
      | nil => simp [parseFuel] at h
      | cons b rest =>
          cases b with
          | false =>
              cases hrest : parseFuel fuel rest with
              | none =>
                  simp [parseFuel, hrest] at h
              | some p =>
                  rcases p with ⟨l, rest1⟩
                  cases hrest1 : parseFuel fuel rest1 with
                  | none =>
                      simp [parseFuel, hrest, hrest1] at h
                  | some q =>
                      rcases q with ⟨r1, rest2⟩
                      simp [parseFuel, hrest, hrest1] at h
                      subst h
                      have h1 := ih rest (l, rest1) hrest
                      have h2 := ih rest1 (r1, rest2) hrest1
                      simp [parseFuel, h1, h2]
          | true =>
              simp [parseFuel] at h ⊢
              exact h

lemma parseFuel_mono {fuel fuel' : ℕ} (hle : fuel ≤ fuel')
    (w : List Bool) (r : DyadicTree × List Bool) :
    parseFuel fuel w = some r → parseFuel fuel' w = some r := by
  induction fuel' with
  | zero =>
      intro h
      have hf : fuel = 0 := by omega
      subst hf
      exact h
  | succ fuel' ih =>
      intro h
      by_cases hEq : fuel = fuel' + 1
      · subst hEq
        simpa using h
      · have hle' : fuel ≤ fuel' := by omega
        have hstep : parseFuel fuel' w = some r := ih hle' h
        exact parseFuel_succ fuel' w r hstep

lemma parseFuel_preorder_append : ∀ (T : DyadicTree) (extra : List Bool),
    parseFuel (2 * (T.preorder ++ extra).length + 2) (T.preorder ++ extra) =
      some (T, extra) := by
  intro T
  induction T with
  | leaf =>
      intro extra
      simp [preorder, parseFuel]
  | node l r ihl ihr =>
      intro extra
      let rest := l.preorder ++ (r.preorder ++ extra)
      have hpre : (node l r).preorder ++ extra = false :: rest := by
        simp [preorder, rest, List.append_assoc]
      rw [hpre]
      have hparse_l : parseFuel (2 * (false :: rest).length + 1) rest =
          some (l, r.preorder ++ extra) := by
        have hbase := ihl (r.preorder ++ extra)
        have hle : 2 * (l.preorder ++ (r.preorder ++ extra)).length + 2 ≤
            2 * (false :: rest).length + 1 := by
          simp [rest]
        exact parseFuel_mono hle rest (l, r.preorder ++ extra) hbase
      have hparse_r : parseFuel (2 * (false :: rest).length + 1)
          (r.preorder ++ extra) = some (r, extra) := by
        have hbase := ihr extra
        have hle : 2 * (r.preorder ++ extra).length + 2 ≤
            2 * (false :: rest).length + 1 := by
          simp [rest]
        exact parseFuel_mono hle (r.preorder ++ extra) (r, extra) hbase
      simp only [parseFuel]
      rw [hparse_l]
      simp only
      rw [hparse_r]

lemma preorder_injective : Function.Injective DyadicTree.preorder := by
  intro T T' h
  have hT := parseFuel_preorder_append T []
  have hT' := parseFuel_preorder_append T' []
  simp only [List.append_nil] at hT hT'
  have hT2 : parseFuel (2 * T'.preorder.length + 2) T'.preorder = some (T, []) := by
    simpa [h] using hT
  have := hT2.symm.trans hT'
  exact Prod.ext_iff.mp (Option.some.inj this) |>.1

def leafPositions : DyadicTree → ℕ → ℕ → List (ℕ × ℕ)
| leaf, m, j => [(m, j)]
| node l r, m, j =>
    leafPositions l (m + 1) (2 * j) ++ leafPositions r (m + 1) (2 * j + 1)

lemma leafPositions_length : ∀ (T : DyadicTree) (m j : ℕ),
    (leafPositions T m j).length = T.leaves := by
  intro T
  induction T with
  | leaf => intro m j; simp [leafPositions, leaves]
  | node l r ihl ihr =>
      intro m j
      simp [leafPositions, leaves, ihl, ihr]

noncomputable def leafAt (T : DyadicTree) (i : Fin T.leaves) : ℕ × ℕ :=
  (leafPositions T 0 0).get ⟨i.1, by rw [leafPositions_length]; exact i.2⟩

noncomputable def padTreeCode (T : DyadicTree) (Kmax : ℕ) : Fin (2 * Kmax) → Bool :=
  fun i => if h : i.1 < T.preorder.length then T.preorder.get ⟨i.1, h⟩ else false

lemma tree_eq_of_padTreeCode_eq {T T' : DyadicTree} {K Kmax : ℕ}
    (hK : T.leaves = K) (hK' : T'.leaves = K) (hKmax : K ≤ Kmax)
    (hcode : padTreeCode T Kmax = padTreeCode T' Kmax) :
    T = T' := by
  apply DyadicTree.preorder_injective
  have hlenT : T.preorder.length = 2 * K - 1 := by
    rw [DyadicTree.preorder_length, hK]
  have hlenT' : T'.preorder.length = 2 * K - 1 := by
    rw [DyadicTree.preorder_length, hK']
  have hlen : T.preorder.length = T'.preorder.length := by rw [hlenT, hlenT']
  apply List.ext_getElem hlen
  intro i hi hi'
  have hKpos : 0 < K := by
    rw [← hK]
    exact DyadicTree.leaves_pos T
  have hilt : i < 2 * Kmax := by
    have : i < 2 * K - 1 := by rwa [hlenT] at hi
    omega
  have hval := congrFun hcode ⟨i, hilt⟩
  simpa [padTreeCode, hi, hi'] using hval

lemma leafPositions_map_fst_eq : ∀ (T : DyadicTree) (m j : ℕ),
    (leafPositions T m j).map Prod.fst = T.depths.map (fun x => x + m) := by
  intro T
  induction T with
  | leaf =>
      intro m j
      simp [leafPositions, depths]
  | node l r ihl ihr =>
      intro m j
      have hcomp : ∀ (l : List ℕ) (m : ℕ),
          (l.map (fun x => x + 1)).map (fun x => x + m) =
            l.map (fun x => x + (m + 1)) := by
        intro l m
        rw [List.map_map]
        congr 1
        funext x
        simp only [Function.comp_apply]
        omega
      simp [leafPositions, depths, List.map_append, ihl, ihr, hcomp]
end DyadicTree

/-- The adaptive dyadic tree of a test group, truncated at `D` levels: good nodes are
leaves, non-good nodes are split (the recursion stops at level `D`). -/
noncomputable def adaptiveTree {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ℕ → ℕ → ℕ → DyadicTree
  | 0, _, _ => DyadicTree.leaf
  | d + 1, m, j =>
      if goodDyadicInterval TG δ m j then DyadicTree.leaf
      else DyadicTree.node (adaptiveTree TG δ d (m + 1) (2 * j))
          (adaptiveTree TG δ d (m + 1) (2 * j + 1))

/-- The leaves of the adaptive tree, in left-to-right order, with their dyadic indices. -/
noncomputable def adaptiveLeaves {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, m, j => [(m, j)]
  | d + 1, m, j =>
      if goodDyadicInterval TG δ m j then [(m, j)]
      else adaptiveLeaves TG δ d (m + 1) (2 * j) ++
        adaptiveLeaves TG δ d (m + 1) (2 * j + 1)

/-- The maximal good leaves (from `goodDyadicLeaves`) that lie inside a dyadic node. -/
noncomputable def goodSubLeaves {k : ℕ} (TG : TestGroup k) (δ : ℝ) (D m j : ℕ) :
    Finset (ℕ × ℕ) :=
  (goodDyadicLeaves TG δ D).filter (fun p : ℕ × ℕ =>
    dyadInterval TG.t₁ p.1 p.2 ⊆ dyadInterval TG.t₁ m j)

lemma adaptiveLeaves_ne_nil {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, adaptiveLeaves TG δ d m j ≠ [] := by
  intro d
  induction d with
  | zero => intro m j; simp [adaptiveLeaves]
  | succ d ih =>
      intro m j
      by_cases hg : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, hg]
      · have h1 := ih (m + 1) (2 * j)
        simp [adaptiveLeaves, hg, h1]

lemma dyadInterval_length_le_of_subset {s : ℝ} (hs : 0 ≤ s) {m m' j j'}
    (hsub : dyadInterval s m' j' ⊆ dyadInterval s m j) :
    dyadicRight s m' j' - dyadicLeft s m' j' ≤
      dyadicRight s m j - dyadicLeft s m j := by
  have hleftmem : dyadicLeft s m' j' ∈ dyadInterval s m' j' := by
    rw [dyadInterval_eq_Icc_dyadic]
    exact ⟨le_rfl, dyadicLeft_le_right hs m' j'⟩
  have hrightmem : dyadicRight s m' j' ∈ dyadInterval s m' j' := by
    rw [dyadInterval_eq_Icc_dyadic]
    exact ⟨dyadicLeft_le_right hs m' j', le_rfl⟩
  have hleft := hsub hleftmem
  have hright := hsub hrightmem
  rw [dyadInterval_eq_Icc_dyadic] at hleft hright
  rw [Set.mem_Icc] at hleft hright
  linarith

lemma goodSubLeaves_of_good {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {D m j : ℕ} (hmD : m ≤ D) (hj : j < 2 ^ m)
    (hgood : goodDyadicInterval TG δ m j)
    (hpar : m = 0 ∨ ¬ goodDyadicInterval TG δ (m - 1) (j / 2)) :
    goodSubLeaves TG δ D m j = {(m, j)} := by
  have hnode : (m, j) ∈ dyadicNodes D := by
    rw [mem_dyadicNodes]
    exact ⟨hmD, hj⟩
  have hleaf : (m, j) ∈ goodDyadicLeaves TG δ D := by
    rw [goodDyadicLeaves, Finset.mem_filter]
    exact ⟨hnode, hgood, hpar⟩
  have hmem : (m, j) ∈ goodSubLeaves TG δ D m j := by
    rw [goodSubLeaves, Finset.mem_filter]
    exact ⟨hleaf, subset_rfl⟩
  have huniq : ∀ q ∈ goodSubLeaves TG δ D m j, q = (m, j) := by
    intro q hq
    rcases q with ⟨q1, q2⟩
    rw [goodSubLeaves, Finset.mem_filter] at hq
    rcases hq with ⟨hqleaf, hqsub⟩
    have hqleaf0 := hqleaf
    rw [goodDyadicLeaves, Finset.mem_filter] at hqleaf
    rcases hqleaf with ⟨hqnode, hqgood, hqpar⟩
    rw [mem_dyadicNodes] at hqnode
    have hqj : q2 < 2 ^ q1 := hqnode.2
    have hmlq : m ≤ q1 := by
      by_contra hnot
      have hlt : q1 < m := Nat.lt_of_not_ge hnot
      have hlen_le := dyadInterval_length_le_of_subset hs.le hqsub
      rw [dyadic_length, dyadic_length] at hlen_le
      have hpow : (2 : ℝ) ^ q1 < (2 : ℝ) ^ m :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
      have hdiv_lt : TG.t₁ / (2 : ℝ) ^ m < TG.t₁ / (2 : ℝ) ^ q1 :=
        div_lt_div_of_pos_left hs (by positivity) hpow
      linarith
    have hanc := dyadic_ancestor_eq_of_interval_subset (s := TG.t₁) hs
      (m := m) (m' := q1) (j := j) (j' := q2) hmlq hqj hqsub
    by_cases hEq : q1 = m
    · subst hEq
      have hq2 : q2 = j := by simpa using hanc
      exact Prod.ext rfl hq2
    · have hlt : m < q1 := lt_of_le_of_ne hmlq (Ne.symm hEq)
      let d := q1 - m
      have hd : 1 ≤ d := by omega
      have hpdiv : (q2 / 2) / 2 ^ (d - 1) = j := by
        rw [Nat.div_div_eq_div_mul]
        have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
          conv_rhs => rw [← Nat.sub_add_cancel hd]
          rw [pow_succ]
          ring
        rw [hpow]
        exact hanc
      have hindex_lt : q2 / 2 < 2 ^ (m + (d - 1)) := by
        have hltpow : q2 < 2 ^ (m + d) := by
          have hq1 : q1 = m + d := by omega
          rwa [hq1] at hqj
        have h2 : 2 ^ (m + d) = 2 * 2 ^ (m + (d - 1)) := by
          have hm : m + d = (m + (d - 1)) + 1 := by omega
          rw [hm, pow_succ, mul_comm]
        rw [h2] at hltpow
        exact Nat.div_lt_of_lt_mul hltpow
      have hgood_parent : goodDyadicInterval TG δ (q1 - 1) (q2 / 2) := by
        have hgood' := goodDyadicInterval_of_ancestor_add (TG := TG) (δ := δ) hs
          (m := m) (d := d - 1) (j := q2 / 2) hindex_lt (by
            rw [hpdiv]
            exact hgood)
        have hlevel : m + (d - 1) = q1 - 1 := by omega
        rwa [hlevel] at hgood'
      have hqnot0 : q1 ≠ 0 := by omega
      rcases hqpar with h0 | hnot
      · exact absurd h0 hqnot0
      · exact absurd hgood_parent hnot

  ext q
  simp only [Finset.mem_singleton]
  constructor
  · intro hq
    exact huniq q hq
  · intro hq
    rw [hq]
    exact hmem

lemma level_le_of_interval_subset {s : ℝ} (hs : 0 < s) {m m' j j'}
    (hsub : dyadInterval s m' j' ⊆ dyadInterval s m j) : m ≤ m' := by
  by_contra hnot
  have hlt : m' < m := Nat.lt_of_not_ge hnot
  have hlen_le := dyadInterval_length_le_of_subset hs.le hsub
  rw [dyadic_length, dyadic_length] at hlen_le
  have hpow : (2 : ℝ) ^ m' < (2 : ℝ) ^ m :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
  have hdiv_lt : s / (2 : ℝ) ^ m < s / (2 : ℝ) ^ m' :=
    div_lt_div_of_pos_left hs (by positivity) hpow
  linarith

lemma goodSubLeaves_child_union {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {D m j : ℕ} (hmD : m < D) (hj : j < 2 ^ m)
    (hnotgood : ¬ goodDyadicInterval TG δ m j) :
    goodSubLeaves TG δ D m j =
      goodSubLeaves TG δ D (m + 1) (2 * j) ∪
        goodSubLeaves TG δ D (m + 1) (2 * j + 1) := by
  have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  have h2j : 2 * j < 2 ^ (m + 1) := by rw [hpow]; omega
  have h2j1 : 2 * j + 1 < 2 ^ (m + 1) := by omega
  have hchildL : dyadInterval TG.t₁ (m + 1) (2 * j) ⊆ dyadInterval TG.t₁ m j := by
    have h := dyadInterval_subset_parent (s := TG.t₁) hs.le (m := m + 1) (j := 2 * j)
      (by omega) h2j
    simpa using h
  have hchildR : dyadInterval TG.t₁ (m + 1) (2 * j + 1) ⊆ dyadInterval TG.t₁ m j := by
    have h := dyadInterval_subset_parent (s := TG.t₁) hs.le (m := m + 1)
      (j := 2 * j + 1) (by omega) h2j1
    have hidx : (2 * j + 1) / 2 = j := by omega
    simpa [hidx] using h
  ext q
  constructor
  · intro hq
    rcases q with ⟨q1, q2⟩
    rw [goodSubLeaves, Finset.mem_filter] at hq
    rcases hq with ⟨hqleaf, hqsub⟩
    have hqleaf0 := hqleaf
    rw [goodDyadicLeaves, Finset.mem_filter] at hqleaf
    rcases hqleaf with ⟨hqnode, hqgood, hqpar⟩
    rw [mem_dyadicNodes] at hqnode
    have hqj : q2 < 2 ^ q1 := hqnode.2
    have hmlq : m ≤ q1 := level_le_of_interval_subset hs hqsub
    have hq1gt : m < q1 := by
      rcases lt_or_eq_of_le hmlq with hlt | hEq
      · exact hlt
      · subst hEq
        have hq2 : q2 = j := by
          have hanc := dyadic_ancestor_eq_of_interval_subset (s := TG.t₁) hs
            (m := m) (m' := m) (j := j) (j' := q2) le_rfl hqj hqsub
          simpa using hanc
        rw [hq2] at hqgood
        exact absurd hqgood hnotgood
    have hanc := dyadic_ancestor_eq_of_interval_subset (s := TG.t₁) hs
      (m := m) (m' := q1) (j := j) (j' := q2) hmlq hqj hqsub
    let e := q1 - (m + 1)
    let kk := q2 / 2 ^ e
    have he1 : e + 1 = q1 - m := by omega
    have hkdiv : kk / 2 = j := by
      dsimp [kk]
      rw [Nat.div_div_eq_div_mul]
      have hpow2 : 2 ^ e * 2 = 2 ^ (e + 1) := by
        rw [pow_succ]
      rw [hpow2, he1]
      exact hanc
    have hk_cases : kk = 2 * j ∨ kk = 2 * j + 1 := by
      have hmod : kk % 2 = 0 ∨ kk % 2 = 1 := by
        have hlt := Nat.mod_lt kk (by norm_num : 0 < 2)
        omega
      have hdecomp := Nat.div_add_mod kk 2
      rw [hkdiv] at hdecomp
      rcases hmod with hmod | hmod <;> omega
    have hq2lt : q2 < 2 ^ q1 := hqj
    have hsubk : dyadInterval TG.t₁ q1 q2 ⊆ dyadInterval TG.t₁ (m + 1) kk := by
      have hq2pow : q2 < 2 ^ ((m + 1) + e) := by
        rwa [show (m + 1) + e = q1 by omega]
      have h := dyadInterval_subset_ancestor (s := TG.t₁) hs.le
        (m := m + 1) (d := e) (j := q2) hq2pow
      simpa [kk, show (m + 1) + e = q1 by omega] using h
    have hmemk : (q1, q2) ∈ goodSubLeaves TG δ D (m + 1) kk := by
      rw [goodSubLeaves, Finset.mem_filter]
      exact ⟨hqleaf0, hsubk⟩
    rcases hk_cases with hk | hk
    · rw [hk] at hmemk
      exact Finset.mem_union_left _ hmemk
    · rw [hk] at hmemk
      exact Finset.mem_union_right _ hmemk
  · intro hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rw [goodSubLeaves, Finset.mem_filter] at hq
      rcases hq with ⟨hqleaf, hqsub⟩
      rw [goodSubLeaves, Finset.mem_filter]
      exact ⟨hqleaf, hqsub.trans hchildL⟩
    · rw [goodSubLeaves, Finset.mem_filter] at hq
      rcases hq with ⟨hqleaf, hqsub⟩
      rw [goodSubLeaves, Finset.mem_filter]
      exact ⟨hqleaf, hqsub.trans hchildR⟩

lemma dyadInterval_zero_zero (s : ℝ) : dyadInterval s 0 0 = Icc 0 s := by
  rw [dyadInterval_eq_Icc_dyadic]
  simp [dyadicLeft, dyadicRight]

lemma goodSubLeaves_root {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁) (D : ℕ) :
    goodSubLeaves TG δ D 0 0 = goodDyadicLeaves TG δ D := by
  ext p
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).1
  · intro hp
    rw [goodDyadicLeaves] at hp
    rw [goodSubLeaves, Finset.mem_filter]
    refine ⟨hp, ?_⟩
    have hpnode : p ∈ dyadicNodes D := (Finset.mem_filter.mp hp).1
    rw [mem_dyadicNodes] at hpnode
    have hpj := hpnode.2
    have hsubJ := dyadInterval_subset_J TG hs hpj
    have hroot : TG.J = dyadInterval TG.t₁ 0 0 := by
      rw [dyadInterval_zero_zero]
      change Icc TG.t₀ TG.t₁ = Icc 0 TG.t₁
      rw [TG.ht₀]
    rwa [hroot] at hsubJ

lemma adaptiveLeaves_toFinset_eq_goodSubLeaves {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {D : ℕ}
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) :
    ∀ d m j, m + d = D → j < 2 ^ m →
      (m = 0 ∨ ¬ goodDyadicInterval TG δ (m - 1) (j / 2)) →
      (adaptiveLeaves TG δ d m j).toFinset = goodSubLeaves TG δ D m j := by
  intro d
  induction d with
  | zero =>
      intro m j hmd hj hpar
      have hmD : m ≤ D := by omega
      have hgood : goodDyadicInterval TG δ m j := by
        have hEq : m = D := by omega
        subst hEq
        exact hDgood j hj
      have hsub := goodSubLeaves_of_good (TG := TG) (δ := δ) hs
        (D := D) (m := m) (j := j) hmD hj hgood hpar
      simp [adaptiveLeaves, hsub]
  | succ d ih =>
      intro m j hmd hj hpar
      by_cases hgood : goodDyadicInterval TG δ m j
      · have hsub := goodSubLeaves_of_good (TG := TG) (δ := δ) hs
          (D := D) (m := m) (j := j) (by omega) hj hgood hpar
        simp [adaptiveLeaves, hgood, hsub]
      · have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        have h2j : 2 * j < 2 ^ (m + 1) := by rw [hpow]; omega
        have h2j1 : 2 * j + 1 < 2 ^ (m + 1) := by omega
        have hL := ih (m + 1) (2 * j) (by omega) h2j (Or.inr (by simpa using hgood))
        have hR := ih (m + 1) (2 * j + 1) (by omega) h2j1
          (Or.inr (by
            have hidx : (2 * j + 1) / 2 = j := by omega
            simpa [hidx] using hgood))
        have hchild := goodSubLeaves_child_union (TG := TG) (δ := δ) hs
          (D := D) (m := m) (j := j) (by omega) hj hgood
        rw [adaptiveLeaves, if_neg hgood, List.toFinset_append, hL, hR, hchild]

lemma dyadInterval_Ioo_nonempty {s : ℝ} (hs : 0 < s) (m j : ℕ) :
    (Ioo (dyadicLeft s m j) (dyadicRight s m j)).Nonempty := by
  have hpos : 0 < dyadicRight s m j - dyadicLeft s m j := by
    rw [dyadic_length]
    positivity
  have hlt : dyadicLeft s m j < dyadicRight s m j := by linarith
  exact ⟨(dyadicLeft s m j + dyadicRight s m j) / 2, by constructor <;> linarith⟩

lemma goodSubLeaves_children_disjoint {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) (D m j : ℕ) :
    Disjoint (goodSubLeaves TG δ D (m + 1) (2 * j))
      (goodSubLeaves TG δ D (m + 1) (2 * j + 1)) := by
  rw [Finset.disjoint_left]
  intro q hqL hqR
  rw [goodSubLeaves, Finset.mem_filter] at hqL hqR
  rcases hqL with ⟨hqleaf, hqsubL⟩
  rcases hqR with ⟨_, hqsubR⟩
  rw [goodDyadicLeaves, Finset.mem_filter] at hqleaf
  have hqnode := hqleaf.1
  rw [mem_dyadicNodes] at hqnode
  have hqj := hqnode.2
  rcases dyadInterval_Ioo_nonempty (s := TG.t₁) hs q.1 q.2 with ⟨x, hx⟩
  have hxL : x ∈ Ioo (dyadicLeft TG.t₁ (m + 1) (2 * j))
      (dyadicRight TG.t₁ (m + 1) (2 * j)) := by
    have hIoo := Ioo_subset_Ioo_of_Icc_subset (dyadicLeft_le_right hs.le q.1 q.2)
      (by simpa only [dyadInterval_eq_Icc_dyadic] using hqsubL)
    exact hIoo hx
  have hxR : x ∈ Ioo (dyadicLeft TG.t₁ (m + 1) (2 * j + 1))
      (dyadicRight TG.t₁ (m + 1) (2 * j + 1)) := by
    have hIoo := Ioo_subset_Ioo_of_Icc_subset (dyadicLeft_le_right hs.le q.1 q.2)
      (by simpa only [dyadInterval_eq_Icc_dyadic] using hqsubR)
    exact hIoo hx
  have hdisj := dyadInterval_disjoint_of_ne (s := TG.t₁) hs (m := m + 1)
    (j := 2 * j) (j' := 2 * j + 1) (by omega)
  exact (Set.disjoint_left.mp hdisj hxL) hxR

lemma adaptiveLeaves_nodup {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) :
    ∀ d m j, m + d = D → j < 2 ^ m →
      (m = 0 ∨ ¬ goodDyadicInterval TG δ (m - 1) (j / 2)) →
      (adaptiveLeaves TG δ d m j).Nodup := by
  intro d
  induction d with
  | zero => intro m j hmd hj hpar; simp [adaptiveLeaves]
  | succ d ih =>
      intro m j hmd hj hpar
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, hgood]
      · rw [adaptiveLeaves, if_neg hgood]
        have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        have h2j : 2 * j < 2 ^ (m + 1) := by rw [hpow]; omega
        have h2j1 : 2 * j + 1 < 2 ^ (m + 1) := by omega
        have hparL : m + 1 = 0 ∨
            ¬ goodDyadicInterval TG δ (m + 1 - 1) ((2 * j) / 2) :=
          Or.inr (by simpa using hgood)
        have hparR : m + 1 = 0 ∨
            ¬ goodDyadicInterval TG δ (m + 1 - 1) ((2 * j + 1) / 2) :=
          Or.inr (by
            have hidx : (2 * j + 1) / 2 = j := by omega
            simpa [hidx] using hgood)
        have hL := ih (m + 1) (2 * j) (by omega) h2j hparL
        have hR := ih (m + 1) (2 * j + 1) (by omega) h2j1 hparR
        have hdisj : Disjoint (adaptiveLeaves TG δ d (m + 1) (2 * j)).toFinset
            (adaptiveLeaves TG δ d (m + 1) (2 * j + 1)).toFinset := by
          rw [adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
              (D := D) hDgood d (m + 1) (2 * j) (by omega) h2j hparL,
            adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
              (D := D) hDgood d (m + 1) (2 * j + 1) (by omega) h2j1 hparR]
          exact goodSubLeaves_children_disjoint TG hs D m j
        rw [List.nodup_append]
        refine ⟨hL, hR, ?_⟩
        intro a ha b hb hab
        subst hab
        have ha' : a ∈ (adaptiveLeaves TG δ d (m + 1) (2 * j)).toFinset :=
          List.mem_toFinset.mpr ha
        have hb' : a ∈ (adaptiveLeaves TG δ d (m + 1) (2 * j + 1)).toFinset :=
          List.mem_toFinset.mpr hb
        exact (Finset.disjoint_left.mp hdisj ha') hb'

lemma adaptiveLeaves_length_eq_goodDyadicLeaves {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {D : ℕ}
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) :
    (adaptiveLeaves TG δ D 0 0).length = (goodDyadicLeaves TG δ D).card := by
  have hnodup := adaptiveLeaves_nodup (TG := TG) (δ := δ) hs (D := D) hDgood
    D 0 0 (by omega) (by norm_num) (Or.inl rfl)
  have hset := adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
    (D := D) hDgood D 0 0 (by omega) (by norm_num) (Or.inl rfl)
  have hset' : (adaptiveLeaves TG δ D 0 0).toFinset = goodDyadicLeaves TG δ D := by
    rw [hset, goodSubLeaves_root TG hs D]
  have hcard := List.toFinset_card_of_nodup hnodup
  rw [hset'] at hcard
  exact hcard.symm

lemma adaptiveLeaves_level_ge {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, ∀ p ∈ adaptiveLeaves TG δ d m j, m ≤ p.1 := by
  intro d
  induction d with
  | zero =>
      intro m j p hp
      simp [adaptiveLeaves] at hp
      subst hp
      omega
  | succ d ih =>
      intro m j p hp
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, hgood] at hp
        subst hp
        omega
      · rw [adaptiveLeaves, if_neg hgood] at hp
        rcases List.mem_append.mp hp with hp | hp
        · have hge := ih (m + 1) (2 * j) p hp
          omega
        · have hge := ih (m + 1) (2 * j + 1) p hp
          omega

lemma adaptiveTree_depths {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, (adaptiveTree TG δ d m j).depths =
      (adaptiveLeaves TG δ d m j).map (fun p : ℕ × ℕ => p.1 - m) := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveTree, adaptiveLeaves, DyadicTree.depths]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveTree, adaptiveLeaves, hgood, DyadicTree.depths]
      · rw [adaptiveTree, if_neg hgood, adaptiveLeaves, if_neg hgood]
        simp only [DyadicTree.depths]
        let L := adaptiveLeaves TG δ d (m + 1) (2 * j)
        let R := adaptiveLeaves TG δ d (m + 1) (2 * j + 1)
        have hmapL : (L.map (fun p : ℕ × ℕ => p.1 - (m + 1))).map (· + 1) =
            L.map (fun p : ℕ × ℕ => p.1 - m) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro p hp
          simp only [Function.comp_apply]
          have hge := adaptiveLeaves_level_ge (TG := TG) (δ := δ) d (m + 1) (2 * j) p hp
          omega
        have hmapR : (R.map (fun p : ℕ × ℕ => p.1 - (m + 1))).map (· + 1) =
            R.map (fun p : ℕ × ℕ => p.1 - m) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro p hp
          simp only [Function.comp_apply]
          have hge := adaptiveLeaves_level_ge (TG := TG) (δ := δ) d
            (m + 1) (2 * j + 1) p hp
          omega
        rw [ih (m + 1) (2 * j), ih (m + 1) (2 * j + 1)]
        dsimp [L, R] at hmapL hmapR
        rw [hmapL, hmapR, List.map_append]

lemma list_headD_append_of_ne_nil {α : Type*} (l1 l2 : List α) (h : l1 ≠ []) (d : α) :
    (l1 ++ l2).headD d = l1.headD d := by
  rcases List.exists_cons_of_ne_nil h with ⟨a, t, rfl⟩
  simp

lemma list_getLastD_defaults_eq {α : Type*} (l : List α) (h : l ≠ []) (d d' : α) :
    l.getLastD d = l.getLastD d' := by
  rcases List.exists_cons_of_ne_nil h with ⟨a, t, rfl⟩
  rw [List.getLastD_cons, List.getLastD_cons]

lemma list_getLastD_append_of_ne_nil {α : Type*} (l1 l2 : List α) (h : l2 ≠ []) (d : α) :
    (l1 ++ l2).getLastD d = l2.getLastD d := by
  induction l1 generalizing d with
  | nil => simp
  | cons a t ih =>
      rw [List.cons_append]
      simp only [List.getLastD_cons]
      rw [ih (d := a)]
      exact list_getLastD_defaults_eq l2 h a d

lemma dyadicLeft_left_child (s : ℝ) (m j : ℕ) :
    dyadicLeft s (m + 1) (2 * j) = dyadicLeft s m j := by
  unfold dyadicLeft
  rw [pow_succ]
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hpow]
  push_cast
  ring

lemma dyadicRight_right_child (s : ℝ) (m j : ℕ) :
    dyadicRight s (m + 1) (2 * j + 1) = dyadicRight s m j := by
  unfold dyadicRight
  rw [pow_succ]
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hpow]
  push_cast
  ring

noncomputable def adaptiveFirstLeaf {k : ℕ} (TG : TestGroup k) (δ : ℝ) (d m j : ℕ) :
    ℕ × ℕ :=
  (adaptiveLeaves TG δ d m j).headD (0, 0)

noncomputable def adaptiveLastLeaf {k : ℕ} (TG : TestGroup k) (δ : ℝ) (d m j : ℕ) :
    ℕ × ℕ :=
  (adaptiveLeaves TG δ d m j).getLastD (0, 0)

lemma adaptiveFirstLeaf_left {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, dyadicLeft TG.t₁ (adaptiveFirstLeaf TG δ d m j).1
      (adaptiveFirstLeaf TG δ d m j).2 = dyadicLeft TG.t₁ m j := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveFirstLeaf, adaptiveLeaves]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveFirstLeaf, adaptiveLeaves, hgood]
      · simp only [adaptiveFirstLeaf]
        rw [adaptiveLeaves, if_neg hgood]
        rw [list_headD_append_of_ne_nil _ _ (adaptiveLeaves_ne_nil TG δ d (m + 1) (2 * j)) (0, 0)]
        have hfirst := ih (m + 1) (2 * j)
        simp only [adaptiveFirstLeaf] at hfirst
        rw [hfirst, dyadicLeft_left_child]

lemma adaptiveLastLeaf_right {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, dyadicRight TG.t₁ (adaptiveLastLeaf TG δ d m j).1
      (adaptiveLastLeaf TG δ d m j).2 = dyadicRight TG.t₁ m j := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveLastLeaf, adaptiveLeaves]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLastLeaf, adaptiveLeaves, hgood]
      · simp only [adaptiveLastLeaf]
        rw [adaptiveLeaves, if_neg hgood]
        rw [list_getLastD_append_of_ne_nil _ _
          (adaptiveLeaves_ne_nil TG δ d (m + 1) (2 * j + 1)) (0, 0)]
        have hlast := ih (m + 1) (2 * j + 1)
        simp only [adaptiveLastLeaf] at hlast
        rw [hlast, dyadicRight_right_child]

lemma adaptiveLeaves_last?_eq {k : ℕ} (TG : TestGroup k) (δ : ℝ) (d m j : ℕ) :
    (adaptiveLeaves TG δ d m j).getLast? = some (adaptiveLastLeaf TG δ d m j) := by
  have h := adaptiveLeaves_ne_nil TG δ d m j
  simp [adaptiveLastLeaf, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]

lemma adaptiveLeaves_head?_eq {k : ℕ} (TG : TestGroup k) (δ : ℝ) (d m j : ℕ) :
    (adaptiveLeaves TG δ d m j).head? = some (adaptiveFirstLeaf TG δ d m j) := by
  have h := adaptiveLeaves_ne_nil TG δ d m j
  simp [adaptiveFirstLeaf, List.headD_eq_head?, List.head?_eq_some_head h]

lemma adaptiveLeaves_chain {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, List.IsChain
      (fun p q : ℕ × ℕ =>
        dyadicRight TG.t₁ p.1 p.2 = dyadicLeft TG.t₁ q.1 q.2)
      (adaptiveLeaves TG δ d m j) := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveLeaves]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, hgood]
      · rw [adaptiveLeaves, if_neg hgood]
        apply List.IsChain.append
        · exact ih (m + 1) (2 * j)
        · exact ih (m + 1) (2 * j + 1)
        · intro x hx y hy
          rw [adaptiveLeaves_last?_eq] at hx
          rw [adaptiveLeaves_head?_eq] at hy
          simp at hx hy
          subst hx
          subst hy
          rw [adaptiveLastLeaf_right, adaptiveFirstLeaf_left]
          unfold dyadicRight dyadicLeft
          push_cast
          ring

lemma adaptiveLeaves_eq_leafPositions {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, adaptiveLeaves TG δ d m j =
      DyadicTree.leafPositions (adaptiveTree TG δ d m j) m j := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveLeaves, adaptiveTree, DyadicTree.leafPositions]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, adaptiveTree, hgood, DyadicTree.leafPositions]
      · simp [adaptiveLeaves, adaptiveTree, hgood, DyadicTree.leafPositions, ih]

lemma adaptiveTree_leaves_eq_adaptiveLeaves_length {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    (D : ℕ) :
    (adaptiveTree TG δ D 0 0).leaves = (adaptiveLeaves TG δ D 0 0).length := by
  have h := congrArg List.length (adaptiveTree_depths (TG := TG) (δ := δ) D 0 0)
  simpa [DyadicTree.length_depths, List.length_map] using h

lemma adaptiveLeaves_mem_good {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j)
    {p : ℕ × ℕ} (hp : p ∈ adaptiveLeaves TG δ D 0 0) :
    goodDyadicInterval TG δ p.1 p.2 := by
  have hset := adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
    (D := D) hDgood D 0 0 (by omega) (by norm_num) (Or.inl rfl)
  have hp' : p ∈ (adaptiveLeaves TG δ D 0 0).toFinset := List.mem_toFinset.mpr hp
  rw [hset, goodSubLeaves_root TG hs D] at hp'
  rw [goodDyadicLeaves, Finset.mem_filter] at hp'
  exact hp'.2.1

lemma adaptiveLeaves_mem_dyadicNodes {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j)
    {p : ℕ × ℕ} (hp : p ∈ adaptiveLeaves TG δ D 0 0) :
    p ∈ dyadicNodes D := by
  have hset := adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
    (D := D) hDgood D 0 0 (by omega) (by norm_num) (Or.inl rfl)
  have hp' : p ∈ (adaptiveLeaves TG δ D 0 0).toFinset := List.mem_toFinset.mpr hp
  rw [hset, goodSubLeaves_root TG hs D] at hp'
  rw [goodDyadicLeaves, Finset.mem_filter] at hp'
  exact hp'.1

namespace PrefixCounting


variable {Token : Type} [DecidableEq Token]

def extend {i : ℕ} (p : Fin i → Token) (t : Token) : Fin (i + 1) → Token :=
  Fin.snoc p t

noncomputable def prefSet (next : ∀ i, (Fin i → Token) → Finset Token) :
    (i : ℕ) → Finset (Fin i → Token)
  | 0 => {fun j : Fin 0 => j.elim0}
  | i + 1 => (prefSet next i).biUnion
      (fun p => (next i p).image (fun t => extend p t))

lemma prefSet_card_le (next : ∀ i, (Fin i → Token) → Finset Token) (B : ℕ → ℕ)
    (hnext : ∀ i p, (next i p).card ≤ B i) :
    ∀ i, (prefSet next i).card ≤ ∏ j ∈ Finset.range i, B j := by
  intro i
  induction i with
  | zero => simp [prefSet]
  | succ i ih =>
      have h1 : (prefSet next (i + 1)).card ≤
          ∑ p ∈ prefSet next i, ((next i p).image (fun t => extend p t)).card := by
        rw [prefSet]
        exact Finset.card_biUnion_le
      have h2 : ∀ p ∈ prefSet next i,
          ((next i p).image (fun t => extend p t)).card ≤ B i := by
        intro p hp
        exact (Finset.card_image_le).trans (hnext i p)
      have h3 : (prefSet next (i + 1)).card ≤
          ∑ p ∈ prefSet next i, B i :=
        h1.trans (Finset.sum_le_sum h2)
      have h4 : (∑ p ∈ prefSet next i, B i) = (prefSet next i).card * B i := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.prod_range_succ]
      have h5 : (prefSet next (i + 1)).card ≤ (prefSet next i).card * B i := by
        rwa [h4] at h3
      exact h5.trans (Nat.mul_le_mul_right (B i) ih)

variable {X : Type} {K : ℕ}

noncomputable def prefixOf (tok : X → Fin K → Token) (x : X) (i : ℕ) (hi : i ≤ K) :
    Fin i → Token :=
  fun j => tok x ⟨j.1, lt_of_lt_of_le j.2 hi⟩

lemma prefixOf_proof_irrel (tok : X → Fin K → Token) (x : X) (i : ℕ) (h1 h2 : i ≤ K) :
    prefixOf tok x i h1 = prefixOf tok x i h2 := by
  funext j
  exact congrArg (tok x) (Fin.ext rfl)

lemma prefixOf_succ (tok : X → Fin K → Token) (x : X) (i : ℕ) (hi : i + 1 ≤ K) :
    prefixOf tok x (i + 1) hi =
      extend (prefixOf tok x i (by omega)) (tok x ⟨i, by omega⟩) := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [prefixOf, extend]
  · intro j
    simp [prefixOf, extend]

lemma mem_prefSet_of_realized (tok : X → Fin K → Token)
    (next : ∀ i, (Fin i → Token) → Finset Token)
    (hcover : ∀ (i : ℕ) (hi : i < K) (p : Fin i → Token) (x : X),
      prefixOf tok x i (le_of_lt hi) = p → tok x ⟨i, hi⟩ ∈ next i p) :
    ∀ (i : ℕ) (hi : i ≤ K) (x : X),
      prefixOf tok x i hi ∈ prefSet next i := by
  intro i
  induction i with
  | zero =>
      intro hi x
      simp only [prefSet, Finset.mem_singleton]
      funext j
      exact Fin.elim0 j
  | succ i ih =>
      intro hi x
      have hi' : i ≤ K := by omega
      have hprefix := ih hi' x
      have hcover' := hcover i (by omega) (prefixOf tok x i hi') x
        (by
          rw [prefixOf_proof_irrel tok x i (le_of_lt (by omega)) hi'])
      simp only [prefSet]
      rw [Finset.mem_biUnion]
      refine ⟨prefixOf tok x i hi', hprefix, ?_⟩
      rw [Finset.mem_image]
      refine ⟨tok x ⟨i, by omega⟩, ?_, ?_⟩
      · -- hcover' membership
        exact hcover'
      · -- extend equality
        rw [prefixOf_succ tok x i hi]

lemma prefixOf_self {X Token : Type} [DecidableEq Token] {K : ℕ}
    (tok : X → Fin K → Token) (x : X) :
    prefixOf tok x K le_rfl = tok x := by
  funext i
  simp [prefixOf]

end PrefixCounting

lemma adaptiveLeaves_eq_leafPositions_of_tree {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T) :
    adaptiveLeaves TG δ D 0 0 = DyadicTree.leafPositions T 0 0 := by
  rw [adaptiveLeaves_eq_leafPositions TG δ D 0 0, hTree]

lemma leafAt_mem_adaptiveLeaves {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (i : Fin T.leaves) :
    DyadicTree.leafAt T i ∈ adaptiveLeaves TG δ D 0 0 := by
  rw [adaptiveLeaves_eq_leafPositions_of_tree TG δ hTree]
  simpa [DyadicTree.leafAt] using
    List.get_mem (DyadicTree.leafPositions T 0 0)
      ⟨i.1, by rw [DyadicTree.leafPositions_length]; exact i.2⟩

lemma leafAt_good {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) (i : Fin T.leaves) :
    goodDyadicInterval TG δ (DyadicTree.leafAt T i).1 (DyadicTree.leafAt T i).2 :=
  adaptiveLeaves_mem_good TG hs hDgood (leafAt_mem_adaptiveLeaves TG δ hTree i)

lemma leafAt_mem_dyadicNodes {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) (i : Fin T.leaves) :
    DyadicTree.leafAt T i ∈ dyadicNodes D :=
  adaptiveLeaves_mem_dyadicNodes TG hs hDgood (leafAt_mem_adaptiveLeaves TG δ hTree i)

lemma leafAt_adjacent {k : ℕ} (TG : TestGroup k) (δ : ℝ) {D : ℕ} {T : DyadicTree}
    (hTree : adaptiveTree TG δ D 0 0 = T) {j : ℕ} (hj : j + 1 < T.leaves) :
    dyadicRight TG.t₁ (DyadicTree.leafAt T ⟨j, by omega⟩).1
        (DyadicTree.leafAt T ⟨j, by omega⟩).2 =
      dyadicLeft TG.t₁ (DyadicTree.leafAt T ⟨j + 1, hj⟩).1
        (DyadicTree.leafAt T ⟨j + 1, hj⟩).2 := by
  have hchain : List.IsChain
      (fun p q : ℕ × ℕ => dyadicRight TG.t₁ p.1 p.2 = dyadicLeft TG.t₁ q.1 q.2)
      (DyadicTree.leafPositions T 0 0) := by
    rw [← adaptiveLeaves_eq_leafPositions_of_tree TG δ hTree]
    exact adaptiveLeaves_chain TG δ D 0 0
  have hlen : j + 1 < (DyadicTree.leafPositions T 0 0).length := by
    rw [DyadicTree.leafPositions_length]
    exact hj
  have h := hchain.getElem j hlen
  simpa [DyadicTree.leafAt] using h

lemma leafAt_interval_subset_J {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) (i : Fin T.leaves) :
    dyadInterval TG.t₁ (DyadicTree.leafAt T i).1 (DyadicTree.leafAt T i).2 ⊆ TG.J := by
  have hnode := leafAt_mem_dyadicNodes TG hs hTree hDgood i
  exact dyadInterval_subset_J TG hs (mem_dyadicNodes.mp hnode).2

def consecutiveProd : List ℕ → (ℕ → ℕ → ℝ) → ℝ
  | [], _ => 1
  | [_], _ => 1
  | a :: b :: t, F => F a b * consecutiveProd (b :: t) F

lemma consecutiveProd_eq_prod (l : List ℕ) (F : ℕ → ℕ → ℝ) :
    consecutiveProd l F =
      ∏ i ∈ Finset.range (l.length - 1), F (l.getD i 0) (l.getD (i + 1) 0) := by
  induction l with
  | nil => simp [consecutiveProd]
  | cons a t ih =>
      cases t with
      | nil => simp [consecutiveProd]
      | cons b u =>
          rw [show (a :: b :: u).length - 1 = ((b :: u).length - 1) + 1 by
            simp only [List.length_cons]; omega]
          rw [Finset.prod_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          have hprod : (∏ x ∈ Finset.range ((b :: u).length - 1),
              F ((b :: u).getD x 0) (u.getD x 0)) =
              ∏ x ∈ Finset.range ((b :: u).length - 1),
              F ((b :: u).getD x 0) ((b :: u).getD (x + 1) 0) := by
            apply Finset.prod_congr rfl
            intro x hx
            rw [List.getD_cons_succ]
          rw [hprod, ← ih]
          simp [consecutiveProd, mul_comm]

lemma consecutiveProd_eq (l : List ℕ) (C : ℝ) (m : ℕ) :
    consecutiveProd l (fun x y => C * 2 ^ (m * Nat.dist x y)) =
      C ^ (l.length - 1) * 2 ^ (m * DyadicTree.listTV l) := by
  induction l with
  | nil => simp [consecutiveProd, DyadicTree.listTV]
  | cons a t ih =>
      cases t with
      | nil => simp [consecutiveProd, DyadicTree.listTV]
      | cons b u =>
          simp only [consecutiveProd, DyadicTree.listTV]
          rw [ih]
          have hlen : (a :: b :: u).length - 1 = (b :: u).length := by simp
          have hpos : (b :: u).length = ((b :: u).length - 1) + 1 := by simp
          rw [hlen, hpos, pow_succ']
          have hexp : m * (Nat.dist a b + DyadicTree.listTV (b :: u)) =
              m * Nat.dist a b + m * DyadicTree.listTV (b :: u) := by ring
          rw [hexp, pow_add]
          have hexp3 : ((b :: u).length - 1) + 1 - 1 = (b :: u).length - 1 := by omega
          rw [hexp3]
          ring

lemma tree_depths_eq_leafPositions_map {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T) :
    T.depths = (DyadicTree.leafPositions T 0 0).map Prod.fst := by
  rw [← hTree]
  have h := adaptiveTree_depths TG δ D 0 0
  rw [adaptiveLeaves_eq_leafPositions TG δ D 0 0] at h
  exact h

lemma leafAt_fst_eq_depths_getD {k : ℕ} (TG : TestGroup k) (δ : ℝ)
    {D : ℕ} {T : DyadicTree} (hTree : adaptiveTree TG δ D 0 0 = T)
    (i : Fin T.leaves) :
    (DyadicTree.leafAt T i).1 = T.depths.getD i.1 0 := by
  have hdep := tree_depths_eq_leafPositions_map TG δ hTree
  have hlt : i.1 < T.depths.length := by
    rw [DyadicTree.length_depths]
    exact i.2
  rw [hdep]
  have hlt' : i.1 < ((DyadicTree.leafPositions T 0 0).map Prod.fst).length := by
    simpa [List.length_map, DyadicTree.leafPositions_length] using i.2
  rw [List.getD_eq_getElem _ _ hlt']
  rw [List.getElem_map]
  rfl

lemma tree_depths_eq_leafPositions_map_general (T : DyadicTree) :
    T.depths = (DyadicTree.leafPositions T 0 0).map Prod.fst := by
  simpa using (DyadicTree.leafPositions_map_fst_eq T 0 0).symm

lemma leafAt_fst_eq_depths_getD_general (T : DyadicTree) (i : Fin T.leaves) :
    (DyadicTree.leafAt T i).1 = T.depths.getD i.1 0 := by
  have hlt : i.1 < T.depths.length := by
    rw [DyadicTree.length_depths]
    exact i.2
  rw [tree_depths_eq_leafPositions_map_general]
  have hlt' : i.1 < ((DyadicTree.leafPositions T 0 0).map Prod.fst).length := by
    simpa [List.length_map, DyadicTree.leafPositions_length] using i.2
  rw [List.getD_eq_getElem _ _ hlt']
  rw [List.getElem_map]
  rfl

/-! ### Finite grid cells, coordinate norms, and the dyadic scale ratio -/

/-- Coordinate-wise grid cell with mesh `h`. -/
noncomputable def boxCell {ι : Type*} (h : ℝ) (x : ι → ℝ) : ι → ℤ :=
  fun i => Int.floor (x i / h)

lemma abs_sub_lt_of_boxCell_eq {ι : Type*} {h : ℝ} (hh : 0 < h) {x y : ι → ℝ}
    (hcell : boxCell h x = boxCell h y) (i : ι) : |x i - y i| < h := by
  let q : ℤ := Int.floor (x i / h)
  have hqx : Int.floor (x i / h) = q := rfl
  have hqy : Int.floor (y i / h) = q := by
    have := congrFun hcell i
    simpa [boxCell, q] using this.symm
  have hx1 : (q : ℝ) ≤ x i / h := by
    rw [← hqx]
    exact Int.floor_le _
  have hx2 : x i / h < (q : ℝ) + 1 := by
    rw [← hqx]
    exact Int.lt_floor_add_one _
  have hy1 : (q : ℝ) ≤ y i / h := by
    rw [← hqy]
    exact Int.floor_le _
  have hy2 : y i / h < (q : ℝ) + 1 := by
    rw [← hqy]
    exact Int.lt_floor_add_one _
  have hx1' : (q : ℝ) * h ≤ x i := by
    rwa [le_div_iff₀ hh] at hx1
  have hx2' : x i < ((q : ℝ) + 1) * h := by
    have := (div_lt_iff₀ hh).mp hx2
    nlinarith
  have hy1' : (q : ℝ) * h ≤ y i := by
    rwa [le_div_iff₀ hh] at hy1
  have hy2' : y i < ((q : ℝ) + 1) * h := by
    have := (div_lt_iff₀ hh).mp hy2
    nlinarith
  rw [abs_sub_lt_iff]
  constructor
  · nlinarith
  · nlinarith

lemma exists_boxCell_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h D : ℝ} (hh : 0 < h) (hD : 0 ≤ D) (c : ι → ℝ) :
    ∃ T : Finset (ι → ℤ),
      T.card ≤ (Nat.floor (2 * D / h) + 3) ^ (Fintype.card ι) ∧
      ∀ x : ι → ℝ, (∀ i, |x i - c i| ≤ D) → boxCell h x ∈ T := by
  let lo : ι → ℤ := fun i => Int.floor ((c i - D) / h)
  let hi : ι → ℤ := fun i => Int.floor ((c i + D) / h)
  let T : Finset (ι → ℤ) := Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
  refine ⟨T, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    have hcard : ∀ i, (Finset.Icc (lo i) (hi i)).card ≤ Nat.floor (2 * D / h) + 3 := by
      intro i
      rw [Int.card_Icc]
      have hhi_le : (hi i : ℝ) ≤ (c i + D) / h := Int.floor_le _
      have hlo_lt : (c i - D) / h < (lo i : ℝ) + 1 := Int.lt_floor_add_one _
      have hreal : ((hi i - lo i + 1 : ℤ) : ℝ) ≤ 2 * D / h + 2 := by
        push_cast
        have h1 : (lo i : ℝ) > (c i - D) / h - 1 := by linarith
        have h2 : (hi i : ℝ) ≤ (c i + D) / h := hhi_le
        have h3 : (c i + D) / h - ((c i - D) / h) = 2 * D / h := by
          field_simp [ne_of_gt hh]
          ring
        linarith
      have hfloor : (hi i - lo i + 1 : ℤ) ≤ Int.floor (2 * D / h + 2) := by
        exact (Int.le_floor).mpr hreal
      have hfloor_eq : Int.floor (2 * D / h + 2) =
          (Nat.floor (2 * D / h) + 2 : ℕ) := by
        have hnn : 0 ≤ Int.floor (2 * D / h) :=
          Int.floor_nonneg.mpr (div_nonneg (by positivity) hh.le)
        have hcast : Int.floor (2 * D / h) = (Nat.floor (2 * D / h) : ℤ) := by
          rw [← Int.toNat_of_nonneg hnn, Int.floor_toNat]
        have harg : 2 * D / h + 2 = 2 * D / h + ((2 : ℤ) : ℝ) := by norm_num
        rw [harg, Int.floor_add_intCast, hcast]
        push_cast
        ring
      have hnat : (hi i - lo i + 1).toNat ≤ Nat.floor (2 * D / h) + 2 := by
        rw [Int.toNat_le]
        rw [hfloor_eq] at hfloor
        exact hfloor
      omega
    simpa [Finset.card_univ] using Finset.prod_le_pow_card Finset.univ
      (fun i => (Finset.Icc (lo i) (hi i)).card) (Nat.floor (2 * D / h) + 3)
      (fun i _ => hcard i)
  · intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    constructor
    · refine Int.floor_le_floor ?_
      rw [div_le_div_iff_of_pos_right hh]
      have h := (abs_le.mp (hx i)).1
      linarith
    · refine Int.floor_le_floor ?_
      rw [div_le_div_iff_of_pos_right hh]
      have h := (abs_le.mp (hx i)).2
      linarith


lemma norm_le_sum_coords (v : R3) :
    ‖v‖ ≤ ∑ m : Fin 3, |(EuclideanSpace.proj m) v| := by
  have hproj : ∀ m : Fin 3, EuclideanSpace.proj m v = v.ofLp m := by
    intro m; simp [EuclideanSpace.proj]
  have h1 : (∑ m : Fin 3, |v.ofLp m| ^ 2) ≤ (∑ m : Fin 3, |v.ofLp m|) ^ 2 := by
    refine Finset.sum_sq_le_sq_sum_of_nonneg ?_
    intro m _; exact abs_nonneg _
  have h2 : (∑ m : Fin 3, ‖v.ofLp m‖ ^ 2) = (∑ m : Fin 3, |v.ofLp m| ^ 2) := by
    simp only [Real.norm_eq_abs]
  have hsum_nn : 0 ≤ ∑ m : Fin 3, |v.ofLp m| :=
    Finset.sum_nonneg (fun m _ => abs_nonneg (v.ofLp m))
  have hsqrt : Real.sqrt (∑ m : Fin 3, ‖v.ofLp m‖ ^ 2) ≤ ∑ m : Fin 3, |v.ofLp m| := by
    rw [h2]
    calc Real.sqrt (∑ m : Fin 3, |v.ofLp m| ^ 2)
        ≤ Real.sqrt ((∑ m : Fin 3, |v.ofLp m|) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ∑ m : Fin 3, |v.ofLp m| := Real.sqrt_sq hsum_nn
  rw [EuclideanSpace.norm_eq]
  simpa [hproj] using hsqrt

lemma norm_le_three_mul_of_coord_lt {v : R3} {h : ℝ}
    (hcoord : ∀ m : Fin 3, |(EuclideanSpace.proj m) v| < h) : ‖v‖ ≤ 3 * h := by
  calc ‖v‖ ≤ ∑ m : Fin 3, |(EuclideanSpace.proj m) v| := norm_le_sum_coords v
    _ ≤ ∑ _m : Fin 3, h := Finset.sum_le_sum (fun m _ => (hcoord m).le)
    _ = 3 * h := by simp [Finset.sum_const]

lemma abs_coord_le_norm (v : R3) (m : Fin 3) :
    |(EuclideanSpace.proj m) v| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le (p := (2 : ENNReal)) v m
  simpa [EuclideanSpace.proj, Real.norm_eq_abs] using h

noncomputable def posGrid {k : ℕ} (h : ℝ) (x : Fin k → R3) :
    (Fin k × Fin 3) → ℤ :=
  boxCell h (fun q : Fin k × Fin 3 => (EuclideanSpace.proj q.2) (x q.1))

noncomputable def velGrid {k : ℕ} (h : ℝ) (u : Fin k → R3) :
    (Fin k × Fin 3) → ℤ :=
  boxCell h (fun q : Fin k × Fin 3 => (EuclideanSpace.proj q.2) (u q.1))

lemma norm_sub_le_of_posGrid_eq {k : ℕ} {h : ℝ} (hh : 0 < h) {x y : Fin k → R3}
    (hcell : posGrid h x = posGrid h y) (i : Fin k) :
    ‖x i - y i‖ ≤ 3 * h := by
  have hval : boxCell h (fun q : Fin k × Fin 3 => (EuclideanSpace.proj q.2) (x q.1)) =
      boxCell h (fun q : Fin k × Fin 3 => (EuclideanSpace.proj q.2) (y q.1)) := by
    simpa [posGrid] using hcell
  have hcoord : ∀ m : Fin 3, |(EuclideanSpace.proj m) (x i - y i)| < h := by
    intro m
    have h1 := abs_sub_lt_of_boxCell_eq (h := h) hh hval (i, m)
    simpa [map_sub] using h1
  exact norm_le_three_mul_of_coord_lt hcoord

lemma norm_sub_le_of_velGrid_eq {k : ℕ} {h : ℝ} (hh : 0 < h) {u v : Fin k → R3}
    (hcell : velGrid h u = velGrid h v) (i : Fin k) :
    ‖u i - v i‖ ≤ 3 * h := by
  have hval : boxCell h (fun q : Fin k × Fin 3 => (EuclideanSpace.proj q.2) (u q.1)) =
      boxCell h (fun q : Fin k × Fin 3 => (EuclideanSpace.proj q.2) (v q.1)) := by
    simpa [velGrid] using hcell
  have hcoord : ∀ m : Fin 3, |(EuclideanSpace.proj m) (u i - v i)| < h := by
    intro m
    have h1 := abs_sub_lt_of_boxCell_eq (h := h) hh hval (i, m)
    simpa [map_sub] using h1
  exact norm_le_three_mul_of_coord_lt hcoord

lemma scale_ratio_le_pow_dist {s N : ℝ} (hs : 0 < s) (hN : 0 < N) (m m' : ℕ) :
    max (s / (2 : ℝ) ^ m) N⁻¹ / max (s / (2 : ℝ) ^ m') N⁻¹ ≤
      (2 : ℝ) ^ Nat.dist m m' := by
  have hNinv_pos : 0 < N⁻¹ := inv_pos.mpr hN
  have ha_pos : ∀ k : ℕ, 0 < max (s / (2 : ℝ) ^ k) N⁻¹ := by
    intro k
    exact lt_of_lt_of_le hNinv_pos (le_max_right _ _)
  by_cases hmm : m ≤ m'
  · have hdist : Nat.dist m m' = m' - m := Nat.dist_eq_sub_of_le hmm
    rw [hdist]
    have hp1 : 0 < (2 : ℝ) ^ m := by positivity
    have hp2 : 0 < (2 : ℝ) ^ m' := by positivity
    by_cases hcap : s / (2 : ℝ) ^ m' ≤ N⁻¹
    · have ham' : max (s / (2 : ℝ) ^ m') N⁻¹ = N⁻¹ := max_eq_right hcap
      rw [ham']
      by_cases hcapm : s / (2 : ℝ) ^ m ≤ N⁻¹
      · rw [max_eq_right hcapm]
        rw [div_self (ne_of_gt hNinv_pos)]
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (m' - m) := by
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        exact hpow
      · push Not at hcapm
        rw [max_eq_left hcapm.le]
        -- ratio = (s / 2^m) / N^{-1} = s * N / 2^m
        have hbound : s / (2 : ℝ) ^ m / N⁻¹ ≤ (2 : ℝ) ^ (m' - m) := by
          rw [div_inv_eq_mul]
          -- s / 2^m * N ≤ 2^(m'-m)
          have hNs : s * N ≤ (2 : ℝ) ^ m' := by
            have h1 := (div_le_iff₀ hp2).mp hcap
            -- h1 : s ≤ N⁻¹ * 2^m'
            have h2 := mul_le_mul_of_nonneg_left h1 hN.le
            field_simp [ne_of_gt hN] at h2
            linarith
          have hpow : (2 : ℝ) ^ m' = (2 : ℝ) ^ m * (2 : ℝ) ^ (m' - m) := by
            rw [← pow_add, Nat.add_sub_of_le hmm]
          rw [hpow] at hNs
          have hdiv : s / (2 : ℝ) ^ m * N ≤ (2 : ℝ) ^ (m' - m) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hp1]
            nlinarith
          exact hdiv
        exact hbound
    · push Not at hcap
      have ham' : max (s / (2 : ℝ) ^ m') N⁻¹ = s / (2 : ℝ) ^ m' := max_eq_left hcap.le
      have hcapm : N⁻¹ ≤ s / (2 : ℝ) ^ m := by
        have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hmm
        have hdiv : s / (2 : ℝ) ^ m' ≤ s / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_left hs.le hp1 h2
        exact hcap.le.trans hdiv
      have ham : max (s / (2 : ℝ) ^ m) N⁻¹ = s / (2 : ℝ) ^ m := max_eq_left hcapm
      rw [ham, ham']
      have hratio1 : s / (2 : ℝ) ^ m / (s / (2 : ℝ) ^ m') =
          (2 : ℝ) ^ m' / (2 : ℝ) ^ m := by
        field_simp [ne_of_gt hs, ne_of_gt hp1, ne_of_gt hp2]
      have hratio : (2 : ℝ) ^ m' / (2 : ℝ) ^ m = (2 : ℝ) ^ (m' - m) := by
        rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hmm]
      rw [hratio1, hratio]
  · push Not at hmm
    have hle : m' ≤ m := le_of_lt hmm
    have hratio_le_one : max (s / (2 : ℝ) ^ m) N⁻¹ / max (s / (2 : ℝ) ^ m') N⁻¹ ≤ 1 := by
      have h2 : (2 : ℝ) ^ m' ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hle
      have hdiv : s / (2 : ℝ) ^ m ≤ s / (2 : ℝ) ^ m' :=
        div_le_div_of_nonneg_left hs.le (by positivity) h2
      have hmaxle : max (s / (2 : ℝ) ^ m) N⁻¹ ≤ max (s / (2 : ℝ) ^ m') N⁻¹ := max_le_max hdiv le_rfl
      rwa [div_le_one (ha_pos m')]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.dist m m' := by
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact hratio_le_one.trans hpow


noncomputable def posCoord {k : ℕ} (x : Fin k → R3) (q : Fin k × Fin 3) : ℝ :=
  (EuclideanSpace.proj q.2) (x q.1)

noncomputable def velCoord {k : ℕ} (u : Fin k → R3) (q : Fin k × Fin 3) : ℝ :=
  (EuclideanSpace.proj q.2) (u q.1)

lemma posCoord_sub_le_norm {k : ℕ} (x y : Fin k → R3) (q : Fin k × Fin 3) :
    |posCoord x q - posCoord y q| ≤ ‖x q.1 - y q.1‖ := by
  have h := abs_coord_le_norm (x q.1 - y q.1) q.2
  simpa [posCoord, map_sub] using h

lemma velCoord_sub_le_norm {k : ℕ} (u v : Fin k → R3) (q : Fin k × Fin 3) :
    |velCoord u q - velCoord v q| ≤ ‖u q.1 - v q.1‖ := by
  have h := abs_coord_le_norm (u q.1 - v q.1) q.2
  simpa [velCoord, map_sub] using h

noncomputable def posCover {k : ℕ} (h D : ℝ) (hh : 0 < h) (hD : 0 ≤ D)
    (x0 : Fin k → R3) : Finset ((Fin k × Fin 3) → ℤ) :=
  Classical.choose (exists_boxCell_finset (ι := Fin k × Fin 3) hh hD (posCoord x0))

noncomputable def velCover {k : ℕ} (h D : ℝ) (hh : 0 < h) (hD : 0 ≤ D)
    (u0 : Fin k → R3) : Finset ((Fin k × Fin 3) → ℤ) :=
  Classical.choose (exists_boxCell_finset (ι := Fin k × Fin 3) hh hD (velCoord u0))

lemma posCover_card_le {k : ℕ} {h D : ℝ} (hh : 0 < h) (hD : 0 ≤ D)
    (x0 : Fin k → R3) :
    (posCover h D hh hD x0).card ≤
      (Nat.floor (2 * D / h) + 3) ^ (Fintype.card (Fin k × Fin 3)) := by
  exact (Classical.choose_spec (exists_boxCell_finset (ι := Fin k × Fin 3) hh hD
    (posCoord x0))).1

lemma posCover_mem {k : ℕ} {h D : ℝ} (hh : 0 < h) (hD : 0 ≤ D)
    (x0 x : Fin k → R3) (hclose : ∀ i, ‖x i - x0 i‖ ≤ D) :
    posGrid h x ∈ posCover h D hh hD x0 := by
  have hspec := Classical.choose_spec (exists_boxCell_finset (ι := Fin k × Fin 3) hh hD
    (posCoord x0))
  apply hspec.2
  intro q
  exact (posCoord_sub_le_norm x x0 q).trans (hclose q.1)

lemma velCover_card_le {k : ℕ} {h D : ℝ} (hh : 0 < h) (hD : 0 ≤ D)
    (u0 : Fin k → R3) :
    (velCover h D hh hD u0).card ≤
      (Nat.floor (2 * D / h) + 3) ^ (Fintype.card (Fin k × Fin 3)) := by
  exact (Classical.choose_spec (exists_boxCell_finset (ι := Fin k × Fin 3) hh hD
    (velCoord u0))).1

lemma velCover_mem {k : ℕ} {h D : ℝ} (hh : 0 < h) (hD : 0 ≤ D)
    (u0 u : Fin k → R3) (hclose : ∀ i, ‖u i - u0 i‖ ≤ D) :
    velGrid h u ∈ velCover h D hh hD u0 := by
  have hspec := Classical.choose_spec (exists_boxCell_finset (ι := Fin k × Fin 3) hh hD
    (velCoord u0))
  apply hspec.2
  intro q
  exact (velCoord_sub_le_norm u u0 q).trans (hclose q.1)

abbrev StateToken (k : ℕ) :=
  ((Fin k × Fin 3) → ℤ) × ((Fin k × Fin 3) → ℤ)

noncomputable def leafScale (s N : ℝ) (p : ℕ × ℕ) : ℝ :=
  max (dyadicRight s p.1 p.2 - dyadicLeft s p.1 p.2) N⁻¹

lemma leafScale_pos {s N : ℝ} (hs : 0 < s) (hN : 0 < N) (p : ℕ × ℕ) :
    0 < leafScale s N p := by
  unfold leafScale
  have h1 : 0 < s / (2 : ℝ) ^ p.1 := by positivity
  have h2 : dyadicRight s p.1 p.2 - dyadicLeft s p.1 p.2 =
      s / (2 : ℝ) ^ p.1 := dyadic_length s p.1 p.2
  have h3 : 0 < dyadicRight s p.1 p.2 - dyadicLeft s p.1 p.2 := by
    rw [h2]
    positivity
  exact lt_of_lt_of_le h3 (le_max_left _ _)

lemma leafScale_len_le (s N : ℝ) (p : ℕ × ℕ) :
    dyadicRight s p.1 p.2 - dyadicLeft s p.1 p.2 ≤ leafScale s N p :=
  le_max_left _ _

lemma leafScale_Ninv_le (s N : ℝ) (p : ℕ × ℕ) :
    N⁻¹ ≤ leafScale s N p :=
  le_max_right _ _

lemma leafScale_sq_mul_intervalB_le {k : ℕ} (TG : TestGroup k) {δ CB : ℝ}
    (hCB : 0 ≤ CB) (hs : 0 < TG.t₁) (p : ℕ × ℕ)
    (hBbound : intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
        (dyadicRight TG.t₁ p.1 p.2) ≤ CB * TG.N ^ 2)
    (hgood : goodDyadicInterval TG δ p.1 p.2) :
    (leafScale TG.t₁ TG.N p) ^ 2 *
        intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
          (dyadicRight TG.t₁ p.1 p.2) ≤ max 1 CB := by
  let L := dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2
  let B := intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
    (dyadicRight TG.t₁ p.1 p.2)
  have hLδ : L ≤ δ := hgood.1
  have hLB : L ^ 2 * B ≤ 1 := hgood.2
  by_cases h : TG.N⁻¹ ≤ L
  · have ha : leafScale TG.t₁ TG.N p = L := max_eq_left h
    rw [ha]
    calc L ^ 2 * B ≤ 1 := hLB
      _ ≤ max 1 CB := le_max_left _ _
  · have hle : L ≤ TG.N⁻¹ := le_of_not_ge h
    have ha : leafScale TG.t₁ TG.N p = TG.N⁻¹ := max_eq_right hle
    rw [ha]
    have hNne : TG.N ≠ 0 := ne_of_gt TG.hN
    have hmul := mul_le_mul_of_nonneg_left hBbound (sq_nonneg (TG.N⁻¹))
    have hsimp : (TG.N⁻¹) ^ 2 * (CB * TG.N ^ 2) = CB := by
      field_simp [hNne]
    rw [hsimp] at hmul
    exact hmul.trans (le_max_right _ _)

lemma leafScale_le_one {s N δ : ℝ} (hN : 1 ≤ N) (hδ : δ ≤ 1) {p : ℕ × ℕ}
    (hL : dyadicRight s p.1 p.2 - dyadicLeft s p.1 p.2 ≤ δ) :
    leafScale s N p ≤ 1 := by
  unfold leafScale
  exact max_le (hL.trans hδ) (inv_le_one_of_one_le₀ hN)

lemma leafScale_eq (s N : ℝ) (p : ℕ × ℕ) :
    leafScale s N p = max (s / (2 : ℝ) ^ p.1) N⁻¹ := by
  unfold leafScale
  rw [dyadic_length]

lemma leafScale_le_delta {s N δ : ℝ} (hδ1 : N⁻¹ ≤ δ) {p : ℕ × ℕ}
    (hL : dyadicRight s p.1 p.2 - dyadicLeft s p.1 p.2 ≤ δ) :
    leafScale s N p ≤ δ := by
  unfold leafScale
  exact max_le hL hδ1

noncomputable def stateTokenAt {k : ℕ} (TG : TestGroup k) (s N b : ℝ)
    (p : ℕ × ℕ) : StateToken k :=
  let α := dyadicLeft s p.1 p.2
  let a := leafScale s N p
  (posGrid (a * b / 4) (fun i => TG.x i α),
    velGrid (b / 4) (fun i => TG.u i α))

noncomputable def treeToken {k : ℕ} (T : DyadicTree) (s N b : ℝ)
    (TG : TestGroup k) : Fin T.leaves → StateToken k :=
  fun i => stateTokenAt TG s N b (DyadicTree.leafAt T i)

lemma one_le_log_of_three_le {N : ℝ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have hpos : 0 < N := by linarith
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hNexp : Real.exp (Real.log N) = N := Real.exp_log hpos
  have hlt : Real.exp 1 < Real.exp (Real.log N) := by linarith
  exact le_of_lt (Real.exp_lt_exp.mp hlt)

lemma dyadicDepth_le_log_bound {N CB : ℝ} (hN : 3 ≤ N) (hCB : 0 ≤ CB) :
    (dyadicDepth N CB : ℝ) ≤
      ((1 + max 0 (Real.log (1 + Real.sqrt CB))) / Real.log 2 + 1) * Real.log N := by
  let X := 1 + Real.sqrt CB
  have hXpos : 0 < X := by
    dsimp [X]
    have hsqrt : 0 ≤ Real.sqrt CB := Real.sqrt_nonneg CB
    linarith
  have hlogN : 1 ≤ Real.log N := one_le_log_of_three_le hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hNpos : 0 < N := by linarith
  have hNX_ge : (1 : ℝ) ≤ N * X := by
    have hX1 : 1 ≤ X := by
      dsimp [X]
      have hsqrt : 0 ≤ Real.sqrt CB := Real.sqrt_nonneg CB
      linarith
    nlinarith
  have hlogb_nonneg : 0 ≤ Real.logb 2 (N * X) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg hNX_ge) hlog2pos.le
  have hceil : (dyadicDepth N CB : ℝ) < Real.logb 2 (N * X) + 1 := by
    unfold dyadicDepth
    exact Nat.ceil_lt_add_one hlogb_nonneg
  have hlogb_eq : Real.logb 2 (N * X) =
      (Real.log N + Real.log X) / Real.log 2 := by
    rw [Real.logb, Real.log_mul (ne_of_gt hNpos) (ne_of_gt hXpos)]
  have hfrac_le : Real.logb 2 (N * X) ≤
      ((1 + max 0 (Real.log X)) / Real.log 2) * Real.log N := by
    rw [hlogb_eq]
    have hmaxnn : 0 ≤ max 0 (Real.log X) := le_max_left _ _
    have hlogX_le : Real.log X ≤ max 0 (Real.log X) := le_max_right _ _
    have hnum : Real.log N + Real.log X ≤ (1 + max 0 (Real.log X)) * Real.log N := by
      have h1 : max 0 (Real.log X) ≤ max 0 (Real.log X) * Real.log N := by
        nlinarith
      nlinarith
    calc (Real.log N + Real.log X) / Real.log 2
        ≤ (((1 + max 0 (Real.log X)) * Real.log N) / Real.log 2) :=
          div_le_div_of_nonneg_right hnum hlog2pos.le
      _ = ((1 + max 0 (Real.log X)) / Real.log 2) * Real.log N := by ring
  have hcoeff_nn : 0 ≤ (1 + max 0 (Real.log X)) / Real.log 2 := by
    have hmaxnn : 0 ≤ max 0 (Real.log X) := le_max_left _ _
    positivity
  calc (dyadicDepth N CB : ℝ)
      ≤ Real.logb 2 (N * X) + 1 := le_of_lt hceil
    _ ≤ ((1 + max 0 (Real.log X)) / Real.log 2) * Real.log N + 1 := by linarith
    _ ≤ (((1 + max 0 (Real.log X)) / Real.log 2 + 1) * Real.log N) := by
          nlinarith [hlogN, hcoeff_nn]

noncomputable def gridConst (k : ℕ) (Ca L0 : ℝ) : ℝ :=
  16 * leafStabilityConst k Ca L0 + 32

lemma gridConst_pos (k : ℕ) (Ca L0 : ℝ) : 0 < gridConst k Ca L0 := by
  unfold gridConst
  have h := leafStabilityConst_pos k Ca L0
  positivity

noncomputable def initialBound (k : ℕ) (M s N b : ℝ) (T : DyadicTree) : ℕ :=
  (Nat.floor (2 * M /
      (leafScale s N (DyadicTree.leafAt T ⟨0, DyadicTree.leaves_pos T⟩) * b / 4)) + 3) ^ (3 * k) *
    (Nat.floor (2 * M / (b / 4)) + 3) ^ (3 * k)

noncomputable def transitionBound (k : ℕ) (s N b Ca L0 : ℝ) (T : DyadicTree)
    (i : ℕ) (hi0 : 0 < i) (hiK : i < T.leaves) : ℕ :=
  let pprev := DyadicTree.leafAt T ⟨i - 1, by omega⟩
  let pcur := DyadicTree.leafAt T ⟨i, hiK⟩
  let Cs := leafStabilityConst k Ca L0
  let a_prev := leafScale s N pprev
  let a_cur := leafScale s N pcur
  (Nat.floor (2 * (Cs * a_prev * b) / (a_cur * b / 4)) + 3) ^ (3 * k) *
    (Nat.floor (2 * ((Cs + 2) * b) / (b / 4)) + 3) ^ (3 * k)

noncomputable def treeBound (k : ℕ) (M s N b Ca L0 : ℝ) (T : DyadicTree) : ℕ → ℕ :=
  fun i =>
    if h0 : i = 0 then initialBound k M s N b T
    else if hi : i < T.leaves then
      transitionBound k s N b Ca L0 T i (Nat.pos_of_ne_zero h0) hi
    else 1

lemma transitionBound_proof_irrel (k : ℕ) (s N b Ca L0 : ℝ) (T : DyadicTree)
    (i : ℕ) (hi0 hi0' : 0 < i) (hiK hiK' : i < T.leaves) :
    transitionBound k s N b Ca L0 T i hi0 hiK =
      transitionBound k s N b Ca L0 T i hi0' hiK' := by
  unfold transitionBound
  simp

noncomputable def transConst (k : ℕ) (Ca L0 : ℝ) : ℝ :=
  (2 * gridConst k Ca L0) ^ (6 * k)

lemma one_le_transConst (k : ℕ) (Ca L0 : ℝ) : 1 ≤ transConst k Ca L0 := by
  unfold transConst
  have h : 1 ≤ 2 * gridConst k Ca L0 := by
    have hp : 1 ≤ gridConst k Ca L0 := by
      unfold gridConst
      have hcs := leafStabilityConst_pos k Ca L0
      nlinarith
    nlinarith
  exact one_le_pow₀ h

lemma initialBound_le (k : ℕ) (M s N b : ℝ) (T : DyadicTree)
    (hs : 0 < s) (hNpos : 0 < N) (hN1 : 1 ≤ N) (hbpos : 0 < b)
    (hb_ge : N⁻¹ ≤ b) (hM : 0 ≤ M) :
    (initialBound k M s N b T : ℝ) ≤ (8 * M + 4) ^ (6 * k) * N ^ (9 * k) := by
  let p0 := DyadicTree.leafAt T ⟨0, DyadicTree.leaves_pos T⟩
  let a0 := leafScale s N p0
  have ha0 : 0 < a0 := leafScale_pos hs hNpos p0
  have ha0_ge : N⁻¹ ≤ a0 := leafScale_Ninv_le s N p0
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hfrac1 : 2 * M / (a0 * b / 4) ≤ 8 * M * N ^ 2 := by
    have hden : N⁻¹ * N⁻¹ / 4 ≤ a0 * b / 4 := by
      have hprod : N⁻¹ * N⁻¹ ≤ a0 * b :=
        mul_le_mul ha0_ge hb_ge (le_of_lt (inv_pos.mpr hNpos)) ha0.le
      linarith
    have hposden : 0 < N⁻¹ * N⁻¹ / 4 := by positivity
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * M) hposden hden
    have heq : 2 * M / (N⁻¹ * N⁻¹ / 4) = 8 * M * N ^ 2 := by
      field_simp [hNne]
      ring
    rwa [heq] at h
  have hfrac2 : 2 * M / (b / 4) ≤ 8 * M * N := by
    have hden : N⁻¹ / 4 ≤ b / 4 := by linarith
    have hposden : 0 < N⁻¹ / 4 := by positivity
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * M) hposden hden
    have heq : 2 * M / (N⁻¹ / 4) = 8 * M * N := by
      field_simp [hNne]
      ring
    rwa [heq] at h
  have hf1 : ((Nat.floor (2 * M / (a0 * b / 4)) + 3 : ℕ) : ℝ) ≤
      (8 * M + 4) * N ^ 2 := by
    have hfloor := Nat.floor_le (show 0 ≤ 2 * M / (a0 * b / 4) by positivity)
    have hreal : (Nat.floor (2 * M / (a0 * b / 4)) : ℝ) + 3 ≤
        (8 * M + 4) * N ^ 2 := by
      nlinarith [hfloor, hfrac1, hN2]
    simpa using hreal
  have hf2 : ((Nat.floor (2 * M / (b / 4)) + 3 : ℕ) : ℝ) ≤
      (8 * M + 4) * N := by
    have hfloor := Nat.floor_le (show 0 ≤ 2 * M / (b / 4) by positivity)
    have hreal : (Nat.floor (2 * M / (b / 4)) : ℝ) + 3 ≤
        (8 * M + 4) * N := by
      nlinarith [hfloor, hfrac2, hN1]
    simpa using hreal
  have hpow1 : ((Nat.floor (2 * M / (a0 * b / 4)) + 3 : ℕ) : ℝ) ^ (3 * k) ≤
      ((8 * M + 4) * N ^ 2) ^ (3 * k) :=
    pow_le_pow_left₀ (by positivity) hf1 _
  have hpow2 : ((Nat.floor (2 * M / (b / 4)) + 3 : ℕ) : ℝ) ^ (3 * k) ≤
      ((8 * M + 4) * N) ^ (3 * k) :=
    pow_le_pow_left₀ (by positivity) hf2 _
  unfold initialBound
  push_cast
  have hprod := mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
  -- RHS is ((8M+4)*N^2)^(3k) * ((8M+4)*N)^(3k)
  have htarget : ((8 * M + 4) * N ^ 2) ^ (3 * k) * ((8 * M + 4) * N) ^ (3 * k) ≤
      (8 * M + 4) ^ (6 * k) * N ^ (9 * k) := by
    rw [mul_pow, mul_pow]
    have hNpow : (N ^ 2) ^ (3 * k) * N ^ (3 * k) = N ^ (9 * k) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hCpow : (8 * M + 4) ^ (3 * k) * (8 * M + 4) ^ (3 * k) =
        (8 * M + 4) ^ (6 * k) := by
      rw [← pow_add]
      congr 1
      omega
    have hrearr : (8 * M + 4) ^ (3 * k) * (N ^ 2) ^ (3 * k) *
        ((8 * M + 4) ^ (3 * k) * N ^ (3 * k)) =
        ((8 * M + 4) ^ (3 * k) * (8 * M + 4) ^ (3 * k)) *
          ((N ^ 2) ^ (3 * k) * N ^ (3 * k)) := by ring
    rw [hrearr, hCpow, hNpow]
  simpa [p0, a0] using hprod.trans htarget

lemma transitionBound_le_ratio (k : ℕ) (s N b Ca L0 : ℝ) (T : DyadicTree)
    (i : ℕ) (hi0 : 0 < i) (hiK : i < T.leaves) (hs : 0 < s) (hN : 0 < N)
    (hb : 0 < b) :
    (transitionBound k s N b Ca L0 T i hi0 hiK : ℝ) ≤
      (gridConst k Ca L0 *
        (1 + leafScale s N (DyadicTree.leafAt T ⟨i - 1, by omega⟩) /
          leafScale s N (DyadicTree.leafAt T ⟨i, hiK⟩))) ^ (6 * k) := by
  let pprev := DyadicTree.leafAt T ⟨i - 1, by omega⟩
  let pcur := DyadicTree.leafAt T ⟨i, hiK⟩
  let Cs := leafStabilityConst k Ca L0
  let a_prev := leafScale s N pprev
  let a_cur := leafScale s N pcur
  let r := a_prev / a_cur
  let Cgrid := gridConst k Ca L0
  have hCs_pos : 0 < Cs := leafStabilityConst_pos k Ca L0
  have hCs_nn : 0 ≤ Cs := hCs_pos.le
  have ha_prev : 0 < a_prev := leafScale_pos hs hN pprev
  have ha_cur : 0 < a_cur := leafScale_pos hs hN pcur
  have hr_nn : 0 ≤ r := by positivity
  have hCgrid_pos : 0 < Cgrid := gridConst_pos k Ca L0
  have hCgrid_nn : 0 ≤ Cgrid := hCgrid_pos.le
  have hz1 : 2 * (Cs * a_prev * b) / (a_cur * b / 4) = 8 * Cs * r := by
    dsimp [r]
    field_simp [ha_cur.ne', hb.ne']
    ring
  have hz2 : 2 * ((Cs + 2) * b) / (b / 4) = 8 * (Cs + 2) := by
    field_simp [hb.ne']
    ring
  have hf1 : ((Nat.floor (2 * (Cs * a_prev * b) / (a_cur * b / 4)) + 3 : ℕ) : ℝ) ≤
      Cgrid * (1 + r) := by
    have hfloor := Nat.floor_le (show 0 ≤ 2 * (Cs * a_prev * b) / (a_cur * b / 4) by positivity)
    have hfloor' : (Nat.floor (2 * (Cs * a_prev * b) / (a_cur * b / 4)) : ℝ) ≤ 8 * Cs * r := by
      rw [← hz1]
      exact hfloor
    have hreal : (Nat.floor (2 * (Cs * a_prev * b) / (a_cur * b / 4)) : ℝ) + 3 ≤
        Cgrid * (1 + r) := by
      dsimp [Cgrid, gridConst]
      nlinarith [hfloor', hr_nn, hCs_nn]
    simpa using hreal
  have hf2 : ((Nat.floor (2 * ((Cs + 2) * b) / (b / 4)) + 3 : ℕ) : ℝ) ≤
      Cgrid * (1 + r) := by
    have hfloor := Nat.floor_le (show 0 ≤ 2 * ((Cs + 2) * b) / (b / 4) by positivity)
    have hfloor' : (Nat.floor (2 * ((Cs + 2) * b) / (b / 4)) : ℝ) ≤ 8 * (Cs + 2) := by
      rw [← hz2]
      exact hfloor
    have hreal : (Nat.floor (2 * ((Cs + 2) * b) / (b / 4)) : ℝ) + 3 ≤
        Cgrid * (1 + r) := by
      dsimp [Cgrid, gridConst]
      nlinarith [hfloor', hr_nn, hCs_nn]
    simpa using hreal
  have hpow1 : ((Nat.floor (2 * (Cs * a_prev * b) / (a_cur * b / 4)) + 3 : ℕ) : ℝ) ^ (3 * k) ≤
      (Cgrid * (1 + r)) ^ (3 * k) :=
    pow_le_pow_left₀ (by positivity) hf1 _
  have hpow2 : ((Nat.floor (2 * ((Cs + 2) * b) / (b / 4)) + 3 : ℕ) : ℝ) ^ (3 * k) ≤
      (Cgrid * (1 + r)) ^ (3 * k) :=
    pow_le_pow_left₀ (by positivity) hf2 _
  unfold transitionBound
  dsimp only
  push_cast
  have hprod := mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
  have hdr : 6 * k = 3 * k + 3 * k := by omega
  rw [hdr, pow_add]
  simpa [Cs, a_prev, a_cur, Cgrid, r, pprev, pcur] using hprod

lemma transitionBound_le_transConst (k : ℕ) (s N b Ca L0 : ℝ) (T : DyadicTree)
    (i : ℕ) (hi0 : 0 < i) (hiK : i < T.leaves) (hs : 0 < s) (hN : 0 < N)
    (hb : 0 < b) :
    (transitionBound k s N b Ca L0 T i hi0 hiK : ℝ) ≤
      transConst k Ca L0 *
        2 ^ (6 * k * Nat.dist
          (DyadicTree.leafAt T ⟨i - 1, by omega⟩).1
          (DyadicTree.leafAt T ⟨i, hiK⟩).1) := by
  let pprev := DyadicTree.leafAt T ⟨i - 1, by omega⟩
  let pcur := DyadicTree.leafAt T ⟨i, hiK⟩
  let d := Nat.dist pprev.1 pcur.1
  have ha_prev : 0 < leafScale s N pprev := leafScale_pos hs hN pprev
  have ha_cur : 0 < leafScale s N pcur := leafScale_pos hs hN pcur
  have hratio0 := transitionBound_le_ratio (k := k) (s := s) (N := N) (b := b)
    (Ca := Ca) (L0 := L0) (T := T) i hi0 hiK hs hN hb
  have hratio_le : leafScale s N pprev / leafScale s N pcur ≤ 2 ^ d := by
    rw [leafScale_eq, leafScale_eq]
    exact scale_ratio_le_pow_dist hs hN pprev.1 pcur.1
  have h1r : 1 + leafScale s N pprev / leafScale s N pcur ≤ 2 * 2 ^ d := by
    have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hCgrid_nn : 0 ≤ gridConst k Ca L0 := (gridConst_pos k Ca L0).le
  have hbase : gridConst k Ca L0 *
      (1 + leafScale s N pprev / leafScale s N pcur) ≤
        gridConst k Ca L0 * (2 * 2 ^ d) :=
    mul_le_mul_of_nonneg_left h1r hCgrid_nn
  have hratio_nn : 0 ≤ leafScale s N pprev / leafScale s N pcur := by positivity
  have hbase_nn : 0 ≤ gridConst k Ca L0 *
      (1 + leafScale s N pprev / leafScale s N pcur) :=
    mul_nonneg hCgrid_nn (by linarith)
  have hpow := pow_le_pow_left₀ hbase_nn hbase (6 * k)
  have hrhs : (gridConst k Ca L0 * (2 * 2 ^ d)) ^ (6 * k) =
      transConst k Ca L0 * 2 ^ (6 * k * d) := by
    have hbase2 : gridConst k Ca L0 * (2 * 2 ^ d) = (2 * gridConst k Ca L0) * 2 ^ d := by
      ring
    have hL : (gridConst k Ca L0 * (2 * 2 ^ d)) ^ (6 * k) =
        (2 * gridConst k Ca L0) ^ (6 * k) * (2 ^ d) ^ (6 * k) := by
      rw [hbase2, mul_pow]
    have hpowd : ((2 : ℝ) ^ d) ^ (6 * k) = (2 : ℝ) ^ (6 * k * d) := by
      rw [← pow_mul]
      rw [mul_comm d (6 * k)]
    have hR : (2 * gridConst k Ca L0) ^ (6 * k) * (2 ^ d) ^ (6 * k) =
        transConst k Ca L0 * 2 ^ (6 * k * d) := by
      unfold transConst
      rw [hpowd]
    exact hL.trans hR
  exact hratio0.trans (hpow.trans_eq hrhs)

lemma stateTokenAt_eq_record {k : ℕ} (TG₁ TG₂ : TestGroup k) {s N b : ℝ}
    (hs : 0 < s) (hN : 0 < N) (hb : 0 < b) (p : ℕ × ℕ)
    (h : stateTokenAt TG₁ s N b p = stateTokenAt TG₂ s N b p) :
    (∀ i : Fin k, ‖TG₁.x i (dyadicLeft s p.1 p.2) -
        TG₂.x i (dyadicLeft s p.1 p.2)‖ ≤ leafScale s N p * b) ∧
      (∀ i : Fin k, ‖TG₁.u i (dyadicLeft s p.1 p.2) -
        TG₂.u i (dyadicLeft s p.1 p.2)‖ ≤ b) := by
  let α := dyadicLeft s p.1 p.2
  let a := leafScale s N p
  have hx : posGrid (a * b / 4) (fun i => TG₁.x i α) =
      posGrid (a * b / 4) (fun i => TG₂.x i α) := by
    simpa [stateTokenAt, α, a] using congrArg Prod.fst h
  have hu : velGrid (b / 4) (fun i => TG₁.u i α) =
      velGrid (b / 4) (fun i => TG₂.u i α) := by
    simpa [stateTokenAt, α, a] using congrArg Prod.snd h
  have ha : 0 < a := leafScale_pos hs hN p
  constructor
  · intro i
    have hclose := norm_sub_le_of_posGrid_eq (h := a * b / 4)
      (by positivity : 0 < a * b / 4) hx i
    have hle : 3 * (a * b / 4) ≤ a * b := by nlinarith
    exact hclose.trans hle
  · intro i
    have hclose := norm_sub_le_of_velGrid_eq (h := b / 4)
      (by positivity : 0 < b / 4) hu i
    have hle : 3 * (b / 4) ≤ b := by nlinarith
    exact hclose.trans hle

lemma exists_initial_finset {k : ℕ} {N s b δ : ℝ} {D : ℕ} {T : DyadicTree}
    (X : Type) (val : X → TestGroup k) {M : ℝ}
    (hs : 0 < s) (hNpos : 0 < N) (hbpos : 0 < b) (hM : 0 ≤ M)
    (h_t₁ : ∀ x, (val x).t₁ = s)
    (htree : ∀ x, adaptiveTree (val x) δ D 0 0 = T)
    (hDgood : ∀ x, ∀ j < 2 ^ D, goodDyadicInterval (val x) δ D j)
    (hMbound : ∀ x i t, t ∈ (val x).J →
      ‖(val x).x i t‖ ≤ M ∧ ‖(val x).u i t‖ ≤ M) :
    ∃ T0 : Finset (StateToken k),
      T0.card ≤ initialBound k M s N b T ∧
      ∀ x : X, stateTokenAt (val x) s N b
        (DyadicTree.leafAt T ⟨0, DyadicTree.leaves_pos T⟩) ∈ T0 := by
  let p0 := DyadicTree.leafAt T ⟨0, DyadicTree.leaves_pos T⟩
  let a0 := leafScale s N p0
  have ha0 : 0 < a0 := leafScale_pos hs hNpos p0
  have hpos0 : 0 < a0 * b / 4 := by positivity
  have hvel0 : 0 < b / 4 := by positivity
  let T0 : Finset (StateToken k) :=
    (posCover (a0 * b / 4) M hpos0 hM (fun _ : Fin k => (0 : R3))).product
      (velCover (b / 4) M hvel0 hM (fun _ : Fin k => (0 : R3)))
  refine ⟨T0, ?_, ?_⟩
  · have hp := posCover_card_le (h := a0 * b / 4) (D := M) hpos0 hM
      (fun _ : Fin k => (0 : R3))
    have hv := velCover_card_le (h := b / 4) (D := M) hvel0 hM
      (fun _ : Fin k => (0 : R3))
    have hcardι : Fintype.card (Fin k × Fin 3) = 3 * k := by
      simp [Fintype.card_prod]
      omega
    rw [hcardι] at hp hv
    rw [show T0.card = (posCover (a0 * b / 4) M hpos0 hM
        (fun _ : Fin k => (0 : R3))).card *
        (velCover (b / 4) M hvel0 hM (fun _ : Fin k => (0 : R3))).card by
      simp [T0]]
    exact Nat.mul_le_mul hp hv
  · intro x
    have hsx : 0 < (val x).t₁ := by rw [h_t₁ x]; exact hs
    have hsub := leafAt_interval_subset_J (val x) hsx (htree x) (hDgood x)
      ⟨0, DyadicTree.leaves_pos T⟩
    rw [dyadInterval_eq_Icc_dyadic, h_t₁ x] at hsub
    have hle := dyadicLeft_le_right (s := s) hs.le p0.1 p0.2
    have hαJ : dyadicLeft s p0.1 p0.2 ∈ (val x).J :=
      hsub ⟨le_rfl, by simpa [p0] using hle⟩
    have hxclose : ∀ i, ‖(val x).x i (dyadicLeft s p0.1 p0.2) - (0 : R3)‖ ≤ M := by
      intro i
      simpa using (hMbound x i (dyadicLeft s p0.1 p0.2) hαJ).1
    have huclosen : ∀ i, ‖(val x).u i (dyadicLeft s p0.1 p0.2) - (0 : R3)‖ ≤ M := by
      intro i
      simpa using (hMbound x i (dyadicLeft s p0.1 p0.2) hαJ).2
    have hpin : posGrid (a0 * b / 4) (fun i => (val x).x i (dyadicLeft s p0.1 p0.2)) ∈
        posCover (a0 * b / 4) M hpos0 hM (fun _ : Fin k => (0 : R3)) :=
      posCover_mem (h := a0 * b / 4) (D := M) hpos0 hM
        (fun _ : Fin k => (0 : R3)) (fun i => (val x).x i (dyadicLeft s p0.1 p0.2)) hxclose
    have hvin : velGrid (b / 4) (fun i => (val x).u i (dyadicLeft s p0.1 p0.2)) ∈
        velCover (b / 4) M hvel0 hM (fun _ : Fin k => (0 : R3)) :=
      velCover_mem (h := b / 4) (D := M) hvel0 hM
        (fun _ : Fin k => (0 : R3)) (fun i => (val x).u i (dyadicLeft s p0.1 p0.2)) huclosen
    have hmem : (posGrid (a0 * b / 4) (fun i => (val x).x i (dyadicLeft s p0.1 p0.2)),
        velGrid (b / 4) (fun i => (val x).u i (dyadicLeft s p0.1 p0.2))) ∈
        (posCover (a0 * b / 4) M hpos0 hM (fun _ : Fin k => (0 : R3))).product
          (velCover (b / 4) M hvel0 hM (fun _ : Fin k => (0 : R3))) :=
      Finset.mem_product.mpr ⟨hpin, hvin⟩
    simpa [stateTokenAt, T0, p0, a0] using hmem

lemma leaf_record_stability
    {k : ℕ} (hk : 0 < k) (E : ℝ → R3 → R3) (L0 C0 Emax : ℝ)
    (hL0 : 0 ≤ L0) (hC0 : 0 < C0) (hEmax : 0 ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖)
    (cls : Fin k → ℕ) (TG₁ TG₂ : TestGroup k)
    {b N s δ CB Ca : ℝ} {D : ℕ} {T : DyadicTree}
    (hs : 0 < s) (hN3 : 3 ≤ N) (hδ1 : N⁻¹ ≤ δ) (hδ2 : δ ≤ 1)
    (hbpos : 0 < b) (hCB : 0 ≤ CB) (hCa_ge : max 1 CB ≤ Ca)
    (hBbound₁ : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG₁.toGroupSystem (dyadicLeft TG₁.t₁ m j) (dyadicRight TG₁.t₁ m j) ≤
        CB * TG₁.N ^ 2)
    (hBbound₂ : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG₂.toGroupSystem (dyadicLeft TG₂.t₁ m j) (dyadicRight TG₂.t₁ m j) ≤
        CB * TG₂.N ^ 2)
    (hDgood₁ : ∀ j < 2 ^ D, goodDyadicInterval TG₁ δ D j)
    (hDgood₂ : ∀ j < 2 ^ D, goodDyadicInterval TG₂ δ D j)
    (hTree₁ : adaptiveTree TG₁ δ D 0 0 = T)
    (hTree₂ : adaptiveTree TG₂ δ D 0 0 = T)
    (hclass₁ : IsNetGroup E L0 C0 Emax b N s cls TG₁)
    (hclass₂ : IsNetGroup E L0 C0 Emax b N s cls TG₂)
    (i : Fin T.leaves)
    (htok : treeToken T s N b TG₁ i = treeToken T s N b TG₂ i) :
    let p := DyadicTree.leafAt T i
    (∀ j : Fin k, ∀ t ∈ Icc (dyadicLeft s p.1 p.2) (dyadicRight s p.1 p.2),
      ‖TG₁.x j t - TG₂.x j t‖ ≤ leafStabilityConst k Ca L0 * δ * b) ∧
    (∀ j : Fin k, ∀ t ∈ Icc (dyadicLeft s p.1 p.2) (dyadicRight s p.1 p.2),
      ‖TG₁.v j t - TG₂.v j t‖ ≤ leafStabilityConst k Ca L0 * b) := by
  dsimp only
  rcases hclass₁ with ⟨hN₁, h_s₁, hL₀₁, hC₀₁, hE₀₁, hG₁, hcls₁, hF₁, hg₁J⟩
  rcases hclass₂ with ⟨hN₂, h_s₂, hL₀₂, hC₀₂, hE₀₂, hG₂, hcls₂, hF₂, hg₂J⟩
  set p : ℕ × ℕ := DyadicTree.leafAt T i
  set α : ℝ := dyadicLeft s p.1 p.2
  set β : ℝ := dyadicRight s p.1 p.2
  set a : ℝ := leafScale s N p
  have hs₁ : 0 < TG₁.t₁ := by rw [h_s₁]; exact hs
  have hs₂ : 0 < TG₂.t₁ := by rw [h_s₂]; exact hs
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hgood₁ : goodDyadicInterval TG₁ δ p.1 p.2 := by
    simpa [p] using leafAt_good TG₁ hs₁ hTree₁ hDgood₁ i
  have hgood₂ : goodDyadicInterval TG₂ δ p.1 p.2 := by
    simpa [p] using leafAt_good TG₂ hs₂ hTree₂ hDgood₂ i
  have hpnode₁ : p ∈ dyadicNodes D := by
    simpa [p] using leafAt_mem_dyadicNodes TG₁ hs₁ hTree₁ hDgood₁ i
  have hpnode₂ : p ∈ dyadicNodes D := by
    simpa [p] using leafAt_mem_dyadicNodes TG₂ hs₂ hTree₂ hDgood₂ i
  have hpj₁ : p.2 < 2 ^ p.1 := (mem_dyadicNodes.mp hpnode₁).2
  have hpj₂ : p.2 < 2 ^ p.1 := (mem_dyadicNodes.mp hpnode₂).2
  have hBclosen₁ := leafScale_sq_mul_intervalB_le TG₁ hCB hs₁ p
    (hBbound₁ p.1 p.2 hpj₁) hgood₁
  have hBclosen₂ := leafScale_sq_mul_intervalB_le TG₂ hCB hs₂ p
    (hBbound₂ p.1 p.2 hpj₂) hgood₂
  have hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca := by
    have h' : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ max 1 CB := by
      simpa [a, α, β, p, h_s₁, hN₁] using hBclosen₁
    exact h'.trans hCa_ge
  have hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca := by
    have h' : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ max 1 CB := by
      simpa [a, α, β, p, h_s₂, hN₂] using hBclosen₂
    exact h'.trans hCa_ge
  have ha : 0 < a := by simpa [a, p] using leafScale_pos hs hNpos p
  have hLgood₁_le : β - α ≤ δ := by simpa [α, β, p, h_s₁] using hgood₁.1
  have ha_delta : a ≤ δ := by
    simpa [a, p] using leafScale_le_delta (s := s) (N := N) (δ := δ) hδ1 hLgood₁_le
  have ha1 : a ≤ 1 := ha_delta.trans hδ2
  have hαβ : α ≤ β := by
    simpa [α, β] using dyadicLeft_le_right (s := s) hs.le p.1 p.2
  have hlenI : β - α ≤ a := by
    simpa [a, α, β] using leafScale_len_le s N p
  have hI₁ : Icc α β ⊆ TG₁.J := by
    have h := leafAt_interval_subset_J TG₁ hs₁ hTree₁ hDgood₁ i
    rw [dyadInterval_eq_Icc_dyadic] at h
    simpa [α, β, p, h_s₁] using h
  have hI₂ : Icc α β ⊆ TG₂.J := by
    have h := leafAt_interval_subset_J TG₂ hs₂ hTree₂ hDgood₂ i
    rw [dyadInterval_eq_Icc_dyadic] at h
    simpa [α, β, p, h_s₂] using h
  have hg₁ : ∀ j, ∀ t ∈ Icc α β, ‖TG₁.g j t‖ ≤ b := by
    intro j t ht
    exact hg₁J j t (hI₁ ht)
  have hg₂ : ∀ j, ∀ t ∈ Icc α β, ‖TG₂.g j t‖ ≤ b := by
    intro j t ht
    exact hg₂J j t (hI₂ ht)
  have hrec : (∀ j, ‖TG₁.x j α - TG₂.x j α‖ ≤ a * b) ∧
      (∀ j, ‖TG₁.u j α - TG₂.u j α‖ ≤ b) := by
    have h := stateTokenAt_eq_record TG₁ TG₂ hs hNpos hbpos p htok
    constructor
    · intro j
      simpa [a, α, p] using h.1 j
    · intro j
      simpa [α, p] using h.2 j
  have hN_eq : TG₁.N = TG₂.N := by rw [hN₁, hN₂]
  have hcls_eq : TG₁.cls = TG₂.cls := by rw [hcls₁, hcls₂]
  have hE_lip₁ : ∀ t x y, ‖E t x - E t y‖ ≤ TG₁.L₀ * ‖x - y‖ := by
    intro t x y
    rw [hL₀₁]
    exact hE_lip t x y
  have hCa : 0 ≤ Ca := by
    have hmax : 0 ≤ max 1 CB := le_trans zero_le_one (le_max_left _ _)
    exact hmax.trans hCa_ge
  have hstab := leaf_stability (k := k) hk TG₁ TG₂ hN_eq hcls_eq E hF₁ hF₂ hE_lip₁
    (a := a) (Ca := Ca) (b := b) (α := α) (β := β)
    ha ha1 hCa hbpos.le hαβ hlenI hI₁ hI₂ hB₁ hB₂ hg₁ hg₂ hrec.1 hrec.2
  have hCs : leafStabilityConst k Ca TG₁.L₀ = leafStabilityConst k Ca L0 := by rw [hL₀₁]
  constructor
  · intro j t ht
    have h := hstab.1 j t ht
    have h' : ‖TG₁.x j t - TG₂.x j t‖ ≤ leafStabilityConst k Ca L0 * a * b := by
      simpa [hCs] using h
    have hle : leafStabilityConst k Ca L0 * a * b ≤ leafStabilityConst k Ca L0 * δ * b := by
      have hCsb : 0 ≤ leafStabilityConst k Ca L0 * b :=
        mul_nonneg (leafStabilityConst_pos k Ca L0).le hbpos.le
      have h := mul_le_mul_of_nonneg_left ha_delta hCsb
      calc leafStabilityConst k Ca L0 * a * b =
            (leafStabilityConst k Ca L0 * b) * a := by ring
        _ ≤ (leafStabilityConst k Ca L0 * b) * δ := h
        _ = leafStabilityConst k Ca L0 * δ * b := by ring
    exact h'.trans hle
  · intro j t ht
    have h := hstab.2 j t ht
    simpa [hCs] using h

lemma leaf_transition_bound
    {k : ℕ} (hk : 0 < k) (E : ℝ → R3 → R3) (L0 C0 Emax : ℝ)
    (hL0 : 0 ≤ L0) (hC0 : 0 < C0) (hEmax : 0 ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖)
    (cls : Fin k → ℕ) (TG₁ TG₂ : TestGroup k)
    {b N s δ CB Ca : ℝ} {D : ℕ} {T : DyadicTree}
    (hs : 0 < s) (hN3 : 3 ≤ N) (hδ2 : δ ≤ 1)
    (hCB : 0 ≤ CB) (hCa_ge : max 1 CB ≤ Ca)
    (hBbound₁ : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG₁.toGroupSystem (dyadicLeft TG₁.t₁ m j) (dyadicRight TG₁.t₁ m j) ≤
        CB * TG₁.N ^ 2)
    (hBbound₂ : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG₂.toGroupSystem (dyadicLeft TG₂.t₁ m j) (dyadicRight TG₂.t₁ m j) ≤
        CB * TG₂.N ^ 2)
    (hDgood₁ : ∀ j < 2 ^ D, goodDyadicInterval TG₁ δ D j)
    (hDgood₂ : ∀ j < 2 ^ D, goodDyadicInterval TG₂ δ D j)
    (hTree₁ : adaptiveTree TG₁ δ D 0 0 = T)
    (hTree₂ : adaptiveTree TG₂ δ D 0 0 = T)
    (hclass₁ : IsNetGroup E L0 C0 Emax b N s cls TG₁)
    (hclass₂ : IsNetGroup E L0 C0 Emax b N s cls TG₂)
    (hbpos : 0 < b) (j : ℕ) (hj : j + 1 < T.leaves)
    (htok : stateTokenAt TG₁ s N b (DyadicTree.leafAt T ⟨j, by omega⟩) =
      stateTokenAt TG₂ s N b (DyadicTree.leafAt T ⟨j, by omega⟩)) :
    let p := DyadicTree.leafAt T ⟨j, by omega⟩
    let q := DyadicTree.leafAt T ⟨j + 1, hj⟩
    (∀ i : Fin k, ‖TG₁.x i (dyadicLeft s q.1 q.2) -
        TG₂.x i (dyadicLeft s q.1 q.2)‖ ≤
      leafStabilityConst k Ca L0 * leafScale s N p * b) ∧
    (∀ i : Fin k, ‖TG₁.u i (dyadicLeft s q.1 q.2) -
        TG₂.u i (dyadicLeft s q.1 q.2)‖ ≤
      (leafStabilityConst k Ca L0 + 2) * b) := by
  dsimp only
  rcases hclass₁ with ⟨hN₁, h_s₁, hL₀₁, hC₀₁, hE₀₁, hG₁, hcls₁, hF₁, hg₁J⟩
  rcases hclass₂ with ⟨hN₂, h_s₂, hL₀₂, hC₀₂, hE₀₂, hG₂, hcls₂, hF₂, hg₂J⟩
  set p : ℕ × ℕ := DyadicTree.leafAt T ⟨j, by omega⟩
  set q : ℕ × ℕ := DyadicTree.leafAt T ⟨j + 1, hj⟩
  set α : ℝ := dyadicLeft s p.1 p.2
  set β : ℝ := dyadicRight s p.1 p.2
  set a : ℝ := leafScale s N p
  have hs₁ : 0 < TG₁.t₁ := by rw [h_s₁]; exact hs
  have hs₂ : 0 < TG₂.t₁ := by rw [h_s₂]; exact hs
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hgood₁ : goodDyadicInterval TG₁ δ p.1 p.2 := by
    simpa [p] using leafAt_good TG₁ hs₁ hTree₁ hDgood₁ ⟨j, by omega⟩
  have hgood₂ : goodDyadicInterval TG₂ δ p.1 p.2 := by
    simpa [p] using leafAt_good TG₂ hs₂ hTree₂ hDgood₂ ⟨j, by omega⟩
  have hpnode₁ : p ∈ dyadicNodes D := by
    simpa [p] using leafAt_mem_dyadicNodes TG₁ hs₁ hTree₁ hDgood₁ ⟨j, by omega⟩
  have hpnode₂ : p ∈ dyadicNodes D := by
    simpa [p] using leafAt_mem_dyadicNodes TG₂ hs₂ hTree₂ hDgood₂ ⟨j, by omega⟩
  have hpj₁ : p.2 < 2 ^ p.1 := (mem_dyadicNodes.mp hpnode₁).2
  have hpj₂ : p.2 < 2 ^ p.1 := (mem_dyadicNodes.mp hpnode₂).2
  have hBclosen₁ := leafScale_sq_mul_intervalB_le TG₁ hCB hs₁ p
    (hBbound₁ p.1 p.2 hpj₁) hgood₁
  have hBclosen₂ := leafScale_sq_mul_intervalB_le TG₂ hCB hs₂ p
    (hBbound₂ p.1 p.2 hpj₂) hgood₂
  have hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca := by
    have h' : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ max 1 CB := by
      simpa [a, α, β, p, h_s₁, hN₁] using hBclosen₁
    exact h'.trans hCa_ge
  have hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca := by
    have h' : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ max 1 CB := by
      simpa [a, α, β, p, h_s₂, hN₂] using hBclosen₂
    exact h'.trans hCa_ge
  have ha : 0 < a := by simpa [a, p] using leafScale_pos hs hNpos p
  have hLgood₁_le : β - α ≤ δ := by simpa [dyadInterval, α, β, p, h_s₁] using hgood₁.1
  have ha1 : a ≤ 1 := by
    simpa [a, p] using leafScale_le_one (s := s) (N := N) (δ := δ) hN1 hδ2 hLgood₁_le
  have hαβ : α ≤ β := by
    simpa [α, β] using dyadicLeft_le_right (s := s) hs.le p.1 p.2
  have hlenI : β - α ≤ a := by
    simpa [a, α, β] using leafScale_len_le s N p
  have hI₁ : Icc α β ⊆ TG₁.J := by
    have h := leafAt_interval_subset_J TG₁ hs₁ hTree₁ hDgood₁ ⟨j, by omega⟩
    rw [dyadInterval_eq_Icc_dyadic] at h
    simpa [α, β, p, h_s₁] using h
  have hI₂ : Icc α β ⊆ TG₂.J := by
    have h := leafAt_interval_subset_J TG₂ hs₂ hTree₂ hDgood₂ ⟨j, by omega⟩
    rw [dyadInterval_eq_Icc_dyadic] at h
    simpa [α, β, p, h_s₂] using h
  have hg₁ : ∀ i, ∀ t ∈ Icc α β, ‖TG₁.g i t‖ ≤ b := by
    intro i t ht
    exact hg₁J i t (hI₁ ht)
  have hg₂ : ∀ i, ∀ t ∈ Icc α β, ‖TG₂.g i t‖ ≤ b := by
    intro i t ht
    exact hg₂J i t (hI₂ ht)
  have hrec : (∀ i, ‖TG₁.x i α - TG₂.x i α‖ ≤ a * b) ∧
      (∀ i, ‖TG₁.u i α - TG₂.u i α‖ ≤ b) := by
    have h := stateTokenAt_eq_record TG₁ TG₂ hs hNpos hbpos p htok
    constructor
    · intro i
      simpa [a, α, p] using h.1 i
    · intro i
      simpa [α, p] using h.2 i
  have hN_eq : TG₁.N = TG₂.N := by rw [hN₁, hN₂]
  have hcls_eq : TG₁.cls = TG₂.cls := by rw [hcls₁, hcls₂]
  have hE_lip₁ : ∀ t x y, ‖E t x - E t y‖ ≤ TG₁.L₀ * ‖x - y‖ := by
    intro t x y
    rw [hL₀₁]
    exact hE_lip t x y
  have hCa : 0 ≤ Ca := by
    have hmax : 0 ≤ max 1 CB := le_trans zero_le_one (le_max_left _ _)
    exact hmax.trans hCa_ge
  have hstab := leaf_stability (k := k) hk TG₁ TG₂ hN_eq hcls_eq E hF₁ hF₂ hE_lip₁
    (a := a) (Ca := Ca) (b := b) (α := α) (β := β)
    ha ha1 hCa hbpos.le hαβ hlenI hI₁ hI₂ hB₁ hB₂ hg₁ hg₂ hrec.1 hrec.2
  have hβI : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have hadj := leafAt_adjacent TG₁ δ hTree₁ hj
  have hβq : β = dyadicLeft s q.1 q.2 := by
    have hadj' : dyadicRight s p.1 p.2 = dyadicLeft s q.1 q.2 := by
      simpa [p, q, h_s₁] using hadj
    rw [← hadj']
  have hCs : leafStabilityConst k Ca TG₁.L₀ = leafStabilityConst k Ca L0 := by rw [hL₀₁]
  constructor
  · intro i
    have h := hstab.1 i β hβI
    have h' : ‖TG₁.x i β - TG₂.x i β‖ ≤
        leafStabilityConst k Ca L0 * a * b := by
      simpa [hCs] using h
    simpa [a, hβq] using h'
  · intro i
    have hv := hstab.2 i β hβI
    have hv' : ‖TG₁.v i β - TG₂.v i β‖ ≤ leafStabilityConst k Ca L0 * b := by
      simpa [hCs] using hv
    have hβJ₁ : β ∈ TG₁.J := hI₁ hβI
    have hβJ₂ : β ∈ TG₂.J := hI₂ hβI
    have hu_eq : TG₁.u i β - TG₂.u i β =
        (TG₁.v i β - TG₂.v i β) - (TG₁.g i β - TG₂.g i β) := by
      rw [TG₁.hv_eq i β hβJ₁, TG₂.hv_eq i β hβJ₂]
      abel
    have hu_bound : ‖TG₁.u i β - TG₂.u i β‖ ≤
        ‖TG₁.v i β - TG₂.v i β‖ + ‖TG₁.g i β - TG₂.g i β‖ := by
      rw [hu_eq]
      exact norm_sub_le _ _
    have hgdiff : ‖TG₁.g i β - TG₂.g i β‖ ≤ 2 * b := by
      have h1 : ‖TG₁.g i β‖ ≤ b := hg₁ i β hβI
      have h2 : ‖TG₂.g i β‖ ≤ b := hg₂ i β hβI
      have h3 : ‖TG₁.g i β - TG₂.g i β‖ ≤ ‖TG₁.g i β‖ + ‖TG₂.g i β‖ :=
        norm_sub_le _ _
      linarith
    have hu' : ‖TG₁.u i β - TG₂.u i β‖ ≤
        (leafStabilityConst k Ca L0 + 2) * b := by
      have hcomb : ‖TG₁.v i β - TG₂.v i β‖ + ‖TG₁.g i β - TG₂.g i β‖ ≤
          leafStabilityConst k Ca L0 * b + 2 * b := by
        linarith
      calc ‖TG₁.u i β - TG₂.u i β‖
          ≤ ‖TG₁.v i β - TG₂.v i β‖ + ‖TG₁.g i β - TG₂.g i β‖ := hu_bound
        _ ≤ leafStabilityConst k Ca L0 * b + 2 * b := hcomb
        _ = (leafStabilityConst k Ca L0 + 2) * b := by ring
    simpa [hβq] using hu'

lemma exists_next_finset_of_prefix
    {k : ℕ} (hk : 0 < k) (E : ℝ → R3 → R3) (L0 C0 Emax : ℝ)
    (hL0 : 0 ≤ L0) (hC0 : 0 < C0) (hEmax : 0 ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖)
    (cls : Fin k → ℕ) {b N s δ : ℝ} {D : ℕ} {T : DyadicTree}
    {X : Type} (val : X → TestGroup k)
    (hs : 0 < s) (hN3 : 3 ≤ N) (hbpos : 0 < b) (hδ2 : δ ≤ 1)
    {CB Ca : ℝ} (hCB : 0 ≤ CB) (hCa_ge : max 1 CB ≤ Ca)
    (hBbound : ∀ x, ∀ (m j : ℕ), j < 2 ^ m →
      intervalB (val x).toGroupSystem (dyadicLeft (val x).t₁ m j)
        (dyadicRight (val x).t₁ m j) ≤ CB * (val x).N ^ 2)
    (hDgood : ∀ x, ∀ j < 2 ^ D, goodDyadicInterval (val x) δ D j)
    (htree : ∀ x, adaptiveTree (val x) δ D 0 0 = T)
    (hclass : ∀ x, IsNetGroup E L0 C0 Emax b N s cls (val x))
    (i : ℕ) (hi0 : 0 < i) (hiK : i < T.leaves) (x0 : X) :
    let tok : X → Fin T.leaves → StateToken k := fun x => treeToken T s N b (val x)
    ∃ F : Finset (StateToken k),
      F.card ≤ transitionBound k s N b Ca L0 T i hi0 hiK ∧
      ∀ x : X,
        PrefixCounting.prefixOf tok x i (le_of_lt hiK) =
          PrefixCounting.prefixOf tok x0 i (le_of_lt hiK) →
        tok x ⟨i, hiK⟩ ∈ F := by
  dsimp only
  let tok : X → Fin T.leaves → StateToken k := fun x => treeToken T s N b (val x)
  let pprev := DyadicTree.leafAt T ⟨i - 1, by omega⟩
  let pcur := DyadicTree.leafAt T ⟨i, hiK⟩
  let a_prev := leafScale s N pprev
  let a_cur := leafScale s N pcur
  let Cs := leafStabilityConst k Ca L0
  let α := dyadicLeft s pcur.1 pcur.2
  let Dpos := Cs * a_prev * b
  let Dvel := (Cs + 2) * b
  have hNpos : 0 < N := by linarith
  have ha_prev : 0 < a_prev := leafScale_pos hs hNpos pprev
  have ha_cur : 0 < a_cur := leafScale_pos hs hNpos pcur
  have hCs_pos : 0 < Cs := leafStabilityConst_pos k Ca L0
  have hpos_pos : 0 < a_cur * b / 4 := by positivity
  have hvel_pos : 0 < b / 4 := by positivity
  have hDpos_nn : 0 ≤ Dpos := by positivity
  have hDvel_nn : 0 ≤ Dvel := by positivity
  let F : Finset (StateToken k) :=
    (posCover (a_cur * b / 4) Dpos hpos_pos hDpos_nn (fun j => (val x0).x j α)).product
      (velCover (b / 4) Dvel hvel_pos hDvel_nn (fun j => (val x0).u j α))
  refine ⟨F, ?_, ?_⟩
  · have hp := posCover_card_le (h := a_cur * b / 4) (D := Dpos) hpos_pos hDpos_nn
      (fun j => (val x0).x j α)
    have hv := velCover_card_le (h := b / 4) (D := Dvel) hvel_pos hDvel_nn
      (fun j => (val x0).u j α)
    have hcardι : Fintype.card (Fin k × Fin 3) = 3 * k := by
      simp [Fintype.card_prod]
      omega
    rw [hcardι] at hp hv
    change F.card ≤
      (Nat.floor (2 * (Cs * a_prev * b) / (a_cur * b / 4)) + 3) ^ (3 * k) *
        (Nat.floor (2 * ((Cs + 2) * b) / (b / 4)) + 3) ^ (3 * k)
    rw [show F.card = (posCover (a_cur * b / 4) Dpos hpos_pos hDpos_nn
        (fun j => (val x0).x j α)).card *
        (velCover (b / 4) Dvel hvel_pos hDvel_nn (fun j => (val x0).u j α)).card by
      simp [F]]
    exact Nat.mul_le_mul hp hv
  · intro x hprefix
    have htokprev : tok x ⟨i - 1, by omega⟩ = tok x0 ⟨i - 1, by omega⟩ := by
      have h := congrFun hprefix ⟨i - 1, by omega⟩
      simpa [PrefixCounting.prefixOf] using h
    have htrans := leaf_transition_bound (k := k) (hk := hk) (E := E) (L0 := L0)
      (C0 := C0) (Emax := Emax) (hL0 := hL0) (hC0 := hC0) (hEmax := hEmax)
      (hE_lip := hE_lip) (cls := cls) (TG₁ := val x0) (TG₂ := val x)
      (b := b) (N := N) (s := s) (δ := δ) (CB := CB) (Ca := Ca) (D := D) (T := T)
      (hs := hs) (hN3 := hN3) (hδ2 := hδ2) (hCB := hCB) (hCa_ge := hCa_ge)
      (hBbound₁ := hBbound x0) (hBbound₂ := hBbound x)
      (hDgood₁ := hDgood x0) (hDgood₂ := hDgood x)
      (hTree₁ := htree x0) (hTree₂ := htree x)
      (hclass₁ := hclass x0) (hclass₂ := hclass x)
      (hbpos := hbpos) (j := i - 1) (hj := by omega)
      (htok := by
        simpa [tok, treeToken] using htokprev.symm)
    have hqleaf : DyadicTree.leafAt T ⟨i - 1 + 1, by omega⟩ =
        DyadicTree.leafAt T ⟨i, hiK⟩ := by
      congr 1
      apply Fin.ext
      dsimp
      omega
    have hxclose : ∀ j : Fin k, ‖(val x).x j α - (val x0).x j α‖ ≤ Dpos := by
      intro j
      have h := htrans.1 j
      have h' : ‖(val x0).x j α - (val x).x j α‖ ≤ Dpos := by
        simpa [hqleaf, α, Dpos] using h
      simpa [norm_sub_rev] using h'
    have huclosen : ∀ j : Fin k, ‖(val x).u j α - (val x0).u j α‖ ≤ Dvel := by
      intro j
      have h := htrans.2 j
      have h' : ‖(val x0).u j α - (val x).u j α‖ ≤ Dvel := by
        simpa [hqleaf, α, Dvel] using h
      simpa [norm_sub_rev] using h'
    have hpin : posGrid (a_cur * b / 4) (fun j => (val x).x j α) ∈
        posCover (a_cur * b / 4) Dpos hpos_pos hDpos_nn (fun j => (val x0).x j α) :=
      posCover_mem (h := a_cur * b / 4) (D := Dpos) hpos_pos hDpos_nn
        (fun j => (val x0).x j α) (fun j => (val x).x j α) hxclose
    have hvin : velGrid (b / 4) (fun j => (val x).u j α) ∈
        velCover (b / 4) Dvel hvel_pos hDvel_nn (fun j => (val x0).u j α) :=
      velCover_mem (h := b / 4) (D := Dvel) hvel_pos hDvel_nn
        (fun j => (val x0).u j α) (fun j => (val x).u j α) huclosen
    have hmem : (posGrid (a_cur * b / 4) (fun j => (val x).x j α),
        velGrid (b / 4) (fun j => (val x).u j α)) ∈ F :=
      Finset.mem_product.mpr ⟨hpin, hvin⟩
    simpa [tok, treeToken, stateTokenAt, F, pcur, a_cur, α] using hmem


lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hpa : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hga : 0 ≤ g a := by linarith [h a (Finset.mem_insert_self a s)]
      exact mul_le_mul (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => h i (Finset.mem_insert_of_mem hi))) hpa hga

noncomputable def codeOfTree (T : DyadicTree) (Kmax : ℕ) (hK : T.leaves ≤ Kmax) :
    Fin Kmax × (Fin (2 * Kmax) → Bool) :=
  (⟨T.leaves - 1, by
      have hp := DyadicTree.leaves_pos T
      omega⟩, DyadicTree.padTreeCode T Kmax)

noncomputable def KOfCode {Kmax : ℕ} (c : Fin Kmax × (Fin (2 * Kmax) → Bool)) : ℕ :=
  c.1.1 + 1

lemma tree_eq_of_code_eq {T T' : DyadicTree} {Kmax : ℕ}
    (hK : T.leaves ≤ Kmax) (hK' : T'.leaves ≤ Kmax)
    (hcode : codeOfTree T Kmax hK = codeOfTree T' Kmax hK') : T = T' := by
  have hleaves : T.leaves = T'.leaves := by
    have h1 := congrArg (fun c : Fin Kmax × (Fin (2 * Kmax) → Bool) => c.1.1) hcode
    have hp1 := DyadicTree.leaves_pos T
    have hp2 := DyadicTree.leaves_pos T'
    simp [codeOfTree] at h1
    omega
  have hpad : DyadicTree.padTreeCode T Kmax = DyadicTree.padTreeCode T' Kmax :=
    congrArg Prod.snd hcode
  exact DyadicTree.tree_eq_of_padTreeCode_eq (K := T.leaves) rfl (by rw [hleaves]) hK hpad

lemma treeBound_prod_le (k : ℕ) (M s N b Ca L0 : ℝ) (T : DyadicTree)
    (hs : 0 < s) (hNpos : 0 < N) (hN1 : 1 ≤ N) (hbpos : 0 < b)
    (hb_ge : N⁻¹ ≤ b) (hM : 0 ≤ M) :
    ((∏ j ∈ Finset.range T.leaves, treeBound k M s N b Ca L0 T j : ℕ) : ℝ) ≤
      (8 * M + 4) ^ (6 * k) * N ^ (9 * k) *
        (transConst k Ca L0 * (2 : ℝ) ^ (12 * k)) ^ T.leaves := by
  let K := T.leaves
  let B := treeBound k M s N b Ca L0 T
  let C := transConst k Ca L0
  let F : ℕ → ℕ → ℝ := fun x y => C * (2 : ℝ) ^ (6 * k * Nat.dist x y)
  have hKpos : 0 < K := DyadicTree.leaves_pos T
  have hKsplit : K = (K - 1) + 1 := by omega
  have hC_one : 1 ≤ C := one_le_transConst k Ca L0
  have hC_nn : 0 ≤ C := by linarith
  have hB0 : (B 0 : ℝ) ≤ (8 * M + 4) ^ (6 * k) * N ^ (9 * k) := by
    have h := initialBound_le (k := k) (M := M) (s := s) (N := N) (b := b)
      (T := T) hs hNpos hN1 hbpos hb_ge hM
    simpa [B, treeBound] using h
  have hsplit : (∏ j ∈ Finset.range K, B j : ℕ) =
      (∏ j ∈ Finset.range (K - 1), B (j + 1)) * B 0 := by
    rw [hKsplit, Finset.prod_range_succ']
    rw [show K - 1 + 1 - 1 = K - 1 by omega]
  have hsplit_real : ((∏ j ∈ Finset.range K, B j : ℕ) : ℝ) =
      ((∏ j ∈ Finset.range (K - 1), B (j + 1) : ℕ) : ℝ) * (B 0 : ℝ) := by
    rw [hsplit]
    push_cast
    rfl
  have hprod_le : (∏ j ∈ Finset.range (K - 1), (B (j + 1) : ℝ)) ≤
      ∏ j ∈ Finset.range (K - 1),
        F (T.depths.getD j 0) (T.depths.getD (j + 1) 0) := by
    apply prod_le_prod_of_nonneg
    · intro j hj
      positivity
    · intro j hj
      have hjK : j < K - 1 := Finset.mem_range.mp hj
      have hne : j + 1 ≠ 0 := by omega
      have hpos : 0 < j + 1 := Nat.pos_of_ne_zero hne
      have hj1K : j + 1 < K := by omega
      have hj1K' : j + 1 < T.leaves := by simpa [K] using hj1K
      have hB_eq : B (j + 1) =
          transitionBound k s N b Ca L0 T (j + 1) hpos hj1K' := by
        simp [B, treeBound, hne, hj1K']
      have htb := transitionBound_le_transConst (k := k) (s := s) (N := N)
        (b := b) (Ca := Ca) (L0 := L0) (T := T) (i := j + 1) hpos hj1K' hs hNpos hbpos
      have h1 : (DyadicTree.leafAt T ⟨j, by omega⟩).1 = T.depths.getD j 0 :=
        leafAt_fst_eq_depths_getD_general T ⟨j, by omega⟩
      have h2 : (DyadicTree.leafAt T ⟨j + 1, hj1K'⟩).1 =
          T.depths.getD (j + 1) 0 :=
        leafAt_fst_eq_depths_getD_general T ⟨j + 1, hj1K'⟩
      rw [hB_eq]
      simpa [F, h1, h2] using htb
  have hprod_to_cons : (∏ j ∈ Finset.range (K - 1),
        F (T.depths.getD j 0) (T.depths.getD (j + 1) 0)) =
      consecutiveProd T.depths F := by
    rw [show K = T.depths.length by rw [DyadicTree.length_depths]]
    exact (consecutiveProd_eq_prod (T.depths) F).symm
  have htv : T.tv ≤ 2 * K := by
    have h := DyadicTree.tv_bound T
    omega
  have hconsec_le : consecutiveProd T.depths F ≤ C ^ K * (2 : ℝ) ^ (12 * k * K) := by
    have hconsec := consecutiveProd_eq (T.depths) C (6 * k)
    rw [hconsec]
    have hlen : T.depths.length = K := by
      rw [DyadicTree.length_depths]
    have hCpow : C ^ (T.depths.length - 1) ≤ C ^ K := by
      rw [hlen]
      exact pow_le_pow_right₀ hC_one (Nat.sub_le K 1)
    have hlist : DyadicTree.listTV T.depths = T.tv := rfl
    have hexp_le : 6 * k * DyadicTree.listTV T.depths ≤ 12 * k * K := by
      rw [hlist]
      nlinarith [htv]
    have h2pow : (2 : ℝ) ^ (6 * k * DyadicTree.listTV T.depths) ≤
        (2 : ℝ) ^ (12 * k * K) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    exact mul_le_mul hCpow h2pow (by positivity) (by positivity)
  have hfinal_eq : C ^ K * (2 : ℝ) ^ (12 * k * K) =
      (C * (2 : ℝ) ^ (12 * k)) ^ K := by
    rw [mul_pow, ← pow_mul]
  calc ((∏ j ∈ Finset.range K, B j : ℕ) : ℝ)
      = ((∏ j ∈ Finset.range (K - 1), B (j + 1) : ℕ) : ℝ) * (B 0 : ℝ) := hsplit_real
    _ = (∏ j ∈ Finset.range (K - 1), (B (j + 1) : ℝ)) * (B 0 : ℝ) := by
          rw [Nat.cast_prod]
    _ ≤ (∏ j ∈ Finset.range (K - 1),
          F (T.depths.getD j 0) (T.depths.getD (j + 1) 0)) * (B 0 : ℝ) := by
          exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = consecutiveProd T.depths F * (B 0 : ℝ) := by rw [hprod_to_cons]
    _ ≤ (C ^ K * (2 : ℝ) ^ (12 * k * K)) *
          ((8 * M + 4) ^ (6 * k) * N ^ (9 * k)) := by
          exact mul_le_mul hconsec_le hB0 (by positivity) (by positivity)
    _ = (8 * M + 4) ^ (6 * k) * N ^ (9 * k) *
          (C * (2 : ℝ) ^ (12 * k)) ^ K := by
          rw [← hfinal_eq]
          ring
    _ = (8 * M + 4) ^ (6 * k) * N ^ (9 * k) *
          (transConst k Ca L0 * (2 : ℝ) ^ (12 * k)) ^ T.leaves := by
          rfl

lemma tree_token_count
    {k : ℕ} (hk : 0 < k) (E : ℝ → R3 → R3) (L0 C0 Emax : ℝ)
    (hL0 : 0 ≤ L0) (hC0 : 0 < C0) (hEmax : 0 ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖)
    (cls : Fin k → ℕ) {b N s δ : ℝ} {D : ℕ} {T : DyadicTree}
    {X : Type} (val : X → TestGroup k) {M : ℝ}
    (hs : 0 < s) (hN3 : 3 ≤ N) (hbpos : 0 < b) (hM : 0 ≤ M) (hδ2 : δ ≤ 1)
    {CB Ca : ℝ} (hCB : 0 ≤ CB) (hCa_ge : max 1 CB ≤ Ca)
    (hBbound : ∀ x, ∀ (m j : ℕ), j < 2 ^ m →
      intervalB (val x).toGroupSystem (dyadicLeft (val x).t₁ m j)
        (dyadicRight (val x).t₁ m j) ≤ CB * (val x).N ^ 2)
    (hDgood : ∀ x, ∀ j < 2 ^ D, goodDyadicInterval (val x) δ D j)
    (htree : ∀ x, adaptiveTree (val x) δ D 0 0 = T)
    (hclass : ∀ x, IsNetGroup E L0 C0 Emax b N s cls (val x))
    (hMbound : ∀ x i t, t ∈ (val x).J →
      ‖(val x).x i t‖ ≤ M ∧ ‖(val x).u i t‖ ≤ M) :
    let tok : X → Fin T.leaves → StateToken k := fun x => treeToken T s N b (val x)
    ∃ P : Finset (Fin T.leaves → StateToken k),
      (∀ x : X, PrefixCounting.prefixOf tok x T.leaves le_rfl ∈ P) ∧
      P.card ≤ ∏ j ∈ Finset.range T.leaves, treeBound k M s N b Ca L0 T j := by
  dsimp only
  let tok : X → Fin T.leaves → StateToken k := fun x => treeToken T s N b (val x)
  let B : ℕ → ℕ := fun i =>
    if h0 : i = 0 then initialBound k M s N b T
    else if hi : i < T.leaves then
      transitionBound k s N b Ca L0 T i (Nat.pos_of_ne_zero h0) hi
    else 1
  have hNpos : 0 < N := by linarith
  have hinit : ∃ T0 : Finset (StateToken k),
      T0.card ≤ initialBound k M s N b T ∧
      ∀ x : X, stateTokenAt (val x) s N b
        (DyadicTree.leafAt T ⟨0, DyadicTree.leaves_pos T⟩) ∈ T0 :=
    exists_initial_finset (k := k) (N := N) (s := s) (b := b) (δ := δ) (D := D)
      (T := T) X val (hs := hs) (hNpos := hNpos) (hbpos := hbpos) (hM := hM)
      (h_t₁ := fun x => (hclass x).2.1) (htree := htree) (hDgood := hDgood)
      (hMbound := hMbound)
  obtain ⟨initSet, hinit_card, hinit_mem⟩ := hinit
  have hnext_exists : ∀ (i : ℕ) (hi0 : 0 < i) (hiK : i < T.leaves) (x0 : X),
      ∃ F : Finset (StateToken k),
        F.card ≤ transitionBound k s N b Ca L0 T i hi0 hiK ∧
        ∀ x : X,
          PrefixCounting.prefixOf tok x i (le_of_lt hiK) =
            PrefixCounting.prefixOf tok x0 i (le_of_lt hiK) →
          tok x ⟨i, hiK⟩ ∈ F := by
    intro i hi0 hiK x0
    have h := exists_next_finset_of_prefix (k := k) (hk := hk) (E := E)
      (L0 := L0) (C0 := C0) (Emax := Emax) (hL0 := hL0) (hC0 := hC0)
      (hEmax := hEmax) (hE_lip := hE_lip) (cls := cls) (val := val)
      (hs := hs) (hN3 := hN3) (hbpos := hbpos) (hδ2 := hδ2)
      (hCB := hCB) (hCa_ge := hCa_ge) (hBbound := hBbound)
      (hDgood := hDgood) (htree := htree) (hclass := hclass)
      (i := i) (hi0 := hi0) (hiK := hiK) (x0 := x0)
    simpa [tok, treeToken] using h
  let next : ∀ i, (Fin i → StateToken k) → Finset (StateToken k) := fun i p =>
    if h0 : i = 0 then initSet
    else if hi : i < T.leaves then
      if h : ∃ x0 : X, PrefixCounting.prefixOf tok x0 i (le_of_lt hi) = p then
        Classical.choose (hnext_exists i (Nat.pos_of_ne_zero h0) hi (Classical.choose h))
      else ∅
    else ∅
  have hcard_next : ∀ i p, (next i p).card ≤ B i := by
    intro i p
    by_cases h0 : i = 0
    · subst h0
      simpa [next, B] using hinit_card
    · by_cases hi : i < T.leaves
      · by_cases h : ∃ x0 : X, PrefixCounting.prefixOf tok x0 i (le_of_lt hi) = p
        · have hspec := Classical.choose_spec
            (hnext_exists i (Nat.pos_of_ne_zero h0) hi (Classical.choose h))
          have hcard := hspec.1
          simpa [next, B, h0, hi, h] using hcard
        · simp [next, B, h0, hi, h]
      · simp [next, B, h0, hi]
  have hcover : ∀ (i : ℕ) (hiK : i < T.leaves) (p : Fin i → StateToken k) (x : X),
      PrefixCounting.prefixOf tok x i (le_of_lt hiK) = p →
      tok x ⟨i, hiK⟩ ∈ next i p := by
    intro i hiK p x hxp
    by_cases h0 : i = 0
    · have hieq : (⟨i, hiK⟩ : Fin T.leaves) =
          ⟨0, DyadicTree.leaves_pos T⟩ := by
        ext
        exact h0
      rw [hieq]
      simpa [next, h0, tok, treeToken] using hinit_mem x
    · have hreal : ∃ x0 : X, PrefixCounting.prefixOf tok x0 i (le_of_lt hiK) = p :=
        ⟨x, hxp⟩
      have hx0spec := Classical.choose_spec hreal
      have hspec := Classical.choose_spec
        (hnext_exists i (Nat.pos_of_ne_zero h0) hiK (Classical.choose hreal))
      have hmem := hspec.2 x (by rw [hxp, hx0spec])
      simpa [next, h0, hiK, hreal] using hmem
  have hpref_mem : ∀ x : X,
      PrefixCounting.prefixOf tok x T.leaves le_rfl ∈
        PrefixCounting.prefSet next T.leaves :=
    fun x => PrefixCounting.mem_prefSet_of_realized (tok := tok) (next := next)
      (hcover := hcover) T.leaves le_rfl x
  have hcard_pref := PrefixCounting.prefSet_card_le (Token := StateToken k)
    next B hcard_next T.leaves
  refine ⟨PrefixCounting.prefSet next T.leaves, ?_, ?_⟩
  · intro x
    exact hpref_mem x
  · simpa [B, treeBound, tok] using hcard_pref

set_option maxHeartbeats 1000000

/-- **Lemma `l:poly`, scale-dependent form with uniform constants.**

The constants `C` and `Cexp` depend only on `k`, the field data `E`, `L₀`, `C₀`, `Emax`
(and are in particular independent of the equivalence classes `cls`, of `N`, `s`, `b`, and
of the scale `δ`).  For every level-set class of test groups on `[0, s]` with perturbation
bound `b`, at most `exp (Cexp (log N + δ⁻¹))` representatives suffice to approximate every
member by a member of the class with position error `C δ b` and velocity error `C b`. -/
theorem net_cover_strong {k : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax)
    (hE_bound : ∀ t x, ‖E t x‖ ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L₀ * ‖x - y‖) :
    ∃ C Cexp : ℝ, 0 < C ∧ 0 < Cexp ∧
      ∀ (cls : Fin k → ℕ) (N s b : ℝ), 3 ≤ N → 0 < s → s ≤ 1 →
        N⁻¹ ≤ b → b ≤ N ^ (-(1 / 3 : ℝ)) →
        ∀ δ : ℝ, N⁻¹ ≤ δ → δ ≤ 1 →
          ∃ (M : ℕ) (reps : Fin M → TestGroup k),
            (M : ℝ) ≤ Real.exp (Cexp * (Real.log N + δ⁻¹)) ∧
            (∀ r, IsNetGroup E L₀ C₀ Emax b N s cls (reps r)) ∧
            (∀ TG, IsNetGroup E L₀ C₀ Emax b N s cls TG → ∃ r : Fin M,
              (∀ i, ∀ t ∈ Icc 0 s, ‖TG.x i t - (reps r).x i t‖ ≤ C * δ * b) ∧
              (∀ i, ∀ t ∈ Icc 0 s, ‖TG.v i t - (reps r).v i t‖ ≤ C * b)) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro cls N s b hN3 hs hs1 hb_ge hb_le δ hδ1 hδ2
    have hNpos : 0 < N := by linarith
    have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hNpos) hδ1
    have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδpos).mpr hδ2
    have hlogN : 1 ≤ Real.log N := one_le_log_of_three_le hN3
    by_cases hClass : ∃ TG : TestGroup 0, IsNetGroup E L₀ C₀ Emax b N s cls TG
    · rcases hClass with ⟨TG0, hTG0⟩
      refine ⟨1, fun _ => TG0, ?_, ?_, ?_⟩
      · have hnonneg : 0 ≤ 1 * (Real.log N + δ⁻¹) := by nlinarith
        simpa using Real.one_le_exp hnonneg
      · intro r
        exact hTG0
      · intro TG hTG
        refine ⟨0, ?_, ?_⟩
        · intro i
          exact Fin.elim0 i
        · intro i
          exact Fin.elim0 i
    · refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
      · positivity
      · intro r
        exact Fin.elim0 r
      · intro TG hTG
        exact absurd ⟨TG, hTG⟩ hClass
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    obtain ⟨Cw, hCw_pos, hCw⟩ :=
      TestGroup.lemma_1_2 k L₀ 1 C₀ Emax hL₀ (by norm_num) hC₀ hEmax
    obtain ⟨Cbad, hCbad⟩ :=
      exists_bad_dyadic_card_le k L₀ 1 C₀ Emax hL₀ (by norm_num) hC₀ hEmax
    let CB : ℝ := 1 + L₀ + (k : ℝ) ^ 2 * Cw ^ 3
    have hCB : 0 ≤ CB := by
      dsimp [CB]
      positivity
    let Ca : ℝ := max 1 CB
    have hCa_ge : max 1 CB ≤ Ca := le_rfl
    let Mstate : ℝ := Cw + 1
    have hMstate : 0 ≤ Mstate := by
      dsimp [Mstate]
      linarith
    let A0 : ℝ := 2 / Real.sqrt (1 / (2 * (1 + L₀)))
    have hA0 : 0 ≤ A0 := by
      dsimp [A0]
      positivity
    let CD : ℝ := (1 + max 0 (Real.log (1 + Real.sqrt CB))) / Real.log 2 + 1
    have hCD_pos : 0 < CD := by
      dsimp [CD]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hnum : 0 ≤ 1 + max 0 (Real.log (1 + Real.sqrt CB)) := by positivity
      have hdiv : 0 ≤ (1 + max 0 (Real.log (1 + Real.sqrt CB))) / Real.log 2 :=
        div_nonneg hnum hlog2.le
      linarith
    let CK : ℝ := 2 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1) + 4
    have hCK_pos : 0 < CK := by
      dsimp [CK]
      have hCbad_nn : (0 : ℝ) ≤ (Cbad : ℝ) := Nat.cast_nonneg Cbad
      nlinarith [hA0, hCD_pos, hCbad_nn]
    let Ctrans : ℝ := transConst k Ca L₀
    have hCtrans_ge1 : 1 ≤ Ctrans := one_le_transConst k Ca L₀
    let Cinit : ℝ := (8 * Mstate + 4) ^ (6 * k)
    have hCinit_pos : 0 < Cinit := by
      dsimp [Cinit]
      positivity
    let Bcode : ℝ := Ctrans * (2 : ℝ) ^ (12 * k)
    have hBcode_pos : 0 < Bcode := by
      dsimp [Bcode]
      positivity
    have hBcode_ge1 : 1 ≤ Bcode := by
      dsimp [Bcode]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (12 * k) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have h2nn : 0 ≤ (2 : ℝ) ^ (12 * k) := by positivity
      have h := mul_le_mul_of_nonneg_right hCtrans_ge1 h2nn
      have hb : (2 : ℝ) ^ (12 * k) ≤ Ctrans * (2 : ℝ) ^ (12 * k) := by
        simpa using h
      exact h2.trans hb
    let CinitLog : ℝ := max 0 (Real.log Cinit)
    let BLog : ℝ := max 0 (Real.log Bcode)
    have hCinitLog_nn : 0 ≤ CinitLog := le_max_left _ _
    have hBLog_nn : 0 ≤ BLog := le_max_left _ _
    let Cexp0 : ℝ := CinitLog + (BLog + 1 + 2 * Real.log 2) * CK + 9 * (k : ℝ)
    let Cexp : ℝ := max 1 (Cexp0 + 1)
    have hCexp_pos : 0 < Cexp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hCexp0_le : Cexp0 ≤ Cexp := by
      have h1 : Cexp0 ≤ Cexp0 + 1 := by linarith
      exact h1.trans (le_max_right _ _)
    let C : ℝ := leafStabilityConst k Ca L₀
    have hC_pos : 0 < C := leafStabilityConst_pos k Ca L₀
    refine ⟨C, Cexp, hC_pos, hCexp_pos, ?_⟩
    intro cls N s b hN3 hs hs1 hb_ge hb_le δ hδ1 hδ2
    have hNpos : 0 < N := by linarith
    have hN1 : 1 ≤ N := by linarith
    have hbpos : 0 < b := lt_of_lt_of_le (inv_pos.mpr hNpos) hb_ge
    have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr hNpos) hδ1
    have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδpos).mpr hδ2
    have hlogN : 1 ≤ Real.log N := one_le_log_of_three_le hN3
    have hb_le_one : b ≤ 1 := by
      have hp : N ^ (-(1 / 3 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      exact hb_le.trans hp
    let D : ℕ := dyadicDepth N CB
    let R : ℝ := 1 + 2 * (2 / δ + A0 + (Cbad : ℝ) * (D + 1))
    let Kmax : ℕ := Nat.ceil R
    have hR_ge1 : 1 ≤ R := by
      dsimp [R]
      have h2 : 0 ≤ 2 / δ := by positivity
      have h3 : 0 ≤ (Cbad : ℝ) * (D + 1) := by positivity
      nlinarith [hA0, h2, h3]
    have hKmax_pos : 1 ≤ Kmax := by
      have hceil : R ≤ (Kmax : ℝ) := by simpa [Kmax] using Nat.le_ceil R
      have h1 : (1 : ℝ) ≤ (Kmax : ℝ) := hR_ge1.trans hceil
      exact_mod_cast h1
    let Cls := { TG : TestGroup k // IsNetGroup E L₀ C₀ Emax b N s cls TG }
    have hsx_all : ∀ x : Cls, 0 < (x.val).t₁ := by
      intro x
      have htx : (x.val).t₁ = s := x.property.2.1
      rw [htx]
      exact hs
    have hCw_class : ∀ x : Cls,
        (∀ i, ∀ t ∈ (x.val).J, ‖(x.val).x i t‖ + ‖(x.val).v i t‖ ≤ Cw) ∧
        (∀ i j, (x.val).sim i j → ∀ t ∈ (x.val).J,
          ((x.val).N * (x.val).r i j t)⁻¹ ≤ Cw) := by
      intro x
      rcases x.property with ⟨hNx, htx, hLx, hCx, hEx, hGx, hclsx, hFx, hgx⟩
      have h := hCw k (le_rfl) x.val hLx hGx hCx hEx
      exact ⟨h.1, h.2.2.1⟩
    have hBbound_all : ∀ x : Cls, ∀ (m j : ℕ), j < 2 ^ m →
        intervalB (x.val).toGroupSystem (dyadicLeft (x.val).t₁ m j)
          (dyadicRight (x.val).t₁ m j) ≤ CB * (x.val).N ^ 2 := by
      intro x m j hj
      have hsx := hsx_all x
      have hsub : Icc (dyadicLeft (x.val).t₁ m j)
          (dyadicRight (x.val).t₁ m j) ⊆ (x.val).J := by
        have h := dyadInterval_subset_J (x.val) hsx hj
        rwa [dyadInterval_eq_Icc_dyadic] at h
      have hBs := intervalB_le_N_sq (x.val) (Cr := Cw) hCw_pos.le (hCw_class x).2
        (dyadicLeft_le_right hsx.le m j) hsub
      have hLx : (x.val).L₀ = L₀ := x.property.2.2.1
      have hNx : (x.val).N = N := x.property.1
      simpa [CB, hLx, hNx] using hBs
    have hDgood_all : ∀ x : Cls, ∀ j < 2 ^ D, goodDyadicInterval (x.val) δ D j := by
      intro x j hj
      have hNx : (x.val).N = N := x.property.1
      have hδ1x : (x.val).N⁻¹ ≤ δ := by simpa [hNx] using hδ1
      have hDx : D = dyadicDepth (x.val).N CB := by
        dsimp [D]
        rw [hNx]
      have hj' : j < 2 ^ dyadicDepth (x.val).N CB := by simpa [hDx] using hj
      have hgood := good_dyadic_level_depth (x.val) (hsx_all x) hδ1x hCB (hBbound_all x) hj'
      simpa [hDx] using hgood
    have hMbound_all : ∀ x : Cls, ∀ i t, t ∈ (x.val).J →
        ‖(x.val).x i t‖ ≤ Mstate ∧ ‖(x.val).u i t‖ ≤ Mstate := by
      intro x i t ht
      have hxv := (hCw_class x).1 i t ht
      have hx : ‖(x.val).x i t‖ ≤ Cw := by
        have hnn : 0 ≤ ‖(x.val).v i t‖ := norm_nonneg _
        nlinarith
      have hv : ‖(x.val).v i t‖ ≤ Cw := by
        have hnn : 0 ≤ ‖(x.val).x i t‖ := norm_nonneg _
        nlinarith
      have hg : ‖(x.val).g i t‖ ≤ b := by
        rcases x.property with ⟨hNx, htx, hLx, hCx, hEx, hGx, hclsx, hFx, hgx⟩
        exact hgx i t ht
      have hu_eq : (x.val).u i t = (x.val).v i t - (x.val).g i t := by
        rw [(x.val).hv_eq i t ht]
        abel
      have hu : ‖(x.val).u i t‖ ≤ Cw + b := by
        rw [hu_eq]
        exact (norm_sub_le _ _).trans (add_le_add hv hg)
      have hxM : ‖(x.val).x i t‖ ≤ Mstate := by
        dsimp [Mstate]
        linarith
      have huM : ‖(x.val).u i t‖ ≤ Mstate := by
        have hb1 : Cw + b ≤ Cw + 1 := by linarith [hb_le_one]
        exact hu.trans hb1
      exact ⟨hxM, huM⟩
    have hCbad_class : ∀ x : Cls, ∀ m : ℕ,
        (((x.val).t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + L₀) ≤ 1 / 2) →
        (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval (x.val) m j)).card ≤
          Cbad := by
      intro x m hm
      have hsx := hsx_all x
      rcases x.property with ⟨hNx, htx, hLx, hCx, hEx, hGx, hclsx, hFx, hgx⟩
      exact hCbad k (le_rfl) x.val hLx hGx hCx hEx hsx m hm
    have hLeafBound : ∀ x : Cls, (adaptiveTree (x.val) δ D 0 0).leaves ≤ Kmax := by
      intro x
      have hsx := hsx_all x
      have hNx : (x.val).N = N := x.property.1
      have hδ1x : (x.val).N⁻¹ ≤ δ := by simpa [hNx] using hδ1
      have hDx : D = dyadicDepth (x.val).N CB := by
        dsimp [D]
        rw [hNx]
      have hLx : (x.val).L₀ = L₀ := x.property.2.2.1
      have hBadX : ∀ m : ℕ,
          (((x.val).t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + (x.val).L₀) ≤ 1 / 2) →
          (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval (x.val) m j)).card ≤
            Cbad := by
        intro m hm
        exact hCbad_class x m (by simpa [hLx] using hm)
      have hprops := goodDyadicLeaves_props (k := k) (TG := x.val) (δ := δ) (CB := CB)
        (hs := hsx) (hδ1 := hδ1x) (hδ2 := hδ2) (hCB := hCB)
        (hBbound := hBbound_all x) (Cbad := Cbad) (hBad := hBadX)
      rcases hprops with ⟨h1, h2, h3, hcover, hcard, h6⟩
      have hcardD : ((goodDyadicLeaves (x.val) δ D).card : ℝ) ≤
          1 + 2 * (2 * (x.val).t₁ / δ +
            2 * (x.val).t₁ / Real.sqrt (1 / (2 * (1 + L₀))) +
            (Cbad : ℝ) * (dyadicDepth (x.val).N CB + 1)) := by
        have hc := hcard
        -- hc uses depth `dyadicDepth (x.val).N CB`; rewrite it to D
        simpa [hDx.symm, hLx] using hc
      have hRbound : ((goodDyadicLeaves (x.val) δ D).card : ℝ) ≤ R := by
        rcases x.property with ⟨hNx, htx, hLx, hCx, hEx, hGx, hclsx, hFx, hgx⟩
        have hs_le : (x.val).t₁ ≤ 1 := by
          rw [htx]
          exact hs1
        have hsqrt_pos : 0 < Real.sqrt (1 / (2 * (1 + L₀))) := by positivity
        have hterm1 : 2 * (x.val).t₁ / δ ≤ 2 / δ := by
          rw [div_le_div_iff_of_pos_right hδpos]
          nlinarith [hs_le]
        have hterm2 : 2 * (x.val).t₁ / Real.sqrt (1 / (2 * (1 + L₀))) ≤ A0 := by
          dsimp [A0]
          exact div_le_div_of_nonneg_right (by nlinarith [hs_le]) hsqrt_pos.le
        have hDterm : dyadicDepth (x.val).N CB = D := by
          dsimp [D]
          rw [hNx]
        have hcard' : ((goodDyadicLeaves (x.val) δ D).card : ℝ) ≤
            1 + 2 * (2 * (x.val).t₁ / δ +
              2 * (x.val).t₁ / Real.sqrt (1 / (2 * (1 + L₀))) +
              (Cbad : ℝ) * (dyadicDepth (x.val).N CB + 1)) := by
          simpa [hLx] using hcardD
        have hRHS : 1 + 2 * (2 * (x.val).t₁ / δ +
              2 * (x.val).t₁ / Real.sqrt (1 / (2 * (1 + L₀))) +
              (Cbad : ℝ) * (dyadicDepth (x.val).N CB + 1)) ≤ R := by
          rw [hDterm]
          dsimp [R]
          nlinarith [hterm1, hterm2]
        exact hcard'.trans hRHS
      have hcardK : ((goodDyadicLeaves (x.val) δ D).card : ℝ) ≤ (Kmax : ℝ) := by
        have hceil : R ≤ (Kmax : ℝ) := by simpa [Kmax] using Nat.le_ceil R
        exact hRbound.trans hceil
      have hcardNat : (goodDyadicLeaves (x.val) δ D).card ≤ Kmax := by
        exact_mod_cast hcardK
      have hTleaves : (adaptiveTree (x.val) δ D 0 0).leaves =
          (goodDyadicLeaves (x.val) δ D).card := by
        rw [adaptiveTree_leaves_eq_adaptiveLeaves_length]
        exact adaptiveLeaves_length_eq_goodDyadicLeaves (x.val) hsx (hDgood_all x)
      rw [hTleaves]
      exact hcardNat
    let treeOf : Cls → DyadicTree := fun x => adaptiveTree (x.val) δ D 0 0
    let Code := Fin Kmax × (Fin (2 * Kmax) → Bool)
    let codeOf : Cls → Code := fun x => codeOfTree (treeOf x) Kmax (hLeafBound x)
    by_cases hClass : ∃ TG : TestGroup k, IsNetGroup E L₀ C₀ Emax b N s cls TG
    · rcases hClass with ⟨TG0, hTG0⟩
      let defaultTG : Cls := ⟨TG0, hTG0⟩
      let reference : Code → Cls := fun c =>
        if h : ∃ x : Cls, codeOf x = c then Classical.choose h else defaultTG
      have reference_code : ∀ c : Code, (∃ x : Cls, codeOf x = c) →
          codeOf (reference c) = c := by
        intro c hc
        dsimp [reference]
        rw [dif_pos hc]
        exact Classical.choose_spec hc
      let tokenListOfCode : Code → Cls → List (StateToken k) := fun c x =>
        let T := treeOf (reference c)
        List.ofFn (fun i : Fin T.leaves => treeToken T s N b (x.val) i)
      let Pbound : ℝ := Cinit * N ^ (9 * k) * Bcode ^ Kmax
      have hPbound_nonneg : 0 ≤ Pbound := by
        dsimp [Pbound]
        positivity
      have hP : ∃ P : Code → Finset (List (StateToken k)),
          (∀ c x, codeOf x = c → tokenListOfCode c x ∈ P c) ∧
          (∀ c, ((P c).card : ℝ) ≤ Pbound) := by
        have hPpoint : ∀ c : Code, ∃ Q : Finset (List (StateToken k)),
            (∀ x : Cls, codeOf x = c → tokenListOfCode c x ∈ Q) ∧
            ((Q.card : ℝ) ≤ Pbound) := by
          intro c
          by_cases hc : ∃ x : Cls, codeOf x = c
          · let x0 := Classical.choose hc
            have hx0 : codeOf x0 = c := Classical.choose_spec hc
            let T := treeOf x0
            have hTK : T.leaves ≤ Kmax := hLeafBound x0
            let X := { x : Cls // codeOf x = c }
            let val : X → TestGroup k := fun x => x.1.val
            have htree : ∀ x : X, adaptiveTree (val x) δ D 0 0 = T := by
              intro x
              have hxcode : codeOf x.1 = c := x.2
              have hcode : codeOfTree (treeOf x.1) Kmax (hLeafBound x.1) =
                  codeOfTree (treeOf x0) Kmax (hLeafBound x0) := by
                have h1 : codeOf x.1 = codeOf x0 := hxcode.trans hx0.symm
                simpa [codeOf] using h1
              exact tree_eq_of_code_eq (hLeafBound x.1) (hLeafBound x0) hcode
            have hcount := tree_token_count (k := k) hk E L₀ C₀ Emax hL₀ hC₀ hEmax hE_lip
              cls (b := b) (N := N) (s := s) (δ := δ) (D := D) (T := T)
              (X := X) (val := val) (M := Mstate)
              hs hN3 hbpos hMstate hδ2 hCB hCa_ge
              (fun x => hBbound_all x.1) (fun x => hDgood_all x.1) htree
              (fun x => x.1.property) (fun x => hMbound_all x.1)
            obtain ⟨Q, hQcov, hQcard⟩ := hcount
            let Qlist := Q.image List.ofFn
            refine ⟨Qlist, ?_, ?_⟩
            · intro x hx
              let x' : X := ⟨x, hx⟩
              have hcov := hQcov x'
              have href : reference c = x0 := by
                dsimp [reference]
                rw [dif_pos hc]
              have hpref : PrefixCounting.prefixOf
                  (fun x : X => treeToken T s N b (val x)) x' T.leaves le_rfl =
                  treeToken T s N b (val x') :=
                PrefixCounting.prefixOf_self (fun x : X => treeToken T s N b (val x)) x'
              have hlist : List.ofFn (PrefixCounting.prefixOf
                  (fun x : X => treeToken T s N b (val x)) x' T.leaves le_rfl) =
                  tokenListOfCode c x := by
                rw [hpref]
                dsimp [tokenListOfCode]
                rw [href]
              refine Finset.mem_image.mpr ⟨PrefixCounting.prefixOf
                (fun x : X => treeToken T s N b (val x)) x' T.leaves le_rfl, hcov, ?_⟩
              exact hlist
            · have hcard1 : ((Qlist.card : ℕ) : ℝ) ≤ ((Q.card : ℕ) : ℝ) := by
                exact_mod_cast Finset.card_image_le
              have hcard2 : ((Q.card : ℕ) : ℝ) ≤
                  ((∏ j ∈ Finset.range T.leaves,
                    treeBound k Mstate s N b Ca L₀ T j : ℕ) : ℝ) := by
                exact_mod_cast hQcard
              have hprod := treeBound_prod_le (k := k) (M := Mstate) (s := s) (N := N)
                (b := b) (Ca := Ca) (L0 := L₀) (T := T) hs hNpos hN1 hbpos hb_ge hMstate
              have hbase1 : (1 : ℝ) ≤ transConst k Ca L₀ * (2 : ℝ) ^ (12 * k) := by
                simpa [Bcode] using hBcode_ge1
              have hpow_le : (transConst k Ca L₀ * (2 : ℝ) ^ (12 * k)) ^ T.leaves ≤
                  (transConst k Ca L₀ * (2 : ℝ) ^ (12 * k)) ^ Kmax :=
                pow_le_pow_right₀ hbase1 hTK
              have hprod_le : (8 * Mstate + 4) ^ (6 * k) * N ^ (9 * k) *
                    (transConst k Ca L₀ * (2 : ℝ) ^ (12 * k)) ^ T.leaves ≤
                  (8 * Mstate + 4) ^ (6 * k) * N ^ (9 * k) *
                    (transConst k Ca L₀ * (2 : ℝ) ^ (12 * k)) ^ Kmax := by
                exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
              have hprod' := hprod.trans hprod_le
              calc ((Qlist.card : ℕ) : ℝ) ≤ ((Q.card : ℕ) : ℝ) := hcard1
                _ ≤ ((∏ j ∈ Finset.range T.leaves,
                    treeBound k Mstate s N b Ca L₀ T j : ℕ) : ℝ) := hcard2
                _ ≤ Pbound := by
                    simpa [Pbound, Cinit, Bcode] using hprod'
          · refine ⟨∅, ?_, ?_⟩
            · intro x hx
              exact absurd ⟨x, hx⟩ hc
            · simpa using hPbound_nonneg
        choose P hPusing using hPpoint
        have hPcov : ∀ c x, codeOf x = c → tokenListOfCode c x ∈ P c :=
          fun c => (hPusing c).1
        have hPcard : ∀ c, ((P c).card : ℝ) ≤ Pbound :=
          fun c => (hPusing c).2
        exact ⟨P, hPcov, hPcard⟩
      obtain ⟨P, hPcov, hPcard⟩ := hP
      let records : Finset (Code × List (StateToken k)) :=
        Finset.univ.biUnion (fun c : Code => (P c).image (fun l => (c, l)))
      let M : ℕ := records.card
      let chooseRep : Code → List (StateToken k) → Cls := fun c l =>
        if h : ∃ x : Cls, codeOf x = c ∧ tokenListOfCode c x = l then
          Classical.choose h
        else defaultTG
      have chooseRep_spec : ∀ (c : Code) (l : List (StateToken k))
          (h : ∃ x : Cls, codeOf x = c ∧ tokenListOfCode c x = l),
          codeOf (chooseRep c l) = c ∧ tokenListOfCode c (chooseRep c l) = l := by
        intro c l h
        dsimp [chooseRep]
        rw [dif_pos h]
        exact Classical.choose_spec h
      let repOfRecord : ↥records → Cls := fun r => chooseRep r.1.1 r.1.2
      let reps : Fin M → TestGroup k := fun r =>
        (repOfRecord ((Finset.equivFin records).symm r)).val
      refine ⟨M, reps, ?_, ?_, ?_⟩
      · have hrecords_card : (M : ℝ) ≤ (Fintype.card Code : ℝ) * Pbound := by
          have hcard_nat : (Finset.univ.biUnion
              (fun c : Code => (P c).image (fun l => (c, l)))).card ≤
              ∑ c : Code, (P c).card := by
            calc _ ≤ ∑ c ∈ Finset.univ,
                  ((P c).image (fun l => (c, l))).card := Finset.card_biUnion_le
              _ ≤ ∑ c ∈ Finset.univ, (P c).card := by
                  apply Finset.sum_le_sum
                  intro c hc
                  exact Finset.card_image_le
              _ = ∑ c : Code, (P c).card := by simp
          have hcard_real : ((Finset.univ.biUnion
              (fun c : Code => (P c).image (fun l => (c, l)))).card : ℝ) ≤
              ((∑ c : Code, (P c).card : ℕ) : ℝ) := by
            exact_mod_cast hcard_nat
          have hsum_real : ((∑ c : Code, (P c).card : ℕ) : ℝ) ≤
              (Fintype.card Code : ℝ) * Pbound := by
            rw [Nat.cast_sum]
            calc (∑ c : Code, ((P c).card : ℝ)) ≤ ∑ c : Code, Pbound := by
                  apply Finset.sum_le_sum
                  intro c hc
                  exact hPcard c
              _ = (Fintype.card Code : ℝ) * Pbound := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [M, records]
          exact hcard_real.trans hsum_real
        have hCode_card : Fintype.card Code = Kmax * 2 ^ (2 * Kmax) := by
          dsimp [Code]
          simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        have hKmax_bound : (Kmax : ℝ) ≤ CK * (Real.log N + δ⁻¹) := by
          have hD_bound : (D : ℝ) ≤ CD * Real.log N := by
            have h := dyadicDepth_le_log_bound (N := N) (CB := CB) hN3 hCB
            simpa [D, CD] using h
          have hD1_bound : (D : ℝ) + 1 ≤ (CD + 1) * Real.log N := by
            have h1 : (1 : ℝ) ≤ Real.log N := hlogN
            have hCDnn : 0 ≤ CD := hCD_pos.le
            nlinarith [hD_bound, h1, hCDnn]
          have hR_le : R ≤ (1 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1)) * Real.log N +
              4 * δ⁻¹ := by
            dsimp [R]
            rw [div_eq_mul_inv]
            have hCbad_nn : (0 : ℝ) ≤ (Cbad : ℝ) := Nat.cast_nonneg Cbad
            have hlogN1 : (1 : ℝ) ≤ Real.log N := hlogN
            nlinarith [hD1_bound, hlogN1, hA0, hCbad_nn]
          have hR1_le : R + 1 ≤ CK * (Real.log N + δ⁻¹) := by
            have hδinv_nn : 0 ≤ δ⁻¹ := by positivity
            have hCbad_nn : (0 : ℝ) ≤ (Cbad : ℝ) := Nat.cast_nonneg Cbad
            have hCD1_nn : 0 ≤ CD + 1 := by linarith [hCD_pos]
            have hstep1 : R + 1 ≤ (2 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1)) *
                Real.log N + 4 * δ⁻¹ := by
              nlinarith [hR_le, hlogN]
            have hcoeff_nn : 0 ≤ 2 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1) := by
              positivity
            have hstep2 : (2 + 2 * A0 + 2 * (Cbad : ℝ) * (CD + 1)) * Real.log N +
                4 * δ⁻¹ ≤ CK * (Real.log N + δ⁻¹) := by
              dsimp [CK]
              nlinarith [hlogN, hδinv_nn, hcoeff_nn]
            exact hstep1.trans hstep2
          have hKmax_le_R1 : (Kmax : ℝ) ≤ R + 1 := by
            have h := Nat.ceil_lt_add_one (show 0 ≤ R by linarith [hR_ge1])
            have h' : (Kmax : ℝ) < R + 1 := by simpa [Kmax] using h
            exact le_of_lt h'
          exact hKmax_le_R1.trans hR1_le
        have hM_le1 : (M : ℝ) ≤ (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) *
            (Cinit * N ^ (9 * k) * Bcode ^ Kmax) := by
          have h := hrecords_card
          rw [hCode_card] at h
          have hcast : ((Kmax * 2 ^ (2 * Kmax) : ℕ) : ℝ) =
              (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) := by
            push_cast
            ring
          rw [hcast] at h
          dsimp [Pbound] at h
          exact h
        have hKexp : (Kmax : ℝ) ≤ Real.exp (Kmax : ℝ) := by
          have h := Real.add_one_le_exp (Kmax : ℝ)
          linarith
        have hA2exp : (2 : ℝ) ^ (2 * Kmax) =
            Real.exp ((2 * Kmax : ℕ) * Real.log 2) := by
          conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [← Real.exp_natCast_mul]
        have hA4exp : N ^ (9 * k) = Real.exp ((9 * k : ℕ) * Real.log N) := by
          conv_lhs => rw [← Real.exp_log hNpos]
          rw [← Real.exp_natCast_mul]
        have hCinit_le_exp : Cinit ≤ Real.exp CinitLog := by
          have hlog : Real.log Cinit ≤ CinitLog := le_max_right _ _
          have h := Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log hCinit_pos] at h
        have hBpow_le_exp : Bcode ^ Kmax ≤ Real.exp ((Kmax : ℝ) * BLog) := by
          have hlog : Real.log Bcode ≤ BLog := le_max_right _ _
          have hpow_eq : Bcode ^ Kmax = Real.exp ((Kmax : ℝ) * Real.log Bcode) := by
            conv_lhs => rw [← Real.exp_log hBcode_pos]
            rw [← Real.exp_natCast_mul]
          rw [hpow_eq]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg Kmax))
        have hprod_le_exp : (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) *
            (Cinit * N ^ (9 * k) * Bcode ^ Kmax) ≤
            Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) *
              (Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
                Real.exp ((Kmax : ℝ) * BLog)) := by
          have hA12 : (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) ≤
              Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) := by
            rw [hA2exp]
            exact mul_le_mul_of_nonneg_right hKexp (Real.exp_pos _).le
          have hA345 : Cinit * N ^ (9 * k) * Bcode ^ Kmax ≤
              Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
                Real.exp ((Kmax : ℝ) * BLog) := by
            have h34 : Cinit * N ^ (9 * k) ≤
                Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) := by
              rw [hA4exp]
              exact mul_le_mul hCinit_le_exp (le_refl _) (by positivity)
                (Real.exp_pos _).le
            exact mul_le_mul h34 hBpow_le_exp (by positivity) (by positivity)
          exact mul_le_mul hA12 hA345 (by positivity) (by positivity)
        have hcombine :
            Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) *
              (Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
                Real.exp ((Kmax : ℝ) * BLog)) =
            Real.exp ((Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2 + CinitLog +
              (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog) := by
          have h12 : Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) =
              Real.exp ((Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2) := by
            rw [← Real.exp_add]
          have h345 : Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
              Real.exp ((Kmax : ℝ) * BLog) =
              Real.exp (CinitLog + (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog) := by
            rw [← Real.exp_add, ← Real.exp_add]
          rw [h12, h345, ← Real.exp_add]
          congr 1
          ring
        have hM_le_exp_sum : (M : ℝ) ≤ Real.exp ((Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2 +
            CinitLog + (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog) := by
          calc (M : ℝ) ≤ (Kmax : ℝ) * (2 : ℝ) ^ (2 * Kmax) *
                (Cinit * N ^ (9 * k) * Bcode ^ Kmax) := hM_le1
            _ ≤ Real.exp (Kmax : ℝ) * Real.exp ((2 * Kmax : ℕ) * Real.log 2) *
                (Real.exp CinitLog * Real.exp ((9 * k : ℕ) * Real.log N) *
                  Real.exp ((Kmax : ℝ) * BLog)) := hprod_le_exp
            _ = Real.exp ((Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2 + CinitLog +
                (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog) := hcombine
        let S : ℝ := (Kmax : ℝ) + (2 * Kmax : ℕ) * Real.log 2 + CinitLog +
          (9 * k : ℕ) * Real.log N + (Kmax : ℝ) * BLog
        have hS_le : S ≤ Cexp * (Real.log N + δ⁻¹) := by
          have hX_nn : 0 ≤ Real.log N + δ⁻¹ := by linarith [hlogN, hδinv]
          have hX_ge1 : 1 ≤ Real.log N + δ⁻¹ := by linarith [hlogN, hδinv]
          have hlogN_le : Real.log N ≤ Real.log N + δ⁻¹ := by linarith [hδinv]
          have hlog2_nn : 0 ≤ Real.log 2 :=
            (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
          have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : S ≤ (CinitLog + (BLog + 1 + 2 * Real.log 2) * CK + 9 * (k : ℝ)) *
              (Real.log N + δ⁻¹) := by
            have hcoef_nn : 0 ≤ 1 + 2 * Real.log 2 + BLog := by positivity
            have hKcoef : (1 + 2 * Real.log 2 + BLog) * (Kmax : ℝ) ≤
                (1 + 2 * Real.log 2 + BLog) * (CK * (Real.log N + δ⁻¹)) :=
              mul_le_mul_of_nonneg_left hKmax_bound hcoef_nn
            have hC : CinitLog ≤ CinitLog * (Real.log N + δ⁻¹) := by
              nlinarith [hCinitLog_nn, hX_ge1]
            have h9 : 9 * (k : ℝ) * Real.log N ≤
                9 * (k : ℝ) * (Real.log N + δ⁻¹) := by
              have hk9 : 0 ≤ 9 * (k : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left hlogN_le hk9
            have h2K : ((2 * Kmax : ℕ) : ℝ) = 2 * (Kmax : ℝ) := by
              push_cast
              ring
            have h9k : ((9 * k : ℕ) : ℝ) = 9 * (k : ℝ) := by
              push_cast
              ring
            dsimp [S]
            rw [h2K, h9k]
            nlinarith [hKcoef, hC, h9, hBLog_nn, hlog2_nn, hX_nn]
          have h2 : (CinitLog + (BLog + 1 + 2 * Real.log 2) * CK + 9 * (k : ℝ)) =
              Cexp0 := rfl
          have h3 : Cexp0 ≤ Cexp := hCexp0_le
          calc S ≤ Cexp0 * (Real.log N + δ⁻¹) := by simpa [h2] using h1
            _ ≤ Cexp * (Real.log N + δ⁻¹) := mul_le_mul_of_nonneg_right h3 hX_nn
        exact hM_le_exp_sum.trans (Real.exp_le_exp.mpr hS_le)
      · intro r
        exact (repOfRecord ((Finset.equivFin records).symm r)).property
      · intro TG hTG
        let x : Cls := ⟨TG, hTG⟩
        let c : Code := codeOf x
        let l : List (StateToken k) := tokenListOfCode c x
        have hlP : l ∈ P c := hPcov c x rfl
        have hmem : (c, l) ∈ records := by
          dsimp [records]
          refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ?_⟩
          exact Finset.mem_image.mpr ⟨l, hlP, rfl⟩
        let r0 : ↥records := ⟨(c, l), hmem⟩
        let r : Fin M := (Finset.equivFin records) r0
        let y : Cls := chooseRep c l
        have hchoose : codeOf (chooseRep c l) = c ∧
            tokenListOfCode c (chooseRep c l) = l :=
          chooseRep_spec c l ⟨x, rfl, rfl⟩
        have hycode : codeOf y = c := hchoose.1
        have hylist : tokenListOfCode c y = l := hchoose.2
        have hrep_eq : reps r = y.val := by
          have hsymm : (Finset.equivFin records).symm r = r0 := by
            dsimp [r]
            exact (Finset.equivFin records).symm_apply_apply r0
          dsimp [reps, repOfRecord, y]
          rw [hsymm]
        have hReferenceCode : codeOf (reference c) = c := reference_code c ⟨x, rfl⟩
        let Tref : DyadicTree := treeOf (reference c)
        have hTreeX : treeOf x = Tref := by
          have hcodeeq : codeOfTree (treeOf x) Kmax (hLeafBound x) =
              codeOfTree (treeOf (reference c)) Kmax (hLeafBound (reference c)) := by
            have h1 : codeOf x = codeOf (reference c) := by
              rw [show codeOf x = c from rfl, hReferenceCode]
            simpa [codeOf] using h1
          exact tree_eq_of_code_eq (hLeafBound x) (hLeafBound (reference c)) hcodeeq
        have hTreeY : treeOf y = Tref := by
          have hcodeeq : codeOfTree (treeOf y) Kmax (hLeafBound y) =
              codeOfTree (treeOf (reference c)) Kmax (hLeafBound (reference c)) := by
            have h1 : codeOf y = codeOf (reference c) := by
              rw [hycode, hReferenceCode]
            simpa [codeOf] using h1
          exact tree_eq_of_code_eq (hLeafBound y) (hLeafBound (reference c)) hcodeeq
        have hlist_eq : tokenListOfCode c y = tokenListOfCode c x := by
          rw [hylist]
        have htok_eq : ∀ i : Fin Tref.leaves,
            treeToken Tref s N b y.val i = treeToken Tref s N b x.val i := by
          intro i
          have hfun : (fun i : Fin Tref.leaves => treeToken Tref s N b y.val i) =
              (fun i : Fin Tref.leaves => treeToken Tref s N b x.val i) := by
            apply List.ofFn_inj.mp
            simpa [tokenListOfCode, Tref] using hlist_eq
          exact congrFun hfun i
        have hcover_x : ∀ t ∈ Icc 0 s,
            ∃ p ∈ goodDyadicLeaves (x.val) δ D, t ∈ dyadInterval s p.1 p.2 := by
          intro t ht
          have hsx := hsx_all x
          have hNx : (x.val).N = N := x.property.1
          have hδ1x : (x.val).N⁻¹ ≤ δ := by simpa [hNx] using hδ1
          have hLx : (x.val).L₀ = L₀ := x.property.2.2.1
          have hBadX : ∀ m : ℕ,
              (((x.val).t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + (x.val).L₀) ≤ 1 / 2) →
              (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval (x.val) m j)).card ≤
                Cbad := by
            intro m hm
            exact hCbad_class x m (by simpa [hLx] using hm)
          have hprops := goodDyadicLeaves_props (k := k) (TG := x.val) (δ := δ) (CB := CB)
            (hs := hsx) (hδ1 := hδ1x) (hδ2 := hδ2) (hCB := hCB)
            (hBbound := hBbound_all x) (Cbad := Cbad) (hBad := hBadX)
          rcases hprops with ⟨h1, h2, h3, hcover, hcard, h6⟩
          have htx : (x.val).t₁ = s := x.property.2.1
          have hDx : D = dyadicDepth (x.val).N CB := by
            dsimp [D]
            rw [hNx]
          have ht' : t ∈ Icc 0 (x.val).t₁ := by simpa [htx] using ht
          rcases hcover t ht' with ⟨p, hp, htp⟩
          refine ⟨p, ?_, ?_⟩
          · have hp' : p ∈ goodDyadicLeaves (x.val) δ (dyadicDepth (x.val).N CB) := hp
            simpa [hDx] using hp'
          · have htp' : t ∈ dyadInterval (x.val).t₁ p.1 p.2 := htp
            simpa [htx] using htp'
        have hleaf_index : ∀ t ∈ Icc 0 s, ∃ i : Fin Tref.leaves,
            t ∈ Icc (dyadicLeft s (DyadicTree.leafAt Tref i).1 (DyadicTree.leafAt Tref i).2)
              (dyadicRight s (DyadicTree.leafAt Tref i).1 (DyadicTree.leafAt Tref i).2) := by
          intro t ht
          rcases hcover_x t ht with ⟨p, hp, htp⟩
          have hsx := hsx_all x
          have hleaves_eq : (adaptiveLeaves (x.val) δ D 0 0).toFinset =
              goodDyadicLeaves (x.val) δ D := by
            have hsub := adaptiveLeaves_toFinset_eq_goodSubLeaves (x.val) (δ := δ) hsx
              (hDgood := hDgood_all x) D 0 0 (by simp) (by simp) (Or.inl rfl)
            rw [hsub]
            exact goodSubLeaves_root (x.val) hsx D
          have hp_adaptive : p ∈ (adaptiveLeaves (x.val) δ D 0 0).toFinset := by
            rw [hleaves_eq]
            exact hp
          have hp_list : p ∈ adaptiveLeaves (x.val) δ D 0 0 :=
            List.mem_toFinset.mp hp_adaptive
          have hleaves_Tref : adaptiveLeaves (x.val) δ D 0 0 =
              DyadicTree.leafPositions Tref 0 0 := by
            have h := adaptiveLeaves_eq_leafPositions (x.val) δ D 0 0
            rw [h]
            rw [show adaptiveTree (x.val) δ D 0 0 = Tref from hTreeX]
          have hp_Tref : p ∈ DyadicTree.leafPositions Tref 0 0 := by
            rwa [hleaves_Tref] at hp_list
          rcases List.mem_iff_get.mp hp_Tref with ⟨i0, hi0⟩
          let i : Fin Tref.leaves := ⟨i0.1, by
              have hlen : (DyadicTree.leafPositions Tref 0 0).length = Tref.leaves :=
                DyadicTree.leafPositions_length Tref 0 0
              rw [← hlen]
              exact i0.2⟩
          refine ⟨i, ?_⟩
          have hleafAt : DyadicTree.leafAt Tref i = p := by
            simpa [DyadicTree.leafAt, i] using hi0
          have htp' : t ∈ dyadInterval s (DyadicTree.leafAt Tref i).1
              (DyadicTree.leafAt Tref i).2 := by
            simpa [hleafAt] using htp
          rw [dyadInterval_eq_Icc_dyadic] at htp'
          exact htp'
        have hleaf_close : ∀ i : Fin Tref.leaves,
            (∀ j : Fin k, ∀ t ∈ Icc (dyadicLeft s (DyadicTree.leafAt Tref i).1
                (DyadicTree.leafAt Tref i).2)
                (dyadicRight s (DyadicTree.leafAt Tref i).1 (DyadicTree.leafAt Tref i).2),
              ‖y.val.x j t - x.val.x j t‖ ≤ C * δ * b) ∧
            (∀ j : Fin k, ∀ t ∈ Icc (dyadicLeft s (DyadicTree.leafAt Tref i).1
                (DyadicTree.leafAt Tref i).2)
                (dyadicRight s (DyadicTree.leafAt Tref i).1 (DyadicTree.leafAt Tref i).2),
              ‖y.val.v j t - x.val.v j t‖ ≤ C * b) := by
          intro i
          have htok := htok_eq i
          have hst := leaf_record_stability (k := k) hk E L₀ C₀ Emax hL₀ hC₀ hEmax hE_lip
            cls (TG₁ := y.val) (TG₂ := x.val) (b := b) (N := N) (s := s) (δ := δ)
            (CB := CB) (Ca := Ca) (D := D) (T := Tref)
            hs hN3 hδ1 hδ2 hbpos hCB hCa_ge
            (hBbound_all y) (hBbound_all x)
            (hDgood_all y) (hDgood_all x)
            hTreeY hTreeX y.property x.property i htok
          exact hst
        refine ⟨r, ?_, ?_⟩
        · intro j t ht
          rcases hleaf_index t ht with ⟨i, hti⟩
          have hclose := (hleaf_close i).1 j t hti
          rw [hrep_eq]
          simpa [x, norm_sub_rev] using hclose
        · intro j t ht
          rcases hleaf_index t ht with ⟨i, hti⟩
          have hclose := (hleaf_close i).2 j t hti
          rw [hrep_eq]
          simpa [x, norm_sub_rev] using hclose
    · refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
      · positivity
      · intro r
        exact Fin.elim0 r
      · intro TG hTG
        exact absurd ⟨TG, hTG⟩ hClass

end Section1
end CoulombR3
