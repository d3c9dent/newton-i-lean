import NewtonI.Parameters.Choice
import NewtonI.Diagonal.Bags
import NewtonI.Diagonal.DeepBags
import NewtonI.Outside.Proposition
import NewtonI.Append.Eventual
import NewtonI.Selection.Extract
import NewtonI.Sync.Prices
import NewtonI.Reduce.Ranks
import CoulombR3.Section3.ExternalBounds

open Filter
open scoped Topology
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

open CoulombR3.Section2 CoulombR3.Section3 Passage Local Trial Cover Series
open NewtonI.Append

/-- A family realising the fixed background at particle number `n`. -/
def Matches (bg : Background) (A : Cover.Family) (n : ℕ) : Prop :=
  A.n = n ∧ A.T = bg.T ∧ A.H = bg.H ∧ A.M = bg.M ∧
    A.D.B.Emax = bg.E ∧ A.R = bg.Rcov ∧ A.D.B.L0 = bg.L0

lemma exists_large_real {p : ℝ → Prop} (h : ∀ᶠ B : ℝ in atTop, p B) :
    ∃ B : ℝ, 1 ≤ B ∧ p B := by
  obtain ⟨B0, hB⟩ := eventually_atTop.1 h
  refine ⟨max B0 1, le_max_right _ _, hB _ (le_max_left _ _)⟩

lemma rpow_nat_nonneg (n : ℕ) (ε : ℝ) : 0 ≤ (n : ℝ) ^ ε :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-! ### Stamp numerics -/

lemma pair_penalty_le {A : Cover.Family} (R : Trial A)
    {H : (Complete A.n).Subgraph} {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hN : 1 < R.N) {a a' : Fin A.n} (hadj : H.Adj a a')
    {l : Fin (blockCount R.N)} :
    penaltyS c B (Real.log R.N) (R.pairStamp hadj l) ≤
      1 / (c ^ 2 * Real.log R.N) + 4 * Real.log R.N / B ^ 2 := by
  have hL : 0 < Real.log R.N := Real.log_pos hN
  have hcount := R.pairStamp_count hadj l
  have hvar := R.pairStamp_var hadj l
  have hvar0 := stampVariation_nonneg (R.pairStamp hadj l)
  unfold penaltyS
  rw [hcount]
  have hsq : (stampVariation (R.pairStamp hadj l)) ^ 2 ≤ 4 := by
    nlinarith
  have hden : 0 < B ^ 2 := sq_pos_of_pos hB
  have hmul : Real.log R.N * (stampVariation (R.pairStamp hadj l)) ^ 2 ≤
      Real.log R.N * 4 :=
    mul_le_mul_of_nonneg_left hsq hL.le
  have hdiv := div_le_div_of_nonneg_right hmul hden.le
  have h1 : ((1 : ℕ) : ℝ) ^ 2 / (c ^ 2 * Real.log R.N) =
      1 / (c ^ 2 * Real.log R.N) := by norm_num
  have h2 : Real.log R.N * 4 / B ^ 2 = 4 * Real.log R.N / B ^ 2 := by ring
  rw [h1]
  linarith

lemma exp_penalty_block {N c B ε pen : ℝ} (hN : 3 ≤ N) (hc : 0 < c)
    (hB : 1 ≤ B) (he : 0 < ε) (hBε : 4 / B ^ 2 < ε / 16)
    (hexp : Real.exp (1 / (c ^ 2 * Real.log N)) ≤ N ^ (ε / 16))
    (hceil : (Nat.ceil (Real.log N) : ℝ) ≤ N ^ (ε / 16))
    (hpen : pen ≤ 1 / (c ^ 2 * Real.log N) + 4 * Real.log N / B ^ 2) :
    Real.exp pen * (blockCount N : ℝ) ≤ N ^ (ε / 4) := by
  have hN1 : 1 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN1
  have hpow : 0 < N := by linarith
  have hcmp : 4 * Real.log N / B ^ 2 < (ε / 16) * Real.log N := by
    have hB2 : 0 < B ^ 2 := sq_pos_of_pos (by linarith)
    have := mul_lt_mul_of_pos_right hBε hL
    field_simp at this ⊢
    linarith
  have hexpB : Real.exp (4 * Real.log N / B ^ 2) ≤ N ^ (ε / 16) := by
    have hlt := Real.exp_lt_exp.mpr hcmp
    have hrew : Real.exp ((ε / 16) * Real.log N) = N ^ (ε / 16) := by
      rw [mul_comm, Real.rpow_def_of_pos hpow]
    exact hlt.le.trans_eq hrew
  have hsplit :
      Real.exp pen ≤
        Real.exp (1 / (c ^ 2 * Real.log N)) *
          Real.exp (4 * Real.log N / B ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hpen
  have hmul := mul_le_mul hexp hexpB (Real.exp_pos _).le (Real.rpow_nonneg hpow.le _)
  have hprod :
      Real.exp pen * (Nat.ceil (Real.log N) : ℝ) ≤
        N ^ (ε / 16) * N ^ (ε / 16) * N ^ (ε / 16) := by
    have := mul_le_mul (hsplit.trans hmul) hceil (Nat.cast_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hpow.le _) (Real.rpow_nonneg hpow.le _))
    exact this.trans_eq (by ring)
  have hblock : (blockCount N : ℝ) = (Nat.ceil (Real.log N) : ℝ) := rfl
  rw [hblock]
  refine hprod.trans ?_
  have hsum : N ^ (ε / 16) * N ^ (ε / 16) * N ^ (ε / 16) = N ^ (3 * ε / 16) := by
    rw [← Real.rpow_add hpow, ← Real.rpow_add hpow]
    congr 1
    ring
  rw [hsum]
  exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)

lemma stamp_implies_deep {N δ ε w stamp : ℝ} (hN : 1 < N)
    (hδ : δ ≤ ε / 4) (hstamp : stamp ≤ N ^ (ε / 4))
    (hhigh : N ^ (1 - ε / 2) ≤ w) :
    stamp * N ^ (1 + δ - ε) ≤ w := by
  have hpow : 0 < N := by linarith
  have hle : stamp * N ^ (1 + δ - ε) ≤ N ^ (ε / 4) * N ^ (1 + δ - ε) :=
    mul_le_mul_of_nonneg_right hstamp (Real.rpow_nonneg hpow.le _)
  have hadd : N ^ (ε / 4) * N ^ (1 + δ - ε) = N ^ (1 + δ - 3 * ε / 4) := by
    rw [← Real.rpow_add hpow]
    congr 1
    ring
  have hexp : 1 + δ - 3 * ε / 4 ≤ 1 - ε / 2 := by linarith
  exact (hle.trans_eq hadd).trans
    ((Real.rpow_le_rpow_of_exponent_le hN.le hexp).trans hhigh)

/-! ### Eventual scalar bounds -/

lemma eventually_boost (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ (n : ℝ) ^ ε := by
  have h := (isLittleO_log_rpow_atTop hε).bound (inv_pos.mpr hC)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop 3] with n hn h3
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 3) h3)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hr : 0 ≤ (n : ℝ) ^ ε := rpow_nat_nonneg n ε
  simp only [Real.norm_eq_abs, abs_of_pos hlog, abs_of_nonneg hr] at hn
  have := (le_inv_mul_iff₀ hC).mp hn
  linarith

lemma eventually_extraConst (k κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, extraConst k ≤ (n : ℝ) ^ κ :=
  ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (extraConst k))

lemma eventually_ceil_log (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Nat.ceil (Real.log n) : ℝ) ≤ (n : ℝ) ^ ε := by
  have h := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop 3,
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with n hn h3 hpow
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 3) h3)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hr : 0 ≤ (n : ℝ) ^ ε := rpow_nat_nonneg n ε
  simp only [Real.norm_eq_abs, abs_of_pos hlog, abs_of_nonneg hr] at hn
  have hceil : (Nat.ceil (Real.log n) : ℝ) ≤ Real.log n + 1 :=
    (Nat.ceil_lt_add_one hlog.le).le
  have hpow' : (2 : ℝ) ≤ (n : ℝ) ^ ε := hpow
  have hhalf : Real.log n ≤ (n : ℝ) ^ ε / 2 := by linarith
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ ε / 2 := by linarith
  linarith

lemma eventually_exp_small (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (1 / (c ^ 2 * Real.log n)) ≤ (n : ℝ) ^ ε := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  filter_upwards [eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 (1 / c ^ 2))),
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (Real.exp 1))] with n h3 hlog hpow
  have hlog1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlog
  have hlogc : 1 / c ^ 2 ≤ Real.log n := le_trans (le_max_right _ _) hlog
  have hden : 1 ≤ c ^ 2 * Real.log n := by
    have := mul_le_mul_of_nonneg_left hlogc hc2.le
    have : c ^ 2 * (1 / c ^ 2) = 1 := by field_simp
    linarith
  have : 1 / (c ^ 2 * Real.log n) ≤ 1 := (div_le_one (by positivity)).mpr hden
  exact (Real.exp_le_exp.mpr this).trans hpow

lemma eventually_inv_log (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ 100 * c * Real.log n := by
  filter_upwards
    [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 / (100 * c)))] with n hlog
  have hlog' : 1 / (100 * c) ≤ Real.log n := hlog
  have hc100 : 0 < 100 * c := by positivity
  have := (div_le_iff₀ hc100).mp hlog'
  linarith [mul_comm (Real.log n) (100 * c)]

lemma eventually_ceil_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ Nat.ceil (c * Real.log n),
      (m : ℝ) ≤ 2 * c * Real.log n ∧
        1 + m ≤ Nat.floor (300 * c * Real.log n) := by
  filter_upwards [eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 / c))] with n h3 hlog
  intro m hm
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 3) h3)
  have hL : 0 < Real.log n := Real.log_pos hn1
  have hceil : (Nat.ceil (c * Real.log n) : ℝ) ≤ c * Real.log n + 1 :=
    (Nat.ceil_lt_add_one (mul_pos hc hL).le).le
  have hm' : (m : ℝ) ≤ Nat.ceil (c * Real.log n) := Nat.cast_le.mpr hm
  have hlog' : 2 / c ≤ Real.log n := hlog
  have htwo : (2 : ℝ) ≤ c * Real.log n := by
    have := (div_le_iff₀ hc).mp hlog'
    linarith [mul_comm (Real.log n) c]
  constructor
  · linarith
  · have hreal : ((1 + m : ℕ) : ℝ) ≤ 300 * c * Real.log n := by
      push_cast
      linarith
    exact Nat.le_floor hreal

lemma eventually_blockCount_pos :
    ∀ᶠ n : ℕ in atTop, 0 < blockCount (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 3] with n h3
  have : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 3) h3)
  exact Nat.ceil_pos.mpr (Real.log_pos this)

lemma eventually_scheme_size (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      Nat.ceil (c * Real.log n) + R ≤ 200 * blockCount (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 3,
    ((Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((R : ℝ) + 2))] with n h3 hlog
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 3) h3)
  have hL : 0 < Real.log n := Real.log_pos hn1
  have hlog' : (R : ℝ) + 2 ≤ Real.log n := hlog
  have hceil : (Nat.ceil (c * Real.log n) : ℝ) ≤ c * Real.log n + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hc.le hL.le)).le
  have hblock : (blockCount (n : ℝ) : ℝ) = (Nat.ceil (Real.log n) : ℝ) := rfl
  have hlogc : (Nat.ceil (Real.log n) : ℝ) ≥ Real.log n := Nat.le_ceil _
  have : (Nat.ceil (c * Real.log n) : ℝ) + R ≤
      200 * (blockCount (n : ℝ) : ℝ) := by
    rw [hblock]
    have : c * Real.log n + 1 + R ≤ 200 * Real.log n := by
      have : c * Real.log n ≤ Real.log n :=
        mul_le_of_le_one_left hL.le hc1
      linarith
    linarith [hceil, hlogc]
  exact_mod_cast this

lemma Scale.mono_C {K R L : ℕ} {δ N c B C C' α ε : ℝ}
    (h : Scale K R L δ N c B C α ε) (hC' : 0 ≤ C') (hle : C' ≤ C) :
    Scale K R L δ N c B C' α ε :=
  ⟨h.growth, h.pos, h.large, hC', h.eps, h.unit, h.rank, h.fall, h.short,
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg B)).trans h.stamps,
    (by
      have h1 : C' + 68 * (R + 1 : ℝ) ≤ C + 68 * (R + 1 : ℝ) := by linarith
      have hB : 0 ≤ B := h.large.le
      have hleft :
          200 * B * (C' + 68 * (R + 1 : ℝ)) + (C' + 68 * (R + 1 : ℝ)) ^ 2 ≤
            200 * B * (C + 68 * (R + 1 : ℝ)) + (C + 68 * (R + 1 : ℝ)) ^ 2 := by
        gcongr
      exact hleft.trans h.join),
    h.count⟩

lemma Scale.mono_eps {K R L : ℕ} {δ N c B C α ε ε' : ℝ}
    (h : Scale K R L δ N c B C α ε) (hle : ε ≤ ε') :
    Scale K R L δ N c B C α ε' :=
  ⟨h.growth, h.pos, h.large, h.cost, h.eps.trans_le hle, h.unit,
    fun j => (h.rank j).trans (by linarith),
    fun j hj => (h.fall j hj).trans (by linarith),
    h.short, h.stamps.trans hle,
    h.join.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)),
    h.count.trans (Real.rpow_le_rpow_of_exponent_le h.growth.le hle)⟩

lemma factWeight_of_sums {N c C₈ A₀ T ε : ℝ} {R : ℕ}
    (_hN : 1 < N) (hC8 : 0 ≤ C₈) (hA : 0 ≤ A₀) (hL : 0 ≤ Real.log N) (hT : 0 ≤ T)
    (hsum : (∑ i ∈ Finset.Icc 1 ⌈c * Real.log N⌉₊,
      extWeightB R C₈ 1 A₀ (Real.log N) c T i) ≤ N ^ ε)
    (hlast : extWeightB R C₈ 1 A₀ (Real.log N) c T ⌈c * Real.log N⌉₊ ≤
      N ^ (-40 : ℝ)) :
    ∀ n ∈ Finset.Icc 1 ⌈c * Real.log N⌉₊,
      extWeightB R C₈ 1 A₀ (Real.log N) c T n ≤
        N ^ (if ⌈c * Real.log N⌉₊ ≤ n then (-40 : ℝ) else ε) := by
  intro n hn
  have hnn : ∀ i, 0 ≤ extWeightB R C₈ 1 A₀ (Real.log N) c T i :=
    fun i => extWeightB_nonneg R hC8 (by norm_num) hA hL hT i
  split_ifs with hle
  · have : n = ⌈c * Real.log N⌉₊ :=
      le_antisymm (Finset.mem_Icc.mp hn).2 hle
    simpa [this] using hlast
  · have hmem : n ∈ Finset.Icc 1 ⌈c * Real.log N⌉₊ := hn
    have := Finset.single_le_sum (fun i _ => hnn i) hmem
    exact this.trans hsum

lemma eventually_pow_two (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε :=
  ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2)

lemma eventually_scheme_count (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (4 : ℝ) * (Nat.ceil (c * Real.log n) : ℝ) ≤ (n : ℝ) ^ ε := by
  have h := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 / (8 * c) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop 3,
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 8)] with n hn h3 hpow
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 3) h3)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hr : 0 ≤ (n : ℝ) ^ ε := rpow_nat_nonneg n ε
  simp only [Real.norm_eq_abs, abs_of_pos hlog, abs_of_nonneg hr] at hn
  have hceil : (Nat.ceil (c * Real.log n) : ℝ) ≤ c * Real.log n + 1 :=
    (Nat.ceil_lt_add_one (mul_pos hc hlog).le).le
  have hlogb : Real.log n ≤ (n : ℝ) ^ ε / (8 * c) := by
    have hmul : (8 * c) * Real.log n ≤ (n : ℝ) ^ ε := by
      have := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ 8 * c by positivity)
      field_simp [ne_of_gt hc] at this
      linarith
    exact (le_div_iff₀ (show (0 : ℝ) < 8 * c by positivity)).mpr (by
      linarith [hmul])
  have : c * Real.log n ≤ (n : ℝ) ^ ε / 8 := by
    have := mul_le_mul_of_nonneg_left hlogb hc.le
    field_simp [ne_of_gt hc] at this ⊢
    linarith
  have hpow' : (8 : ℝ) ≤ (n : ℝ) ^ ε := hpow
  linarith

lemma eventually_absorb_pos (δ ε : ℝ) (_hδ : 0 ≤ δ) (_hε : 0 < ε)
    (hsum : 1 + δ + 3 * ε < 2) :
    ∀ᶠ n : ℕ in atTop,
      1 + (n : ℝ) ^ (1 + δ + 3 * ε) ≤ (n : ℝ) ^ (2 : ℝ) / 2 := by
  have hgap : 0 < 2 - (1 + δ + 3 * ε) := by linarith
  filter_upwards [eventually_ge_atTop 4,
    ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4)] with n h4 hpow
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) h4)
  have hnpos : (0 : ℝ) < n := by positivity
  have hinv : (n : ℝ) ^ (1 + δ + 3 * ε - 2) =
      ((n : ℝ) ^ (2 - (1 + δ + 3 * ε)))⁻¹ := by
    rw [← Real.rpow_neg hnpos.le]
    congr 1
    ring
  have hsmall : (n : ℝ) ^ (1 + δ + 3 * ε - 2) ≤ 1 / 4 := by
    rw [hinv]
    have h4' : (4 : ℝ) ≤ (n : ℝ) ^ (2 - (1 + δ + 3 * ε)) := hpow
    exact ((inv_le_inv₀ (by positivity) (by positivity)).mpr h4').trans (by norm_num)
  have hmain : (n : ℝ) ^ (1 + δ + 3 * ε) ≤ (n : ℝ) ^ (2 : ℝ) / 4 := by
    have hratio :
        (n : ℝ) ^ (1 + δ + 3 * ε) =
          (n : ℝ) ^ (1 + δ + 3 * ε - 2) * (n : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    rw [hratio]
    have := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hnpos.le (2 : ℝ))
    convert this using 1
    ring
  have hN2 : (8 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast h4
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this 2
    have h16 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by
      norm_num at this
      exact this
    simpa [Real.rpow_two] using (le_trans (by norm_num : (8 : ℝ) ≤ 16) h16)
  linarith

lemma eventually_absorb_ret (ε μ : ℝ) (hε : 0 < ε) (hμ : 0 < μ)
    (hεμ : ε < μ / 100) (hμ26 : μ < 26) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (4 * ε - μ) + (n : ℝ) ^ (-13 : ℝ) ≤ (n : ℝ) ^ (-μ / 2) := by
  have hgap1 : 0 < μ / 2 - 4 * ε := by linarith
  have hgap2 : 0 < 13 - μ / 2 := by linarith
  filter_upwards [eventually_ge_atTop 4,
    ((tendsto_rpow_atTop hgap1).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2),
    ((tendsto_rpow_atTop hgap2).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with n h4 h1 h2
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) h4)
  have hnpos : (0 : ℝ) < n := by positivity
  have hA : (n : ℝ) ^ (4 * ε - μ) ≤ (n : ℝ) ^ (-μ / 2) / 2 := by
    have hrew : (n : ℝ) ^ (4 * ε - μ) =
        (n : ℝ) ^ (4 * ε - μ / 2) * (n : ℝ) ^ (-μ / 2) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have hinv : (n : ℝ) ^ (4 * ε - μ / 2) =
        ((n : ℝ) ^ (μ / 2 - 4 * ε))⁻¹ := by
      rw [← Real.rpow_neg hnpos.le]
      congr 1
      ring
    have hsmall : (n : ℝ) ^ (4 * ε - μ / 2) ≤ 1 / 2 := by
      rw [hinv]
      exact ((inv_le_inv₀ (by positivity) (by positivity)).mpr h1).trans (by norm_num)
    rw [hrew]
    have := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hnpos.le (-μ / 2))
    exact this.trans_eq (by ring)
  have hB : (n : ℝ) ^ (-13 : ℝ) ≤ (n : ℝ) ^ (-μ / 2) / 2 := by
    have hrew : (n : ℝ) ^ (-13 : ℝ) =
        (n : ℝ) ^ (-13 + μ / 2) * (n : ℝ) ^ (-μ / 2) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have hinv : (n : ℝ) ^ (-13 + μ / 2) =
        ((n : ℝ) ^ (13 - μ / 2))⁻¹ := by
      rw [← Real.rpow_neg hnpos.le]
      congr 1
      ring
    have hsmall : (n : ℝ) ^ (-13 + μ / 2) ≤ 1 / 2 := by
      rw [hinv]
      exact ((inv_le_inv₀ (by positivity) (by positivity)).mpr h2).trans (by norm_num)
    rw [hrew]
    have := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hnpos.le (-μ / 2))
    exact this.trans_eq (by ring)
  linarith

lemma admits_of_bounds {c ξ C A₀ : ℝ} (_hc : 0 < c) (hξ : 0 < ξ) (hC : 0 < C)
    (hA : 0 < A₀)
    (h1 : A₀ ≤ ξ * Real.exp (-12 / c) / (12 * C))
    (h2 : A₀ ≤ Real.exp (-4 / c) / C) :
    Admits c ξ (C * A₀) := by
  refine ⟨mul_nonneg hC.le hA.le, ?_, ?_⟩
  · have hscale : Series.scale c = Real.exp (-12 / c) := rfl
    rw [hscale]
    have hmul : 12 * C * A₀ ≤ ξ * Real.exp (-12 / c) := by
      have := (le_div_iff₀ (by positivity : 0 < 12 * C)).mp h1
      linarith
    exact (div_le_iff₀ hξ).mpr (by linarith)
  · have hmul : C * A₀ ≤ Real.exp (-4 / c) := by
      have := (le_div_iff₀ hC).mp h2
      linarith
    have := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (4 / c)).le
    have hrew : Real.exp (-4 / c) * Real.exp (4 / c) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    linarith

end
end NewtonI.Physical
