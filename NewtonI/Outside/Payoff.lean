import NewtonI.Outside.Bill

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Words
open CoulombR3.Section3 CoulombR3.Section3.Exterior
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) (P : Ranks) (H₀ : (Complete A.n).Subgraph)
variable (d ξ c Cdagger d₀ C a b ε α B₀ : ℝ) (M : ℕ) (deep : Bool)
variable {δtree : ℝ}
variable {k C₈ Y : ℝ}

lemma exponent_le (ha : 0 ≤ α) (he : 0 ≤ ε) (ret cut : Bool) (l : ℕ) :
    exponent ret cut l α ε ≤ 1+5*ε := by
  unfold exponent
  split_ifs <;> linarith

lemma exponent_cut (ret : Bool) (l : ℕ) :
    exponent ret true l α ε = 5*ε-20 := by
  simp [exponent]
  ring

lemma nstar_eq (hd : d = c) :
    (R.scheme S P H₀ d M ξ deep).r.n = ⌈c*Real.log R.N⌉₊ := by
  simp [scheme,rules,hd]

lemma range_le {l : ℕ} (hl : l ∈ Finset.range 2) : l ≤ 1 :=
  Nat.le_of_lt_succ (Finset.mem_range.mp hl)

lemma fact_pay (hd : d = c)
    (hfac : ∀ n ∈ Finset.Icc 1 ⌈c*Real.log R.N⌉₊,
      R.factWeight P c C₈ n ≤
        R.N^(if ⌈c*Real.log R.N⌉₊ ≤ n then (-40:ℝ) else ε))
    {n : ℕ} (hn : n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n) :
    R.factWeight P c C₈ n ≤
      R.N^(if (R.scheme S P H₀ d M ξ deep).r.n ≤ n then (-40:ℝ) else ε) := by
  have hnstar : (R.scheme S P H₀ d M ξ deep).r.n = ⌈c*Real.log R.N⌉₊ := by
    simp [scheme,rules,hd]
  rw [hnstar] at hn ⊢
  exact hfac n hn

lemma priced_pay (w : R.WordData S k Cdagger d₀)
    (tR : R.CycleData P.g P.ζ δtree a b) (tS : S.CycleData P.g P.ζ δtree a b)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hsz : (R.scheme S P H₀ d M ξ deep).r.n + P.r ≤ 200 * blockCount R.N)
    (hcst : extraConst k ≤ A.b)
    (hf : priceFits R.q (profilePower A) k d₀ ξ ε P.r M (Sync.size P.g b))
    (hC : complexity P.r M (Sync.size P.g b) ≤ C)
    (hwR : NewtonI.Outside.Scheme.Weights (R.scheme S P H₀ d M ξ deep) P.r R.N
      (R.N^P.ζ) c B₀ C α ε R.eventW R.partW)
    (hwS : NewtonI.Outside.Scheme.Weights (certScheme S R P H₀ d M ξ deep) P.r S.N
      (S.N^P.ζ) c B₀ C α ε S.eventW S.partW)
    (hF : R.marked P.ν \ H₀.edgeSet.toFinset = S.marked P.ν \ H₀.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H₀ < P.g)
    (hm : 0 < blockCount R.N) (hk : 0 ≤ k)
    (hC8 : R.wordC S k Cdagger ≤ C₈) (hL : 0 ≤ Real.log R.N)
    (hd : d = c)
    (hfac : ∀ n ∈ Finset.Icc 1 ⌈c*Real.log R.N⌉₊,
      R.factWeight P c C₈ n ≤
        R.N^(if ⌈c*Real.log R.N⌉₊ ≤ n then (-40:ℝ) else ε))
    (hN : 1 < R.N) (ha : 0 ≤ α) (hε : 0 ≤ ε)
    (ret : Bool) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n)
    (cut : Bool) {l m : ℕ} (hl : l ≤ 1) :
    ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
        (R.scheme S P H₀ d M ξ deep).priced H P.r m (R.word S k) (R.commonTime S) ≤
      ENNReal.ofReal (
        R.N^(ε-(m:ℝ)*(R.L.chi/5)+exponent ret cut l α ε) *
          R.N^(if (R.scheme S P H₀ d M ξ deep).r.n ≤ n then (-40:ℝ) else ε)) := by
  refine (R.priced_fact S P H₀ d ξ c Cdagger d₀ C a b ε α B₀ M deep w tR tS hagree hval hsz
    hcst hf hC hwR hwS hF hsmallS hm hk hC8 hL ret hn cut hl).trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : 0 ≤ R.N^(ε-(m:ℝ)*(R.L.chi/5)+exponent ret cut l α ε) :=
    Real.rpow_nonneg R.nn.le _
  exact mul_le_mul_of_nonneg_left
    (fact_pay (R:=R) (S:=S) (P:=P) (H₀:=H₀) (d:=d) (c:=c) (C₈:=C₈) (ε:=ε)
      (M:=M) (ξ:=ξ) (deep:=deep) hd hfac hn) hp

lemma slice_pay (w : R.WordData S k Cdagger d₀)
    (tR : R.CycleData P.g P.ζ δtree a b) (tS : S.CycleData P.g P.ζ δtree a b)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hsz : (R.scheme S P H₀ d M ξ deep).r.n + P.r ≤ 200 * blockCount R.N)
    (hcst : extraConst k ≤ A.b)
    (hf : priceFits R.q (profilePower A) k d₀ ξ ε P.r M (Sync.size P.g b))
    (hC : complexity P.r M (Sync.size P.g b) ≤ C)
    (hwR : NewtonI.Outside.Scheme.Weights (R.scheme S P H₀ d M ξ deep) P.r R.N
      (R.N^P.ζ) c B₀ C α ε R.eventW R.partW)
    (hwS : NewtonI.Outside.Scheme.Weights (certScheme S R P H₀ d M ξ deep) P.r S.N
      (S.N^P.ζ) c B₀ C α ε S.eventW S.partW)
    (hF : R.marked P.ν \ H₀.edgeSet.toFinset = S.marked P.ν \ H₀.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H₀ < P.g)
    (hm : 0 < blockCount R.N) (hk : 0 ≤ k)
    (hC8 : R.wordC S k Cdagger ≤ C₈) (hL : 0 ≤ Real.log R.N)
    (hd : d = c)
    (hfac : ∀ n ∈ Finset.Icc 1 ⌈c*Real.log R.N⌉₊,
      R.factWeight P c C₈ n ≤
        R.N^(if ⌈c*Real.log R.N⌉₊ ≤ n then (-40:ℝ) else ε))
    (hN : 1 < R.N) (ha : 0 ≤ α) (hε : 0 ≤ ε) (hεu : ε ≤ 1/8)
    (hM : 40 ≤ (M:ℝ)*(R.L.chi/5)) (hY : 0 ≤ Y)
    (ret : Bool) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n)
    (cut : Bool) {l : ℕ} (hl : l ∈ Finset.range 2) :
    ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
        (R.scheme S P H₀ d M ξ deep).supportBill ret P.r (R.word S k)
          (R.commonTime S) (ENNReal.ofReal Y) H ≤
      ENNReal.ofReal (
        (if ret then R.N^(8*ε-min α (R.L.chi/5)) else R.N^(1+8*ε)) +
          Y*R.N^(-15:ℝ)) := by
  have hle := range_le hl
  have hσ : 0 < R.L.chi/5 := div_pos R.L.chi_pos (by norm_num)
  have hpow (x y : ℝ) : R.N^x * R.N^y = R.N^(x+y) := (Real.rpow_add R.nn _ _).symm
  have hmono {x y : ℝ} (h : x ≤ y) : R.N^x ≤ R.N^y :=
    Real.rpow_le_rpow_of_exponent_le hN.le h
  have hE := exponent_le (α:=α) (ε:=ε) ha hε ret cut l
  rw [R.slice_bill S P H₀ d ξ M deep ret n cut l]
  by_cases hs : (R.scheme S P H₀ d M ξ deep).r.n ≤ n ∨ cut = true
  · rw [ite_eq_left hs]
    have hp := R.priced_pay S P H₀ d ξ c Cdagger d₀ C a b ε α B₀ M deep (C₈:=C₈) w tR tS hagree
      hval hsz hcst hf hC hwR hwS hF hsmallS hm hk hC8 hL hd hfac hN ha hε ret hn cut (m:=0) hle
    refine (mul_le_mul_right hp _).trans ?_
    rw [← ENNReal.ofReal_mul hY]
    apply ENNReal.ofReal_le_ofReal
    have hW := fact_pay (R:=R) (S:=S) (P:=P) (H₀:=H₀) (d:=d) (c:=c) (C₈:=C₈) (ε:=ε)
      (M:=M) (ξ:=ξ) (deep:=deep) hd hfac hn
    have hcost :
        R.N^(ε-(0:ℝ)*(R.L.chi/5)+exponent ret cut l α ε) *
          R.N^(if (R.scheme S P H₀ d M ξ deep).r.n ≤ n then (-40:ℝ) else ε) ≤
        R.N^(-15:ℝ) := by
      rw [hpow]
      refine hmono ?_
      by_cases hn' : (R.scheme S P H₀ d M ξ deep).r.n ≤ n
      · rw [ite_eq_left hn']
        linarith
      · rw [ite_eq_right hn']
        have hc : cut = true := hs.resolve_left hn'
        rw [hc, exponent_cut (α:=α) (ε:=ε) ret l]
        linarith
    have hYc := mul_le_mul_of_nonneg_left hcost hY
    have hbulk : 0 ≤ if ret then R.N^(8*ε-min α (R.L.chi/5)) else R.N^(1+8*ε) := by
      split_ifs <;> exact Real.rpow_nonneg R.nn.le _
    linarith
  · rw [ite_eq_right hs]
    have hn' : ¬ (R.scheme S P H₀ d M ξ deep).r.n ≤ n := fun h => hs (Or.inl h)
    have hc : cut ≠ true := fun h => hs (Or.inr h)
    have hpM := R.priced_pay S P H₀ d ξ c Cdagger d₀ C a b ε α B₀ M deep (C₈:=C₈) w tR tS hagree
      hval hsz hcst hf hC hwR hwS hF hsmallS hm hk hC8 hL hd hfac hN ha hε ret hn cut (m:=M) hle
    have hpl := R.priced_pay S P H₀ d ξ c Cdagger d₀ C a b ε α B₀ M deep (C₈:=C₈) w tR tS hagree
      hval hsz hcst hf hC hwR hwS hF hsmallS hm hk hC8 hL hd hfac hN ha hε ret hn cut (m:=l) hle
    refine (add_le_add (mul_le_mul_right hpM _) hpl).trans ?_
    have hnnM : 0 ≤ R.N^(ε-(M:ℝ)*(R.L.chi/5)+exponent ret cut l α ε) *
        R.N^(if (R.scheme S P H₀ d M ξ deep).r.n ≤ n then (-40:ℝ) else ε) :=
      mul_nonneg (Real.rpow_nonneg R.nn.le _) (Real.rpow_nonneg R.nn.le _)
    have hnnL : 0 ≤ R.N^(ε-(l:ℝ)*(R.L.chi/5)+exponent ret cut l α ε) *
        R.N^(if (R.scheme S P H₀ d M ξ deep).r.n ≤ n then (-40:ℝ) else ε) :=
      mul_nonneg (Real.rpow_nonneg R.nn.le _) (Real.rpow_nonneg R.nn.le _)
    rw [← ENNReal.ofReal_mul hY, ← ENNReal.ofReal_add (mul_nonneg hY hnnM) hnnL]
    apply ENNReal.ofReal_le_ofReal
    have hstop :
        R.N^(ε-(M:ℝ)*(R.L.chi/5)+exponent ret cut l α ε) *
          R.N^(if (R.scheme S P H₀ d M ξ deep).r.n ≤ n then (-40:ℝ) else ε) ≤
        R.N^(-15:ℝ) := by
      rw [ite_eq_right hn', hpow]
      refine hmono ?_
      linarith
    have hYstop := mul_le_mul_of_nonneg_left hstop hY
    have hbulk :
        R.N^(ε-(l:ℝ)*(R.L.chi/5)+exponent ret cut l α ε) *
          R.N^(if (R.scheme S P H₀ d M ξ deep).r.n ≤ n then (-40:ℝ) else ε) ≤
        if ret then R.N^(8*ε-min α (R.L.chi/5)) else R.N^(1+8*ε) := by
      rw [ite_eq_right hn', hpow]
      have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
      have hcut : cut = false := Bool.eq_false_iff.mpr hc
      subst hcut
      cases ret
      · simp only [exponent,Bool.false_eq_true,↓reduceIte]
        refine hmono ?_
        have : (l:ℝ)*(R.L.chi/5) ≥ 0 := mul_nonneg hl0 hσ.le
        linarith
      · simp only [exponent,↓reduceIte]
        by_cases hlz : l = 0
        · subst hlz
          simp only [↓reduceIte,Nat.cast_zero,zero_mul,sub_zero,Bool.false_eq_true]
          refine hmono ?_
          have : min α (R.L.chi/5) ≤ α := min_le_left _ _
          linarith
        · have hl1 : l = 1 := by
            have := Finset.mem_range.mp hl
            omega
          subst hl1
          simp [exponent]
          refine hmono ?_
          have : min α (R.L.chi/5) ≤ R.L.chi/5 := min_le_right _ _
          linarith
    linarith

lemma totalBill_pay (w : R.WordData S k Cdagger d₀)
    (tR : R.CycleData P.g P.ζ δtree a b) (tS : S.CycleData P.g P.ζ δtree a b)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hsz : (R.scheme S P H₀ d M ξ deep).r.n + P.r ≤ 200 * blockCount R.N)
    (hcst : extraConst k ≤ A.b)
    (hf : priceFits R.q (profilePower A) k d₀ ξ ε P.r M (Sync.size P.g b))
    (hC : complexity P.r M (Sync.size P.g b) ≤ C)
    (hwR : NewtonI.Outside.Scheme.Weights (R.scheme S P H₀ d M ξ deep) P.r R.N
      (R.N^P.ζ) c B₀ C α ε R.eventW R.partW)
    (hwS : NewtonI.Outside.Scheme.Weights (certScheme S R P H₀ d M ξ deep) P.r S.N
      (S.N^P.ζ) c B₀ C α ε S.eventW S.partW)
    (hF : R.marked P.ν \ H₀.edgeSet.toFinset = S.marked P.ν \ H₀.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H₀ < P.g)
    (hm : 0 < blockCount R.N) (hk : 0 ≤ k)
    (hC8 : R.wordC S k Cdagger ≤ C₈) (hL : 0 ≤ Real.log R.N)
    (hd : d = c)
    (hfac : ∀ n ∈ Finset.Icc 1 ⌈c*Real.log R.N⌉₊,
      R.factWeight P c C₈ n ≤
        R.N^(if ⌈c*Real.log R.N⌉₊ ≤ n then (-40:ℝ) else ε))
    (hN : 1 < R.N) (ha : 0 ≤ α) (hε : 0 ≤ ε) (hεu : ε ≤ 1/8)
    (hM : 40 ≤ (M:ℝ)*(R.L.chi/5)) (hY : 0 ≤ Y)
    (hcnt : (4:ℝ)*((R.scheme S P H₀ d M ξ deep).r.n:ℝ) ≤ R.N^ε)
    (ret : Bool) :
    (R.scheme S P H₀ d M ξ deep).totalBill ret P.r (R.word S k)
        (R.commonTime S) (ENNReal.ofReal Y) ≤
      ENNReal.ofReal (
        R.N^ε * ((if ret then R.N^(8*ε-min α (R.L.chi/5)) else R.N^(1+8*ε)) +
          Y*R.N^(-15:ℝ))) := by
  refine (R.bill_cover S P H₀ d ξ M deep ret _).trans ?_
  let B := (if ret then R.N^(8*ε-min α (R.L.chi/5)) else R.N^(1+8*ε)) + Y*R.N^(-15:ℝ)
  have hB : 0 ≤ B := by
    unfold B
    refine add_nonneg ?_ (mul_nonneg hY (Real.rpow_nonneg R.nn.le _))
    split_ifs <;> exact Real.rpow_nonneg R.nn.le _
  have hslice : ∀ n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n,
      ∀ cut : Bool, ∀ l ∈ Finset.range 2,
        ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
          (R.scheme S P H₀ d M ξ deep).supportBill ret P.r (R.word S k)
            (R.commonTime S) (ENNReal.ofReal Y) H ≤ ENNReal.ofReal B :=
    fun n hn cut l hl => R.slice_pay S P H₀ d ξ c Cdagger d₀ C a b ε α B₀ M deep w tR tS hagree
      hval hsz hcst hf hC hwR hwS hF hsmallS hm hk hC8 hL hd hfac hN ha hε hεu hM hY ret hn cut hl
  have hsum :
      ∑ n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n,
        ∑ cut : Bool, ∑ l ∈ Finset.range 2,
          ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
            (R.scheme S P H₀ d M ξ deep).supportBill ret P.r (R.word S k)
              (R.commonTime S) (ENNReal.ofReal Y) H ≤
        ∑ n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n,
          ∑ _cut : Bool, ∑ _l ∈ Finset.range 2, ENNReal.ofReal B :=
    Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun cut _ =>
      Finset.sum_le_sum fun l hl => hslice n hn cut l hl
  refine hsum.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Fintype.card_bool,
    Nat.card_Icc, Nat.add_sub_cancel]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h4 : (4:ℝ)*((R.scheme S P H₀ d M ξ deep).r.n:ℝ) * B ≤ R.N^ε * B :=
    mul_le_mul_of_nonneg_right hcnt hB
  convert h4 using 1
  simp [Fintype.card_bool]
  ring

end
end NewtonI.Physical.Trial
