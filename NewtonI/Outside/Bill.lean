import NewtonI.Outside.Sum
import CoulombR3.Section3.ExternalSelected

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
variable {k : ℝ}

lemma rankSlice_sub (ret : Bool) (n : ℕ) (cut : Bool) (l : ℕ) :
    R.rankSlice S P H₀ d ξ M deep ret n cut l ⊆
      (R.scheme S P H₀ d M ξ deep).takes ret P.r :=
  Finset.filter_subset _ _

lemma take_nreal {ret : Bool} {H : Support (Fin A.n)}
    (hH : H ∈ (R.scheme S P H₀ d M ξ deep).takes ret P.r) :
    (R.scheme S P H₀ d M ξ deep).nreal H ∈
      Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n := by
  obtain ⟨_,hp,hle,_,_,_,_⟩ := (Finset.mem_filter.mp hH).2
  exact Finset.mem_Icc.mpr ⟨hp,hle⟩

lemma minimum_range (ret : Bool) (H : Support (Fin A.n)) :
    (R.scheme S P H₀ d M ξ deep).minimum ret H ∈ Finset.range 2 :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (R.minimum_le S P H₀ d ξ M deep ret H))

lemma cover_slice {ret : Bool} {H : Support (Fin A.n)}
    (hH : H ∈ (R.scheme S P H₀ d M ξ deep).takes ret P.r) :
    ∃ n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n,
      ∃ l ∈ Finset.range 2,
        H ∈ R.rankSlice S P H₀ d ξ M deep ret n
          (decide ((R.scheme S P H₀ d M ξ deep).cutoff ret
            ((R.scheme S P H₀ d M ξ deep).haltRank ret H))) l :=
  ⟨_,R.take_nreal S P H₀ d ξ M deep hH,_,R.minimum_range S P H₀ d ξ M deep ret H,
    R.mem_rankSlice S P H₀ d ξ M deep hH⟩

lemma bill_cover (ret : Bool) (y : ℝ≥0∞) :
    (R.scheme S P H₀ d M ξ deep).totalBill ret P.r (R.word S k) (R.commonTime S) y ≤
      ∑ n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n,
        ∑ cut : Bool, ∑ l ∈ Finset.range 2,
          ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
            (R.scheme S P H₀ d M ξ deep).supportBill ret P.r (R.word S k)
              (R.commonTime S) y H := by
  unfold Scheme.totalBill
  let f := fun H => (R.scheme S P H₀ d M ξ deep).supportBill ret P.r (R.word S k)
    (R.commonTime S) y H
  have step (H) (hH : H ∈ (R.scheme S P H₀ d M ξ deep).takes ret P.r) :
      f H ≤ ∑ n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n,
        ∑ cut : Bool, ∑ l ∈ Finset.range 2,
          if H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l then f H else 0 := by
    obtain ⟨n,hn,l,hl,hs⟩ := R.cover_slice S P H₀ d ξ M deep hH
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hn)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_univ (decide ((R.scheme S P H₀ d M ξ deep).cutoff ret
        ((R.scheme S P H₀ d M ξ deep).haltRank ret H)))))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hl)
    simp [hs]
  refine (Finset.sum_le_sum step).trans ?_
  have swap :
      ∑ H ∈ (R.scheme S P H₀ d M ξ deep).takes ret P.r,
          ∑ n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n,
            ∑ cut : Bool, ∑ l ∈ Finset.range 2,
              (if H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l then f H else 0) =
        ∑ n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n,
          ∑ cut : Bool, ∑ l ∈ Finset.range 2,
            ∑ H ∈ (R.scheme S P H₀ d M ξ deep).takes ret P.r,
              (if H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l then f H else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cut _ => ?_
    rw [Finset.sum_comm]
  rw [swap]
  refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun cut _ =>
    Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset fun H hH =>
    (Finset.mem_filter.mp hH).2

lemma slice_limited {ret : Bool} {n : ℕ} {cut : Bool} {l : ℕ}
    {H : Support (Fin A.n)}
    (hH : H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l) :
    (R.scheme S P H₀ d M ξ deep).limited ret H ↔
      (R.scheme S P H₀ d M ξ deep).r.n ≤ n ∨ cut = true := by
  obtain ⟨_,hn,hc,_⟩ := Finset.mem_filter.mp hH
  unfold Scheme.limited
  rw [hn]
  exact or_congr_right hc

lemma slice_penalty {ret : Bool} {n : ℕ} {cut : Bool} {l : ℕ}
    {H : Support (Fin A.n)}
    (hH : H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l) :
    (R.scheme S P H₀ d M ξ deep).penalty ret H =
      if (R.scheme S P H₀ d M ξ deep).r.n ≤ n ∨ cut = true then 0 else M := by
  unfold Scheme.penalty
  rw [R.slice_limited S P H₀ d ξ M deep hH]
  simp [scheme,rules]

lemma slice_minimum {ret : Bool} {n : ℕ} {cut : Bool} {l : ℕ}
    {H : Support (Fin A.n)}
    (hH : H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l) :
    (R.scheme S P H₀ d M ξ deep).minimum ret H = l :=
  (Finset.mem_filter.mp hH).2.2.2

lemma slice_bill (ret : Bool) (n : ℕ) (cut : Bool) (l : ℕ) (y : ℝ≥0∞) :
    ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
        (R.scheme S P H₀ d M ξ deep).supportBill ret P.r (R.word S k)
          (R.commonTime S) y H =
      if (R.scheme S P H₀ d M ξ deep).r.n ≤ n ∨ cut = true then
        y * ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
          (R.scheme S P H₀ d M ξ deep).priced H P.r 0 (R.word S k) (R.commonTime S)
      else
        y * ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
            (R.scheme S P H₀ d M ξ deep).priced H P.r M (R.word S k) (R.commonTime S) +
          ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
            (R.scheme S P H₀ d M ξ deep).priced H P.r l (R.word S k)
              (R.commonTime S) := by
  by_cases hl : (R.scheme S P H₀ d M ξ deep).r.n ≤ n ∨ cut = true
  · rw [ite_eq_left hl,Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    unfold Scheme.supportBill
    rw [ite_eq_left ((R.slice_limited S P H₀ d ξ M deep hH).mpr hl),add_zero,
      R.slice_penalty S P H₀ d ξ M deep hH,ite_eq_left hl]
  · rw [ite_eq_right hl,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hu : ¬ (R.scheme S P H₀ d M ξ deep).limited ret H :=
      mt (R.slice_limited S P H₀ d ξ M deep hH).mp hl
    unfold Scheme.supportBill
    rw [ite_eq_right hu,R.slice_penalty S P H₀ d ξ M deep hH,ite_eq_right hl,
      R.slice_minimum S P H₀ d ξ M deep hH]

def factWeight (C₈ : ℝ) (n : ℕ) :=
  extWeightB P.r C₈ 1 R.P.a.A₀ (Real.log R.N) c A.T n

lemma word_pow_le {C₈ : ℝ} (hk : 0 ≤ k) (hC : R.wordC S k Cdagger ≤ C₈) (n : ℕ)
    (hL : 0 ≤ Real.log R.N) :
    (R.wordC S k Cdagger*R.P.a.A₀*Real.log R.N)^n ≤
      (C₈*R.P.a.A₀*Real.log R.N)^n :=
  pow_le_pow_left₀ (R.wordFactor_nn S hk Cdagger)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC R.P.a.cost.le) hL) n

lemma priced_fact (w : R.WordData S k Cdagger d₀)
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
    {C₈ : ℝ} (hC8 : R.wordC S k Cdagger ≤ C₈) (hL : 0 ≤ Real.log R.N)
    (ret : Bool) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n)
    (cut : Bool) {l m : ℕ} (hl : l ≤ 1) :
    ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
        (R.scheme S P H₀ d M ξ deep).priced H P.r m (R.word S k) (R.commonTime S) ≤
      ENNReal.ofReal (
        R.N^(ε-(m:ℝ)*(R.L.chi/5)+exponent ret cut l α ε) *
          R.factWeight P c C₈ n) := by
  refine (R.priced_layer S P H₀ d ξ c Cdagger d₀ C a b ε α B₀ M deep w tR tS hagree hval hsz
    hcst hf hC hwR hwS hF hsmallS hm hk ret hn cut hl).trans (ENNReal.ofReal_le_ofReal ?_)
  have hw : 0 ≤ walkLn P.r n A.T := walkLn_nonneg P.r n A.D.B.hT.le
  have hb : 0 ≤ Append.bound n R.N c (exponent ret cut l α ε) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg R.nn.le _)
  have hp : 0 ≤ (R.wordC S k Cdagger*R.P.a.A₀*Real.log R.N)^n :=
    pow_nonneg (R.wordFactor_nn S hk Cdagger) n
  unfold factWeight extWeightB Append.bound
  rw [one_mul,add_comm (ε-(m:ℝ)*(R.L.chi/5)),Real.rpow_add R.nn]
  calc
    R.N^(ε-(m:ℝ)*(R.L.chi/5)) *
        (R.wordC S k Cdagger*R.P.a.A₀*Real.log R.N)^n * walkLn P.r n A.T *
        (Real.exp (203*(n:ℝ)/c) * R.N^exponent ret cut l α ε)
      ≤ R.N^(ε-(m:ℝ)*(R.L.chi/5)) *
        (C₈*R.P.a.A₀*Real.log R.N)^n * walkLn P.r n A.T *
        (Real.exp (203*(n:ℝ)/c) * R.N^exponent ret cut l α ε) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (R.word_pow_le S Cdagger hk hC8 n hL)
            (Real.rpow_nonneg R.nn.le _)) hw) hb
    _ = R.N^exponent ret cut l α ε * R.N^(ε-(m:ℝ)*(R.L.chi/5)) *
        ((C₈*R.P.a.A₀*Real.log R.N)^n * Real.exp (203*(n:ℝ)/c) * walkLn P.r n A.T) := by
        ring

end
end NewtonI.Physical.Trial
