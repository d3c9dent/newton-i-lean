import NewtonI.Outside.Cost
import NewtonI.Outside.Cert
import CoulombR3.Section3.External
import CoulombR3.Section3.ExternalBounds

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1600000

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

def rankSlice (ret : Bool) (n : ℕ) (cut : Bool) (l : ℕ) :=
  ((R.scheme S P H₀ d M ξ deep).takes ret P.r).filter fun H =>
    (R.scheme S P H₀ d M ξ deep).nreal H = n ∧
      ((R.scheme S P H₀ d M ξ deep).cutoff ret
        ((R.scheme S P H₀ d M ξ deep).haltRank ret H) ↔ cut = true) ∧
      (R.scheme S P H₀ d M ξ deep).minimum ret H = l

lemma rankSlice_layer (ret : Bool) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n)
    (cut : Bool) {l : ℕ} (hl : l ≤ 1) :
    NewtonI.Outside.Scheme.Layer (R.scheme S P H₀ d M ξ deep) ret P.r n cut l
      (R.rankSlice S P H₀ d ξ M deep ret n cut l) := by
  refine ⟨hn,hl,?_,?_,?_,?_⟩
  · intro H hH
    exact (Finset.mem_filter.mp hH).1
  · intro H hH
    exact (Finset.mem_filter.mp hH).2.1
  · intro H hH
    exact (Finset.mem_filter.mp hH).2.2.1
  · intro H hH
    exact (Finset.mem_filter.mp hH).2.2.2

lemma mem_rankSlice {ret : Bool} {H : Support (Fin A.n)}
    (hH : H ∈ (R.scheme S P H₀ d M ξ deep).takes ret P.r) :
    H ∈ R.rankSlice S P H₀ d ξ M deep ret
      ((R.scheme S P H₀ d M ξ deep).nreal H)
      (decide ((R.scheme S P H₀ d M ξ deep).cutoff ret
        ((R.scheme S P H₀ d M ξ deep).haltRank ret H)))
      ((R.scheme S P H₀ d M ξ deep).minimum ret H) := by
  refine Finset.mem_filter.mpr ⟨hH,rfl,?_,rfl⟩
  simp

lemma minimum_le (ret : Bool) (H : Support (Fin A.n)) :
    (R.scheme S P H₀ d M ξ deep).minimum ret H ≤ 1 := by
  unfold NewtonI.Outside.Scheme.minimum
  split <;> omega

lemma real_support (H : Support (Fin A.n)) :
    (support (realPart H R.binarySet)).card =
      (R.scheme S P H₀ d M ξ deep).nreal H := by
  change (Set.toFinite _).toFinset.card = _
  rw [← Set.ncard_eq_toFinset_card]
  rfl

lemma full_support (H : Support (Fin A.n)) :
    (Words.support H).card = H.edgeSet.ncard := by
  change (Set.toFinite _).toFinset.card = _
  rw [← Set.ncard_eq_toFinset_card]

lemma take_size (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    {ret : Bool} {H : Support (Fin A.n)}
    (hH : H ∈ (R.scheme S P H₀ d M ξ deep).takes ret P.r)
    (hsz : (R.scheme S P H₀ d M ξ deep).r.n + P.r ≤ 200 * blockCount R.N) :
    (Words.support H).card ≤ 200 * blockCount R.N := by
  rw [full_support H]
  exact ((R.scheme S P H₀ d M ξ deep).take_count hval hH).trans
    ((Nat.add_le_add_right (Finset.mem_filter.mp hH).2.2.2.1 _).trans hsz)

lemma sqrt_sum_dual
    (hwR : NewtonI.Outside.Scheme.Weights (R.scheme S P H₀ d M ξ deep) P.r R.N
      (R.N^P.ζ) c B₀ C α ε R.eventW R.partW)
    (hwS : NewtonI.Outside.Scheme.Weights (certScheme S R P H₀ d M ξ deep) P.r S.N
      (S.N^P.ζ) c B₀ C α ε S.eventW S.partW)
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hF : R.marked P.ν \ H₀.edgeSet.toFinset = S.marked P.ν \ H₀.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H₀ < P.g)
    (hN : R.N = S.N)
    (hm : 0 < blockCount R.N) (ret : Bool) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n)
    (cut : Bool) {l : ℕ} (hl : l ≤ 1) :
    ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
        Real.sqrt (R.eventF H (R.N^P.ζ) C * S.eventF H (R.N^P.ζ) C) ≤
      Append.bound n R.N c (exponent ret cut l α ε) := by
  have LyrR := R.rankSlice_layer S P H₀ d ξ M deep ret hn cut hl
  have LyrS := Layer.to_cert R S LyrR hval hF hsmallS
  have hmS : 0 < blockCount S.N := by
    simpa [hN] using hm
  have hS := S.eventF_sum (P := P) (C := C) hwS hmS LyrS
  have hS' : ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
      S.eventF H (R.N ^ P.ζ) C ≤
        Append.bound n R.N c (exponent ret cut l α ε) := by
    simpa [hN] using hS
  refine exterior_sqrt_sum _ _ _ (fun H => R.eventF_nn (P:=P) (C:=C) H)
    (fun H => S.eventF_nn (P:=P) (C:=C) H)
    (R.eventF_sum hwR hm LyrR) hS'

lemma sqrt_sum
    (hwR : NewtonI.Outside.Scheme.Weights (R.scheme S P H₀ d M ξ deep) P.r R.N
      (R.N^P.ζ) c B₀ C α ε R.eventW R.partW)
    (hwS : NewtonI.Outside.Scheme.Weights (certScheme S R P H₀ d M ξ deep) P.r S.N
      (S.N^P.ζ) c B₀ C α ε S.eventW S.partW)
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hF : R.marked P.ν \ H₀.edgeSet.toFinset = S.marked P.ν \ H₀.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H₀ < P.g)
    (hN : R.N = S.N)
    (hm : 0 < blockCount R.N) (ret : Bool) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n)
    (cut : Bool) {l : ℕ} (hl : l ≤ 1) :
    ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
        Real.sqrt (R.eventF H (R.N^P.ζ) C * S.eventF H (R.N^P.ζ) C) ≤
      Append.bound n R.N c (exponent ret cut l α ε) :=
  R.sqrt_sum_dual S P H₀ d ξ c C ε α B₀ M deep hwR hwS hval hF hsmallS hN hm ret hn cut hl

lemma priced_layer (w : R.WordData S k Cdagger d₀)
    (tR : R.CycleData P.g P.ζ δtree a b) (tS : S.CycleData P.g P.ζ δtree a b)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hsz : (R.scheme S P H₀ d M ξ deep).r.n + P.r ≤ 200 * blockCount R.N)
    (hc : extraConst k ≤ A.b)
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
    (ret : Bool) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 (R.scheme S P H₀ d M ξ deep).r.n)
    (cut : Bool) {l m : ℕ} (hl : l ≤ 1) :
    ∑ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
        (R.scheme S P H₀ d M ξ deep).priced H P.r m (R.word S k) (R.commonTime S) ≤
      ENNReal.ofReal (
        R.N^(ε-(m:ℝ)*(R.L.chi/5)) *
          (R.wordC S k Cdagger*R.P.a.A₀*Real.log R.N)^n *
          walkLn P.r n A.T *
          Append.bound n R.N c (exponent ret cut l α ε)) := by
  let K := R.N^(ε-(m:ℝ)*(R.L.chi/5)) *
    (R.wordC S k Cdagger*R.P.a.A₀*Real.log R.N)^n * walkLn P.r n A.T
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg R.nn.le _)
      (pow_nonneg (R.wordFactor_nn S hk Cdagger) _))
      (walkLn_nonneg P.r n A.D.B.hT.le)
  have hnn : ∀ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
      0 ≤ K * Real.sqrt (R.eventF H (R.N^P.ζ) C * S.eventF H (R.N^P.ζ) C) :=
    fun H _ => mul_nonneg hK (Real.sqrt_nonneg _)
  have hwalk : ∀ H ∈ R.rankSlice S P H₀ d ξ M deep ret n cut l,
      (R.scheme S P H₀ d M ξ deep).priced H P.r m (R.word S k) (R.commonTime S) ≤
        ENNReal.ofReal (K * Real.sqrt
          (R.eventF H (R.N^P.ζ) C * S.eventF H (R.N^P.ζ) C)) := by
    intro H hH
    have hb := R.walk_bound S w tR tS hagree hval (Finset.mem_filter.mp hH).1
      (R.take_size S P H₀ d ξ M deep hval (Finset.mem_filter.mp hH).1 hsz) hc hf hC m
    have heq : (support (realPart H R.binarySet)).card = n := by
      rw [R.real_support S P H₀ d ξ M deep H, (Finset.mem_filter.mp hH).2.1]
    rw [heq] at hb
    exact hb
  apply le_trans (Finset.sum_le_sum hwalk)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (R.sqrt_sum S P H₀ d ξ c C ε α B₀ M deep hwR hwS hval hF hsmallS rfl hm ret hn cut hl) hK

end
end NewtonI.Physical.Trial
