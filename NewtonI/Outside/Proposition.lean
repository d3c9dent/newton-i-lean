import NewtonI.Outside.NetCompare
import NewtonI.Outside.Payoff
import NewtonI.Outside.BinaryAdvance
import CoulombR3.Section3.External

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1600000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Words Series
open CoulombR3.Section3
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k ξ α ε : ℝ} {M : ℕ}
variable {P : Ranks} {H₀ : (Complete A.n).Subgraph} {d δtree : ℝ} {deep : Bool}

/-- Positive exterior response on a common prefix, once the stopped bills
are controlled. This is the network half of `p:outside`. -/
theorem outside_network
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hlim : (R.scheme S P H₀ d M ξ deep).Limits P.r)
    (hs : R.commonTime S ≤ 1)
    {Y : ℝ≥0∞} (hy : 1 ≤ Y)
    (hp : (R.scheme S P H₀ d M ξ deep).totalBill false P.r (R.word S k)
      (R.commonTime S) Y ≤ Y) :
    Network.For ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k))
        (R.commonTime S) Y ∧
      (R.scheme S P H₀ d M ξ deep).net.reflux (R.word S k)
        ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k)) (R.commonTime S) ≤
        (R.scheme S P H₀ d M ξ deep).totalBill true P.r (R.word S k)
          (R.commonTime S) Y :=
  (R.scheme S P H₀ d M ξ deep).series_bound hval hlim hy hs
    (fun l => R.word_meas S k l) hp

/-- Absorption of the two stopped expansions, as in the last step of `p:outside`. -/
theorem outside_absorb {N δ Y Q : ℝ}
    (hN : 2 ≤ N) (hY : 0 ≤ Y)
    (hpos : Y ≤ 1 + N^(1+δ+3*ε) + N^(-15:ℝ)*Y)
    (hret : Q ≤ N^(4*ε-min α (R.L.chi/5)) + N^(-15:ℝ)*Y)
    (hpos_small : 1 + N^(1+δ+3*ε) ≤ N^(2:ℝ)/2)
    (hret_small : N^(4*ε-min α (R.L.chi/5)) + N^(-13:ℝ) ≤
      N^(-min α (R.L.chi/5)/2)) :
    Y ≤ N^(2:ℝ) ∧ Q ≤ N^(-min α (R.L.chi/5)/2) :=
  proposition_3_2_outside_absorption hN hY hpos hret hpos_small hret_small

/-- Factorial summation of the stopped exterior bills. -/
theorem outside_bills
    {c Cdagger d₀ C a b B₀ Y : ℝ} {C₈ : ℝ}
    (w : R.WordData S k Cdagger d₀)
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
          Y*R.N^(-15:ℝ))) :=
  R.totalBill_pay S P H₀ d ξ c Cdagger d₀ C a b ε α B₀ M deep w tR tS hagree hval hsz
    hcst hf hC hwR hwS hF hsmallS hm hk hC8 hL hd hfac hN ha hε hεu hM hY hcnt ret

/-- Signed exterior solutions are majorized by the positive network. -/
theorem outside_signed_labels
    {c B α : ℝ}
    (hξ : 0 ≤ ξ) (hk : 1 ≤ k)
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (hx : R.ExteriorLabels S H₀.verts)
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (U : R.Exterior S H₀) :
    ∀ i t, t ∈ R.commonSet S →
      ‖U.z i t‖ₑ ≤ (R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) i t :=
  R.exterior_le_sol S hξ (le_trans (by norm_num) hk) U
    (fun i hi t ht =>
      R.exterior_sub_net_labels S P H₀ d ξ M deep a b hn hp hx hval hk U hi ht)

/- Specializations to identical exterior phases. -/
theorem outside_signed
    {c B α : ℝ}
    (hξ : 0 ≤ ξ) (hk : 1 ≤ k)
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (hx : ∀ i, i ∉ H₀.verts → R.P.x i = S.P.x i)
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (U : R.Exterior S H₀) :
    ∀ i t, t ∈ R.commonSet S →
      ‖U.z i t‖ₑ ≤ (R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) i t :=
  outside_signed_labels R S hξ hk a b hn hp (Trial.ext_init R S H₀.verts hx) hval U

end
end NewtonI.Physical.Trial
