import NewtonI.Outside.Proposition
import NewtonI.Outside.Solve
import NewtonI.Outside.Mass
import NewtonI.Dressed.Size

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 1600000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Words Series
open CoulombR3.Section3
set_option maxRecDepth 4000

/-- Position bill at the deterministic supersolution `N²`. -/
lemma outside_pos_direct {N ε : ℝ}
    (hN : 1 ≤ N) (he : 0 < ε) (hes : 10 * ε ≤ 1) (htwo : 2 ≤ N ^ ε) :
    N ^ ε * (N ^ (1 + 8 * ε) + N ^ (2 : ℝ) * N ^ (-15 : ℝ)) ≤ N ^ (2 : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlead : N ^ ε * N ^ (1 + 8 * ε) = N ^ (1 + 9 * ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have htail : N ^ (2 : ℝ) * N ^ (-15 : ℝ) = N ^ (-13 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hrest : N ^ ε * N ^ (-13 : ℝ) = N ^ (-13 + ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [mul_add, hlead, htail, hrest]
  have hcmp : N ^ (-13 + ε) ≤ N ^ (1 + 9 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hsum : N ^ (1 + 9 * ε) + N ^ (-13 + ε) ≤ 2 * N ^ (1 + 9 * ε) := by
    linarith
  have hmul : 2 * N ^ (1 + 9 * ε) ≤ N ^ ε * N ^ (1 + 9 * ε) :=
    mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hNpos.le _)
  have hpow : N ^ ε * N ^ (1 + 9 * ε) = N ^ (1 + 10 * ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hfin : N ^ (1 + 10 * ε) ≤ N ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  linarith

/-- Return bill at the deterministic supersolution `N²`. -/
lemma outside_ret_direct {N ε μ : ℝ}
    (hN : 1 ≤ N) (he : 0 < ε) (hmu : 0 < μ) (hmu1 : μ ≤ 1)
    (hes : 20 * ε ≤ μ) (htwo : 2 ≤ N ^ ε) :
    N ^ ε * (N ^ (8 * ε - μ) + N ^ (2 : ℝ) * N ^ (-15 : ℝ)) ≤ N ^ (-μ / 2) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlead : N ^ ε * N ^ (8 * ε - μ) = N ^ (9 * ε - μ) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have htail : N ^ (2 : ℝ) * N ^ (-15 : ℝ) = N ^ (-13 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hrest : N ^ ε * N ^ (-13 : ℝ) = N ^ (-13 + ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [mul_add, hlead, htail, hrest]
  have hcmp : N ^ (-13 + ε) ≤ N ^ (9 * ε - μ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hsum : N ^ (9 * ε - μ) + N ^ (-13 + ε) ≤ 2 * N ^ (9 * ε - μ) := by
    linarith
  have hmul : 2 * N ^ (9 * ε - μ) ≤ N ^ ε * N ^ (9 * ε - μ) :=
    mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hNpos.le _)
  have hpow : N ^ ε * N ^ (9 * ε - μ) = N ^ (10 * ε - μ) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hfin : N ^ (10 * ε - μ) ≤ N ^ (-μ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  linarith

namespace Trial
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k ξ α ε : ℝ} {M : ℕ}
variable {P : Ranks} {H₀ : (Complete A.n).Subgraph} {d δtree : ℝ} {deep : Bool}

/-- Positive exterior network at the supersolution `N²`, using the two
direct bill estimates. The comparison stays in `ℝ≥0∞`. -/
theorem outside_network_direct
    {c Cdagger d₀ C a b B₀ : ℝ} {C₈ : ℝ}
    (w : R.WordData S k Cdagger d₀)
    (tR : R.CycleData P.g P.ζ δtree a b) (tS : S.CycleData P.g P.ζ δtree a b)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hlim : (R.scheme S P H₀ d M ξ deep).Limits P.r)
    (hs : R.commonTime S ≤ 1)
    (hsz : (R.scheme S P H₀ d M ξ deep).r.n + P.r ≤ 200 * blockCount R.N)
    (hcst : extraConst k ≤ A.b)
    (hf : priceFits R.q (profilePower A) k d₀ ξ ε P.r M (Sync.size P.g b))
    (hC : complexity P.r M (Sync.size P.g b) ≤ C)
    (hwR : Weights (R.scheme S P H₀ d M ξ deep) P.r R.N
      (R.N ^ P.ζ) c B₀ C α ε R.eventW R.partW)
    (hwS : Weights (certScheme S R P H₀ d M ξ deep) P.r S.N
      (S.N ^ P.ζ) c B₀ C α ε S.eventW S.partW)
    (hF : R.marked P.ν \ H₀.edgeSet.toFinset = S.marked P.ν \ H₀.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H₀ < P.g)
    (hm : 0 < blockCount R.N) (hk : 0 ≤ k)
    (hC8 : R.wordC S k Cdagger ≤ C₈) (hL : 0 ≤ Real.log R.N)
    (hd : d = c)
    (hfac : ∀ n ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
      R.factWeight P c C₈ n ≤
        R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ n then (-40 : ℝ) else ε))
    (hN : 1 < R.N) (ha : 0 ≤ α) (hε : 0 < ε) (hεu : ε ≤ 1 / 8)
    (hM : 40 ≤ (M : ℝ) * (R.L.chi / 5))
    (hcnt : (4 : ℝ) * ((R.scheme S P H₀ d M ξ deep).r.n : ℝ) ≤ R.N ^ ε)
    (hN1 : 1 ≤ R.N) (hes : 10 * ε ≤ 1)
    (hmu : 0 < min α (R.L.chi / 5)) (hmu1 : min α (R.L.chi / 5) ≤ 1)
    (hεμ : 20 * ε ≤ min α (R.L.chi / 5))
    (htwo : 2 ≤ R.N ^ ε) :
    Network.For ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H₀ d M ξ deep).net.reflux (R.word S k)
        ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k)) (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min α (R.L.chi / 5) / 2)) := by
  let Y := R.N ^ (2 : ℝ)
  have hY : 0 ≤ Y := Real.rpow_nonneg R.nn.le _
  have hY1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Y :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow R.one (by norm_num))
  have hpos := R.outside_bills S (c := c) (Cdagger := Cdagger) (d₀ := d₀) (C := C)
    (a := a) (b := b) (B₀ := B₀) (Y := Y) (C₈ := C₈)
    w tR tS hagree hval hsz hcst hf hC hwR hwS hF hsmallS hm hk hC8 hL hd hfac hN ha hε.le hεu
    hM hY hcnt false
  have hret := R.outside_bills S (c := c) (Cdagger := Cdagger) (d₀ := d₀) (C := C)
    (a := a) (b := b) (B₀ := B₀) (Y := Y) (C₈ := C₈)
    w tR tS hagree hval hsz hcst hf hC hwR hwS hF hsmallS hm hk hC8 hL hd hfac hN ha hε.le hεu
    hM hY hcnt true
  have hposR :
      R.N ^ ε * (R.N ^ (1 + 8 * ε) + Y * R.N ^ (-15 : ℝ)) ≤ Y := by
    simpa [Y] using outside_pos_direct hN1 hε hes htwo
  have hretR :
      R.N ^ ε * (R.N ^ (8 * ε - min α (R.L.chi / 5)) + Y * R.N ^ (-15 : ℝ)) ≤
        R.N ^ (-min α (R.L.chi / 5) / 2) := by
    simpa [Y] using outside_ret_direct hN1 hε hmu hmu1 hεμ htwo
  have hbill :
      (R.scheme S P H₀ d M ξ deep).totalBill false P.r (R.word S k)
        (R.commonTime S) (ENNReal.ofReal Y) ≤ ENNReal.ofReal Y :=
    hpos.trans (ENNReal.ofReal_le_ofReal (by
      simpa [Bool.false_eq_true, ↓reduceIte] using hposR))
  obtain ⟨hFor, hRef⟩ :=
    R.outside_network S hval hlim hs hY1 hbill
  refine ⟨hFor, hRef.trans (hret.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  simpa [↓reduceIte] using hretR

/-- Actual exterior solutions exist and are majorized by the positive network
at the supersolution `N²`. -/
theorem outside_signed_direct_labels
    {c B α Cdagger d₀ C a b : ℝ} {C₈ : ℝ}
    (hξ : 0 ≤ ξ) (hk : 1 ≤ k)
    (readyR : R.DiagReady P c B α ξ (diagCost A))
    (readyS : S.DiagReady P c B α ξ (diagCost A))
    (hn : Allowance R.N c ξ)
    (hp : A.b ^ diagPower A ≤ R.N ^ (ξ / 8))
    (hx : R.ExteriorLabels S H₀.verts)
    (zin : Fin A.n → ℝ → R3)
    (hm : ∀ i ∈ H₀.verts, Measurable (zin i))
    (hbnd : ∀ i ∈ H₀.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1)
    (w : R.WordData S k Cdagger d₀)
    (tR : R.CycleData P.g P.ζ δtree a b) (tS : S.CycleData P.g P.ζ δtree a b)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hlim : (R.scheme S P H₀ d M ξ deep).Limits P.r)
    (hs : R.commonTime S ≤ 1)
    (hsz : (R.scheme S P H₀ d M ξ deep).r.n + P.r ≤ 200 * blockCount R.N)
    (hcst : extraConst k ≤ A.b)
    (hf : priceFits R.q (profilePower A) k d₀ ξ ε P.r M (Sync.size P.g b))
    (hC : complexity P.r M (Sync.size P.g b) ≤ C)
    (hwR : Weights (R.scheme S P H₀ d M ξ deep) P.r R.N
      (R.N ^ P.ζ) c B C α ε R.eventW R.partW)
    (hwS : Weights (certScheme S R P H₀ d M ξ deep) P.r S.N
      (S.N ^ P.ζ) c B C α ε S.eventW S.partW)
    (hF : R.marked P.ν \ H₀.edgeSet.toFinset = S.marked P.ν \ H₀.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H₀ < P.g)
    (hmul : 0 < blockCount R.N) (hk0 : 0 ≤ k)
    (hC8 : R.wordC S k Cdagger ≤ C₈) (hL : 0 ≤ Real.log R.N)
    (hd : d = c)
    (hfac : ∀ n ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
      R.factWeight P c C₈ n ≤
        R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ n then (-40 : ℝ) else ε))
    (hN : 1 < R.N) (ha : 0 ≤ α) (hε : 0 < ε) (hεu : ε ≤ 1 / 8)
    (hM : 40 ≤ (M : ℝ) * (R.L.chi / 5))
    (hcnt : (4 : ℝ) * ((R.scheme S P H₀ d M ξ deep).r.n : ℝ) ≤ R.N ^ ε)
    (hN1 : 1 ≤ R.N) (hes : 10 * ε ≤ 1)
    (hmu : 0 < min α (R.L.chi / 5)) (hmu1 : min α (R.L.chi / 5) ≤ 1)
    (hεμ : 20 * ε ≤ min α (R.L.chi / 5))
    (htwo : 2 ≤ R.N ^ ε) :
    ∃ U : R.Exterior S H₀,
      (∀ i ∈ H₀.verts, U.z i = zin i) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ (R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) i t) ∧
      (∀ i t, t ∈ R.commonSet S → ‖U.z i t‖ₑ ≤ ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      Network.For ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H₀ d M ξ deep).net.reflux (R.word S k)
        ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k)) (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min α (R.L.chi / 5) / 2)) := by
  obtain ⟨U, hU⟩ := R.exterior_exists S H₀ zin hm hbnd
  obtain ⟨hFor, hRef⟩ :=
    R.outside_network_direct S w tR tS hagree hval hlim hs hsz hcst hf hC hwR hwS hF hsmallS
      hmul hk0 hC8 hL hd hfac hN ha hε hεu hM hcnt hN1 hes hmu hmu1 hεμ htwo
  refine ⟨U, hU, ?_, ?_, hFor, hRef⟩
  · intro i t ht
    exact R.outside_signed_labels S hξ hk readyR readyS hn hp hx hval U i t ht
  · intro i t ht
    exact (R.outside_signed_labels S hξ hk readyR readyS hn hp hx hval U i t ht).trans
      (hFor i t ht)

/- Specializations to identical exterior phases. -/
theorem outside_signed_direct
    {c B α Cdagger d₀ C a b : ℝ} {C₈ : ℝ}
    (hξ : 0 ≤ ξ) (hk : 1 ≤ k)
    (readyR : R.DiagReady P c B α ξ (diagCost A))
    (readyS : S.DiagReady P c B α ξ (diagCost A))
    (hn : Allowance R.N c ξ)
    (hp : A.b ^ diagPower A ≤ R.N ^ (ξ / 8))
    (hx : ∀ i, i ∉ H₀.verts → R.P.x i = S.P.x i)
    (zin : Fin A.n → ℝ → R3)
    (hm : ∀ i ∈ H₀.verts, Measurable (zin i))
    (hbnd : ∀ i ∈ H₀.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1)
    (w : R.WordData S k Cdagger d₀)
    (tR : R.CycleData P.g P.ζ δtree a b) (tS : S.CycleData P.g P.ζ δtree a b)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H₀.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hlim : (R.scheme S P H₀ d M ξ deep).Limits P.r)
    (hs : R.commonTime S ≤ 1)
    (hsz : (R.scheme S P H₀ d M ξ deep).r.n + P.r ≤ 200 * blockCount R.N)
    (hcst : extraConst k ≤ A.b)
    (hf : priceFits R.q (profilePower A) k d₀ ξ ε P.r M (Sync.size P.g b))
    (hC : complexity P.r M (Sync.size P.g b) ≤ C)
    (hwR : Weights (R.scheme S P H₀ d M ξ deep) P.r R.N
      (R.N ^ P.ζ) c B C α ε R.eventW R.partW)
    (hwS : Weights (certScheme S R P H₀ d M ξ deep) P.r S.N
      (S.N ^ P.ζ) c B C α ε S.eventW S.partW)
    (hF : R.marked P.ν \ H₀.edgeSet.toFinset = S.marked P.ν \ H₀.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H₀ < P.g)
    (hmul : 0 < blockCount R.N) (hk0 : 0 ≤ k)
    (hC8 : R.wordC S k Cdagger ≤ C₈) (hL : 0 ≤ Real.log R.N)
    (hd : d = c)
    (hfac : ∀ n ∈ Finset.Icc 1 ⌈c * Real.log R.N⌉₊,
      R.factWeight P c C₈ n ≤
        R.N ^ (if ⌈c * Real.log R.N⌉₊ ≤ n then (-40 : ℝ) else ε))
    (hN : 1 < R.N) (ha : 0 ≤ α) (hε : 0 < ε) (hεu : ε ≤ 1 / 8)
    (hM : 40 ≤ (M : ℝ) * (R.L.chi / 5))
    (hcnt : (4 : ℝ) * ((R.scheme S P H₀ d M ξ deep).r.n : ℝ) ≤ R.N ^ ε)
    (hN1 : 1 ≤ R.N) (hes : 10 * ε ≤ 1)
    (hmu : 0 < min α (R.L.chi / 5)) (hmu1 : min α (R.L.chi / 5) ≤ 1)
    (hεμ : 20 * ε ≤ min α (R.L.chi / 5))
    (htwo : 2 ≤ R.N ^ ε) :
    ∃ U : R.Exterior S H₀,
      (∀ i ∈ H₀.verts, U.z i = zin i) ∧
      (∀ i t, t ∈ R.commonSet S →
        ‖U.z i t‖ₑ ≤ (R.scheme S P H₀ d M ξ deep).net.sol (R.word S k) i t) ∧
      (∀ i t, t ∈ R.commonSet S → ‖U.z i t‖ₑ ≤ ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      Network.For ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k))
        (R.commonTime S) (ENNReal.ofReal (R.N ^ (2 : ℝ))) ∧
      (R.scheme S P H₀ d M ξ deep).net.reflux (R.word S k)
        ((R.scheme S P H₀ d M ξ deep).net.sol (R.word S k)) (R.commonTime S) ≤
        ENNReal.ofReal (R.N ^ (-min α (R.L.chi / 5) / 2)) :=
  outside_signed_direct_labels R S hξ hk readyR readyS hn hp (Trial.ext_init R S H₀.verts hx) zin hm hbnd
    w tR tS hagree hval hlim hs hsz hcst hf hC hwR hwS hF hsmallS hmul hk0 hC8 hL hd hfac hN ha hε hεu hM
    hcnt hN1 hes hmu hmu1 hεμ htwo

end Trial
end
end NewtonI.Physical
