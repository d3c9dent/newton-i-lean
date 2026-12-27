import NewtonI.Pins.SyncPrice
import NewtonI.Pins.Plan

/-! Equation (syncmoment) on the common prefix, with a single shared
list of times and the two individual quantile and weight controls. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace SyncPin
variable {A : Cover.Family} {R S : Trial A} {H : (Complete A.n).Subgraph}
  {C : Finset (Sym2 H.verts)} {e f : Sym2 H.verts} {bg : Background}
  {i j : ℕ} {a t : ℝ}

variable {u : PairId A.n → ℝ}

/-- The path clocks live on the retained forest. Outside the tree, zero
is a harmless convention for the clock array, without any physical test. -/
structure AtTime (R : Trial A) (bg : Background) (H : (Complete A.n).Subgraph)
    (p : PinLedger.Plan H) (u : PairId A.n → ℝ) : Prop where
  span : ∀ l ∈ H.edgeSet, u l ∈ edgeSupport R (R.label l)
  ok : ∀ f ∈ p.U.edgeSet, R.ForestTime bg (edgeOf R H f) (u (embedEdge H f))
  centre : ∀ f ∈ p.U.edgeSet, R.G.angle R.L (edgeOf R H f) →
    |max (u (embedEdge H f)) 0 - R.G.τ (edgeOf R H f)| ≤ A.b ^ centrePow bg * R.G.h (edgeOf R H f)
  path : ∀ f ∈ p.paths, u (embedEdge H f) ∉ pairException R (d2 bg) (embedEdge H f)
  mid : ∀ f ∈ p.paths, ¬ R.G.isolated R.L (edgeOf R H f) →
    R.G.star (edgeOf R H f) ≤ R.N ^ (-R.L.a/2) →
    u (embedEdge H f) ∈ R.interquartile (edgeOf R H f)

abbrev clock (H : (Complete A.n).Subgraph) (u : PairId A.n → ℝ) (f : Sym2 H.verts) :=
  max (u (embedEdge H f)) 0

namespace Chord
variable (p : Chord R H C e (pinA bg i j)) (q : Chord S H C e (pinA bg i j))
  (b : R.PinFacts bg i) (d : S.PinFacts bg i) (r : R.Stopped) (s : S.Stopped)
  (hj : j < Powers.count (Gcut bg))
  (g : Gap H R.pinQ R.N (pinLevels bg) i) (k : Gap H S.pinQ S.N (pinLevels bg) i)
  {plan : PinLedger.Plan H} (h : AtTime R bg H plan u) (h' : AtTime S bg H plan u)
include p b r hj g h

lemma one (mf : f ∈ C) (mem : f ∈ plan.paths) {v : ℝ} (hv : v ≤ R.P.s) :
    (∫ t in Icc 0 v, |t-clock H u f| * (R.G.path (edgeOf R H e)).D t) ≤
      price R.N (pinParam bg i).chi (d2 bg) (pinA bg i j) := by
  have med := b.median r (p.speed_floor b r hj g p.mem) (p.not_angle r b) hv
  have cost := p.total_shift b r (stage_tiny bg b.index hj) mf
    (h.path _ mem) (h.mid f mem)
  refine (R.move_centre (edgeOf R H e) (clock H u f)
    (R.medianPin (edgeOf R H e)) hv).trans (add_le_add med ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left cost (Real.log_nonneg R.one)

include q d s k h'

lemma both (mf : f ∈ C) (mem : f ∈ plan.paths) :
    (∫ t in R.commonSet S, |t-clock H u f| *
      R.kernel S (edgeOf R H e) (edgeOf R H e) t) ≤
      8 * price R.N (pinParam bg i).chi (d2 bg) (pinA bg i j) := by
  have hr := p.one b r hj g h mf mem (min_le_left _ S.P.s)
  have hs := q.one d s hj k h' mf mem (min_le_right R.P.s _)
  exact (R.kernel_moment_le (e := edgeOf R H e) S (clock H u f) measurableSet_Icc
    isCompact_Icc (R.common_left S) (R.common_right S)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hr hs) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by rw [show S.N = R.N from rfl]; ring))

theorem syncmoment (size : C.card ≤ (pinLimits bg).k)
    (money : Budget bg R.N) (paths : C.erase e ⊆ plan.paths) :
    (∀ f ∈ C.erase e, R.N ^ (-(1/3:ℝ)+pinLevels bg (i+1)) < R.pinQ (embedEdge H f)) ∧
    (∫ t in R.commonSet S, ∑ f ∈ C.erase e, |t-clock H u f| *
      R.kernel S (edgeOf R H e) (edgeOf R H e) t) ≤ R.N ^ (-3 * pinA bg i j / 2) := by
  refine ⟨fun _ hf => p.no_pair b r hj (Finset.mem_of_mem_erase hf),?_⟩
  rw [integral_finsetSum _ (fun f _ => R.pin_kernel_integrable S (edgeOf R H e) (clock H u f))]
  refine (Finset.sum_le_sum (fun f hf => p.both q b d r s hj g k h h'
    (Finset.mem_of_mem_erase hf) (paths hf))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc, mul_comm _ (8:ℝ)]
  refine le_trans ?_ (money i b.index j hj)
  have sz : ((C.erase e).card : ℝ) ≤ (pinLimits bg).k := by
    exact_mod_cast (show (C.erase e).card ≤ C.card from Finset.card_erase_le).trans size
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sz (by norm_num))
    (price_nn R.one)
end Chord
end SyncPin
end
end NewtonI.Physical

