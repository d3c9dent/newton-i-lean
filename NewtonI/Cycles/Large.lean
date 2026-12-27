import NewtonI.Focus.Sum
import NewtonI.Cycles.Cap
import NewtonI.Sync.Lags

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {l : PairId A.n}
variable {ζ a b δ : ℝ} {r g : ℕ} {G : SimpleGraph (Fin A.n)} {D H : G.Subgraph}

def binarySet := {l | R.P.tiny (R.label l)}

lemma heavy_binary (hb : l ∈ R.binarySet) : 1 ≤ R.eventW l := by
  have hn := Local.Edges.nu_gap R.L
  exact (Real.one_le_rpow R.one (by linarith [R.L.hlam_pos] : 0 ≤ 1/3-5*R.L.nu)).trans
    (R.binary_start hb)

lemma wide_binary (s : R.Stopped) (hb : R.P.tiny e) : 1 ≤ R.K * R.G.h e := by
  have he := R.binary_track s hb
  have hu := he.low (R.G.nearest e) (C:=R.C) (by rw [Prefix.B,R.scale]; exact R.ready.binary)
  have hv := (he.speed 0 (R.G.path e).zero).trans hu
  rw [Local.Edges.h,← mul_div_assoc,le_div_iff₀ (R.G.QQ e),one_mul]
  exact hv.trans (mul_le_mul_of_nonneg_right (Local.Edges.common_large R.unit_C) (R.G.pp _).le)

lemma span_binary (s : R.Stopped) (hb : l ∈ R.binarySet) (hc : R.lagCost a)
    (hz : 10*R.L.lam ≤ ζ) (hw : R.N^ζ < R.eventW l) :
    R.N^(-2*a) < R.eventQ l (3/4) - R.eventQ l (1/4) := by
  have he := R.wide_binary s hb
  have hv := (R.sync_central s hz hw).2.1
  have hk : 0 ≤ R.K := by linarith [R.sync_large]
  have hu : 1 ≤ R.K * (R.K * (R.eventQ l (3/4) - R.eventQ l (1/4))) :=
    he.trans (mul_le_mul_of_nonneg_left hv hk)
  by_contra! h
  have ht := mul_le_mul_of_nonneg_left h (mul_nonneg hk hk)
  linarith only [hu,ht,hc.2,Real.rpow_pos_of_pos R.nn (-2*a)]

structure CycleData (g : ℕ) (ζ δ a b : ℝ) : Prop where
  cutoff : 10*R.L.lam ≤ ζ
  small : ζ < 1/100
  pos : 0 < δ
  tiny : δ < 1/10
  first : 0 < a
  gap : a < b
  low : b < R.L.lam/10
  pay : R.lagCost a
  tree : R.smallTrees (size g b) δ
  safe : R.cycleSafe (size g b) a b

end
end NewtonI.Physical.Trial
