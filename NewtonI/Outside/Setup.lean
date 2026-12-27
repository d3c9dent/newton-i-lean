import NewtonI.Outside.Kernel
import NewtonI.Cycles.Matching
import NewtonI.Selection.Physical

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside CoulombR3.Section3.Exterior
set_option maxRecDepth 3600
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k ξ Cdagger d₀ : ℝ}

def pairGraph (H : (Complete A.n).Subgraph) : Prop :=
  ∀ i ∈ H.verts, ∃ j, H.Adj i j

/-- Rules of the exterior expansion on a common prefix. -/
def rules (P : Ranks) (H : (Complete A.n).Subgraph) (d : ℝ) (M : ℕ) :
    Rules (Fin A.n) where
  H := H
  F := R.marked P.ν
  reg := R.regularSet S
  n := ⌈d * Real.log R.N⌉₊
  M := M
  K := P.K
  g := P.g
  δ := P.δ

def scheme (P : Ranks) (H : (Complete A.n).Subgraph) (d : ℝ) (M : ℕ)
    (ξ : ℝ) (deep : Bool) : Scheme (Fin A.n) where
  r := R.rules S P H d M
  B := R.binarySet
  gain := ENNReal.ofReal (R.N^(6*ξ))
  deep := deep
  gmin := min (CoulombR3.Section3.exteriorRank (R.marked P.ν) H)
    (CoulombR3.Section3.exteriorRank (S.marked P.ν) H)

lemma scheme_net (P : Ranks) (H : (Complete A.n).Subgraph) (d : ℝ) (M : ℕ)
    (ξ : ℝ) (deep : Bool) :
    (R.scheme S P H d M ξ deep).net.measured = H.verts := rfl

lemma gain_one (hξ : 0 ≤ ξ) : 1 ≤ R.N^(6*ξ) :=
  Real.one_le_rpow R.one (mul_nonneg (by norm_num) hξ)

lemma gain_ge (hξ : 0 ≤ ξ) :
    (1:ℝ≥0∞) ≤ ENNReal.ofReal (R.N^(6*ξ)) :=
  ENNReal.one_le_ofReal.mpr (R.gain_one hξ)

variable {P : Ranks}

lemma binary_marked (hν : P.ν = R.L.nu) {l : PairId A.n}
    (hb : l ∈ R.binarySet) (hd : ¬ l.IsDiag) : l ∈ R.marked P.ν := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,?_⟩
  have ht : R.P.tiny (R.label l) := hb
  have hf := R.binary_fuse ht
  change R.G.Q (R.label l) ≤ R.N^(-(1/3:ℝ)+P.ν)
  rw [hν]
  exact hf

lemma binary_marked' (hν : P.ν = R.L.nu) :
    ∀ e ∈ R.binarySet, ¬ e.IsDiag → e ∈ R.marked P.ν :=
  fun _e he hd => R.binary_marked hν he hd

lemma not_binary_of_not_marked (hν : P.ν = R.L.nu) {l : PairId A.n}
    (hd : ¬ l.IsDiag) (hm : l ∉ R.marked P.ν) : l ∉ R.binarySet :=
  fun hb => hm (R.binary_marked hν hb hd)

variable {H : (Complete A.n).Subgraph} {d : ℝ} {M : ℕ} {deep : Bool}

lemma scheme_valid (hν : P.ν = R.L.nu) (hξ : 0 ≤ ξ)
    (hm : ∀ D : (Complete A.n).Subgraph,
      Disjoint H.edgeSet D.edgeSet →
      IsMatching Words.Route.meet (D.edgeSet \ R.regularSet S))
    (hr : ∀ i j, i ∈ H.verts → j ∉ H.verts → s(i,j) ∈ R.regularSet S)
    (hc : deep = false → H.Connected) :
    (R.scheme S P H d M ξ deep).Valid :=
  ⟨fun _e hb hd _hH => R.binary_marked hν hb hd, R.binary_disjoint S, hm, hr,
    R.gain_ge hξ, hc⟩

lemma word_matching (w : R.WordData S k Cdagger d₀) (he : R.binarySet = S.binarySet) :
    ∀ D : (Complete A.n).Subgraph,
      IsMatching Words.Route.meet (D.edgeSet \ R.regularSet S) :=
  fun D => w.matching he D

lemma word_matching_local (w : R.WordData S k Cdagger d₀)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet)) :
    ∀ D : (Complete A.n).Subgraph, Disjoint H.edgeSet D.edgeSet →
      IsMatching Words.Route.meet (D.edgeSet \ R.regularSet S) :=
  fun D hd => w.matching_local H hagree D hd

end
end NewtonI.Physical.Trial
