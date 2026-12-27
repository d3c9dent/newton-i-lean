import NewtonI.Outside.Setup
import NewtonI.Outside.Marked
import NewtonI.Outside.RankAgree
import NewtonI.Estimate.Weights
import NewtonI.Outside.Mass

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 8000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Append
open CoulombR3.Section3 CoulombR3.Section3.Exterior
set_option maxRecDepth 4000
variable {A : Cover.Family}

/-- Certificate scheme for the second history: same exterior data, own marked set. -/
def certScheme (S R : Trial A) (P : Ranks) (H : (Complete A.n).Subgraph) (d : ℝ) (M : ℕ)
    (ξ : ℝ) (deep : Bool) : Scheme (Fin A.n) where
  r :=
    { H := H
      F := S.marked P.ν
      reg := R.regularSet S
      n := ⌈d * Real.log R.N⌉₊
      M := M
      K := P.K
      g := P.g
      δ := P.δ }
  B := R.binarySet
  gain := ENNReal.ofReal (R.N ^ (6 * ξ))
  deep := deep
  gmin := min (CoulombR3.Section3.exteriorRank (R.marked P.ν) H)
    (CoulombR3.Section3.exteriorRank (S.marked P.ν) H)

variable (R S : Trial A)
variable {P : Ranks} {H : (Complete A.n).Subgraph} {d ξ : ℝ} {M : ℕ} {deep : Bool}
variable {c B C α ε : ℝ}

lemma cert_F :
    (certScheme S R P H d M ξ deep).r.F = S.marked P.ν := by
  simp [certScheme]

lemma cert_gmin :
    (certScheme S R P H d M ξ deep).gmin =
      (R.scheme S P H d M ξ deep).gmin := by
  simp [certScheme, scheme]

lemma sdiff_classical
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset) :
    (R.marked P.ν : Finset (Sym2 (Fin A.n))) \ H.edgeSet.toFinset =
      (S.marked P.ν : Finset (Sym2 (Fin A.n))) \ H.edgeSet.toFinset := by
  ext e
  simpa using congrArg (fun s => e ∈ s) hF

lemma halt_eq_of_sdiff
    (hF0 : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    {ret : Bool} {D : Support (Fin A.n)}
    (hd : Disjoint H.edgeSet D.edgeSet) :
    (R.scheme S P H d M ξ deep).haltRank ret D =
      (certScheme S R P H d M ξ deep).haltRank ret D := by
  have hagree : ∀ e, e ∉ H.edgeSet → (e ∈ R.marked P.ν ↔ e ∈ S.marked P.ν) := by
    intro e he
    have hnot : e ∉ H.edgeSet.toFinset := mt Set.mem_toFinset.mp he
    constructor
    · intro hm
      have : e ∈ R.marked P.ν \ H.edgeSet.toFinset := Finset.mem_sdiff.mpr ⟨hm, hnot⟩
      exact (Finset.mem_sdiff.mp (hF0 ▸ this)).1
    · intro hm
      have : e ∈ S.marked P.ν \ H.edgeSet.toFinset := Finset.mem_sdiff.mpr ⟨hm, hnot⟩
      exact (Finset.mem_sdiff.mp (hF0.symm ▸ this)).1
  unfold Scheme.haltRank Scheme.relative
  simp [scheme, rules, certScheme]
  split_ifs
  · rw [extra_eq_of_agree hagree hd]
  · exact exteriorRank_eq_of_agree hagree hd

lemma cert_valid (hν : P.ν = S.L.nu) (hξ : 0 ≤ ξ)
    (hagree : ∀ e, ¬ e.IsDiag → e ∉ H.edgeSet →
      (e ∈ R.binarySet ↔ e ∈ S.binarySet))
    (hm : ∀ D : (Complete A.n).Subgraph, Disjoint H.edgeSet D.edgeSet →
      IsMatching Words.Route.meet (D.edgeSet \ R.regularSet S))
    (hr : ∀ i j, i ∈ H.verts → j ∉ H.verts → s(i, j) ∈ R.regularSet S)
    (hc : deep = false → H.Connected) :
    (certScheme S R P H d M ξ deep).Valid := by
  refine ⟨?_, ?_, hm, hr, R.gain_ge hξ, hc⟩
  · intro e hb hd hnot
    have hbS : e ∈ S.binarySet := (hagree e hd hnot).1 hb
    exact S.binary_marked hν hbS hd
  · simpa [certScheme, scheme] using R.binary_disjoint S

lemma minimum_eq_of_sdiff
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    {ret : Bool} {D : Support (Fin A.n)}
    (hd : Disjoint H.edgeSet D.edgeSet) :
    (R.scheme S P H d M ξ deep).minimum ret D =
      (certScheme S R P H d M ξ deep).minimum ret D := by
  have hagree : ∀ e, e ∉ H.edgeSet → (e ∈ R.marked P.ν ↔ e ∈ S.marked P.ν) := by
    intro e he
    have hnot : e ∉ H.edgeSet.toFinset := mt Set.mem_toFinset.mp he
    constructor
    · intro hm
      exact (Finset.mem_sdiff.mp (hF ▸ Finset.mem_sdiff.mpr ⟨hm, hnot⟩)).1
    · intro hm
      exact (Finset.mem_sdiff.mp (hF.symm ▸ Finset.mem_sdiff.mpr ⟨hm, hnot⟩)).1
  have hrk := exteriorRank_eq_of_agree hagree hd
  simp [Scheme.minimum, jump, scheme, rules, certScheme, hrk]

lemma cert_n_eq :
    (certScheme S R P H d M ξ deep).r.n =
      (R.scheme S P H d M ξ deep).r.n := by
  simp [certScheme, scheme, rules]

lemma cert_B_eq :
    (certScheme S R P H d M ξ deep).B = (R.scheme S P H d M ξ deep).B := by
  simp [certScheme, scheme]

lemma cert_H_eq :
    (certScheme S R P H d M ξ deep).r.H =
      (R.scheme S P H d M ξ deep).r.H := by
  simp [certScheme, scheme, rules]


lemma agree_of_sdiff
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset) :
    ∀ e, e ∉ H.edgeSet → (e ∈ R.marked P.ν ↔ e ∈ S.marked P.ν) := by
  intro e he
  have hnot : e ∉ H.edgeSet.toFinset := mt Set.mem_toFinset.mp he
  constructor
  · intro hm
    exact (Finset.mem_sdiff.mp (hF ▸ Finset.mem_sdiff.mpr ⟨hm, hnot⟩)).1
  · intro hm
    exact (Finset.mem_sdiff.mp (hF.symm ▸ Finset.mem_sdiff.mpr ⟨hm, hnot⟩)).1


lemma weights_of_right
    (hval : (certScheme S R P H d M ξ deep).Valid)
    (hlim : (certScheme S R P H d M ξ deep).Limits P.r)
    (hsc : Scale P.K P.r (⌈d * Real.log R.N⌉₊) P.δ R.N c B C α ε)
    (ha : 0 < α) (hε : ε ≤ 1) (hn : 1 ≤ S.N) (hN : R.N = S.N)
    (hr : S.rankControl P c B)
    (hw : deep = false → Witness P.K P.r P.δ S.N (S.N ^ P.ζ) c B α ε H
      (S.marked P.ν) S.eventW S.partW)
    (hp : deep = true → Pairs H (S.marked P.ν) (S.N ^ P.ζ) (S.N ^ (1 - ε)) S.eventW) :
    Weights (certScheme S R P H d M ξ deep) P.r S.N (S.N ^ P.ζ) c B C α ε
      S.eventW S.partW :=
  ⟨hlim, hval, by simpa [certScheme, hN] using hsc, ha, S.prices hε hn, S.rank_budget hr,
    fun h => by simpa [certScheme, hN] using hw h,
    fun h => by simpa [certScheme, hN] using hp h⟩

lemma cert_limits (hdpos : 0 < d) (hM : 0 < M) (hlog : 0 < Real.log R.N)
    (hs : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H < P.g) :
    (certScheme S R P H d M ξ deep).Limits P.r := by
  refine ⟨Nat.ceil_pos.mpr (mul_pos hdpos hlog), hM, P.hk, P.hd, P.hu, rfl, rfl, ?_,
    min_le_right _ _⟩
  intro hdeep
  simpa [certScheme] using hs hdeep

end
end NewtonI.Physical.Trial
