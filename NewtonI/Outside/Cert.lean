import NewtonI.Outside.Dual
import NewtonI.Estimate.Layer

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Append
open CoulombR3.Section3 CoulombR3.Section3.Exterior
set_option maxRecDepth 4000
variable {A : Cover.Family} (R S : Trial A)
variable {P : Ranks} {H : (Complete A.n).Subgraph} {d ξ : ℝ} {M : ℕ} {deep : Bool}

lemma cert_index_le
    (hval : (R.scheme S P H d M ξ deep).Valid)
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H < P.g)
    {ret : Bool} {D : Support (Fin A.n)}
    (hc : D.Connected)
    (hi : (R.scheme S P H d M ξ deep).index ret D ≤ P.r)
    (hd : Disjoint H.edgeSet D.edgeSet)
    (hmeet : ret = true → (H.verts ∩ D.verts).Nonempty)
    (hroom : (R.scheme S P H d M ξ deep).CommonRoom ret D P.r) :
    (certScheme S R P H d M ξ deep).index ret D ≤ P.r := by
  by_cases hr : (R.scheme S P H d M ξ deep).relative ret = true
  · have hd0 : deep = false := by
      simpa [Scheme.relative, scheme] using (Bool.and_eq_true_iff.mp hr).2
    have hret : ret = true := by
      simpa [Scheme.relative, scheme] using (Bool.and_eq_true_iff.mp hr).1
    have hsplit := extra_union (F := S.marked P.ν) (hval.conn hd0) hc hd (hmeet hret)
    have hex := extra_eq_of_agree (agree_of_sdiff R S hF) hd
    have hgS : CoulombR3.Section3.exteriorRank (S.marked P.ν) H < P.g := hsmallS hd0
    have hidxS : (certScheme S R P H d M ξ deep).index ret D =
        CoulombR3.Section3.exteriorRank (S.marked P.ν) H + extra (S.marked P.ν) H D := by
      have hrel : (certScheme S R P H d M ξ deep).relative ret = true := by
        unfold Scheme.relative certScheme
        unfold Scheme.relative scheme at hr
        exact hr
      unfold Scheme.index Scheme.root
      rw [ite_eq_left hrel, cert_H_eq R S]
      simpa [certScheme, scheme, rules] using hsplit
    have hroomR : extra (R.marked P.ν) H D + P.g ≤ P.r := by
      simpa [scheme, rules] using hroom hr
    rw [hidxS, ← hex]
    omega
  · have hidxR : (R.scheme S P H d M ξ deep).index ret D =
        CoulombR3.Section3.exteriorRank (R.marked P.ν) D := by
      unfold Scheme.index Scheme.root scheme rules
      by_cases hret : ret = true
      · by_cases hdeep : deep = false
        · exact (hr (by simp [Scheme.relative, scheme, hret, hdeep])).elim
        · simp [Scheme.relative, scheme, hret, hdeep]
      · simp [Scheme.relative, scheme, hret]
    have hidxS : (certScheme S R P H d M ξ deep).index ret D =
        CoulombR3.Section3.exteriorRank (S.marked P.ν) D := by
      unfold Scheme.index Scheme.root certScheme
      by_cases hret : ret = true
      · by_cases hdeep : deep = false
        · have : (R.scheme S P H d M ξ deep).relative ret = true := by
            simp [Scheme.relative, scheme, hret, hdeep]
          exact (hr this).elim
        · simp [Scheme.relative, certScheme, hret, hdeep]
      · simp [Scheme.relative, certScheme, hret]
    rw [hidxS, ← exteriorRank_eq_of_agree (agree_of_sdiff R S hF) hd, ← hidxR]
    exact hi

lemma cert_room
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    {ret : Bool} {D : Support (Fin A.n)}
    (hd : Disjoint H.edgeSet D.edgeSet)
    (hroom : (R.scheme S P H d M ξ deep).CommonRoom ret D P.r) :
    (certScheme S R P H d M ξ deep).CommonRoom ret D P.r := by
  intro hrS
  have hr : (R.scheme S P H d M ξ deep).relative ret = true := by
    unfold Scheme.relative scheme
    unfold Scheme.relative certScheme at hrS
    exact hrS
  have hex := extra_eq_of_agree (agree_of_sdiff R S hF) hd
  change extra (S.marked P.ν) H D + P.g ≤ P.r
  have := hroom hr
  change extra (R.marked P.ν) H D + P.g ≤ P.r at this
  simpa [hex] using this

lemma takes_cert
    (hval : (R.scheme S P H d M ξ deep).Valid)
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H < P.g)
    {ret : Bool} {D : Support (Fin A.n)}
    (ht : D ∈ (R.scheme S P H d M ξ deep).takes ret P.r) :
    D ∈ (certScheme S R P H d M ξ deep).takes ret P.r := by
  simp only [Scheme.takes, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  obtain ⟨hc, hp, hle, hi, hd, hmeet, hroom⟩ := ht
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < (realPart D (certScheme S R P H d M ξ deep).B).edgeSet.ncard
    rw [cert_B_eq R S]
    exact hp
  · change (realPart D (certScheme S R P H d M ξ deep).B).edgeSet.ncard ≤
      (certScheme S R P H d M ξ deep).r.n
    rw [cert_B_eq R S, cert_n_eq R S]
    exact hle
  · exact cert_index_le R S hval hF hsmallS hc hi hd hmeet hroom
  · change Disjoint (certScheme S R P H d M ξ deep).r.H.edgeSet D.edgeSet
    rw [cert_H_eq R S]
    exact hd
  · intro hret
    change ((certScheme S R P H d M ξ deep).r.H.verts ∩ D.verts).Nonempty
    rw [cert_H_eq R S]
    exact hmeet hret
  · exact cert_room R S hF hd hroom

lemma cutoff_eq_of_sdiff
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    {ret : Bool} {D : Support (Fin A.n)}
    (hd : Disjoint H.edgeSet D.edgeSet) :
    (R.scheme S P H d M ξ deep).cutoff ret
        ((R.scheme S P H d M ξ deep).haltRank ret D) ↔
      (certScheme S R P H d M ξ deep).cutoff ret
        ((certScheme S R P H d M ξ deep).haltRank ret D) := by
  rw [halt_eq_of_sdiff R S hF hd]
  simp [Scheme.cutoff, Scheme.relative, scheme, rules, certScheme]

lemma Layer.to_cert {ret : Bool} {n : ℕ} {cut : Bool} {l : ℕ}
    {U : Finset (Support (Fin A.n))}
    (Lyr : Layer (R.scheme S P H d M ξ deep) ret P.r n cut l U)
    (hval : (R.scheme S P H d M ξ deep).Valid)
    (hF : R.marked P.ν \ H.edgeSet.toFinset = S.marked P.ν \ H.edgeSet.toFinset)
    (hsmallS : deep = false →
      CoulombR3.Section3.exteriorRank (S.marked P.ν) H < P.g) :
    Layer (certScheme S R P H d M ξ deep) ret P.r n cut l U := by
  refine ⟨?_, Lyr.extra, ?_, ?_, ?_, ?_⟩
  · simpa [cert_n_eq R S] using Lyr.count
  · intro D hD
    exact takes_cert R S hval hF hsmallS (Lyr.take D hD)
  · intro D hD
    change (realPart D (certScheme S R P H d M ξ deep).B).edgeSet.ncard = n
    rw [cert_B_eq R S]
    exact Lyr.real D hD
  · intro D hD
    have hd := (Finset.mem_filter.mp (Lyr.take D hD)).2.2.2.2.2.1
    exact (cutoff_eq_of_sdiff R S hF hd).symm.trans (Lyr.test D hD)
  · intro D hD
    have hd := (Finset.mem_filter.mp (Lyr.take D hD)).2.2.2.2.2.1
    have hm := Lyr.min D hD
    rwa [minimum_eq_of_sdiff R S hF hd] at hm

end
end NewtonI.Physical.Trial
