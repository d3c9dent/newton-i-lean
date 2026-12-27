import NewtonI.Dressed.Kernel
import NewtonI.Dress.Extend

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

open Series Dress Transfer Linear
set_option synthInstance.maxSize 8192
variable (S : Trial A) {P : Ranks}

theorem paid_extras (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A)) (h : R.SameCell S e)
    (hn : Sizes R.N c ξ) (J : Finset (Outside e.l e.r)) (K : Finset (Outside e.r e.l)) :
    Majorized (R.commonTime S) (rate R.N ξ) ((headBound R.N ξ)^4) (4*massBound R.N ξ)
      (fun t => 2*profileCost A*R.Ω e t^2 *
        ‖(rotate (R.pairSystem S e J K)).L t-(R.mutualSystem S e).withCentre.L t‖) := by
  have hl : e.touch e.l := Or.inl rfl
  have hr : e.touch e.r := Or.inr rfl
  have ht : R.commonTime S ∈ R.P.J := ⟨R.common_zero S,min_le_left _ _⟩
  have hu : R.commonTime S ∈ S.P.J := ⟨R.common_zero S,min_le_right _ _⟩
  apply (hn.combine_four
    ((R.side_paid a hn h.left hl hr e.ne).trim ht)
    ((S.side_paid b hn h.right hl hr e.ne).trim hu)
    ((R.side_paid a hn h.left hr hl e.ne.symm).trim ht)
    ((S.side_paid b hn h.right hr hl e.ne.symm).trim hu)).mono
  intro t ht
  have hm := zero_le_one.trans (profile_one A)
  apply (mul_le_mul_of_nonneg_left (R.pair_extra S e J K t)
    (by positivity : 0 ≤ 2*profileCost A * R.Ω e t^2)).trans
  rw [mul_add]
  exact add_le_add (R.charged_side S h J ht) (R.charged_side S h K ht)

lemma common_T : R.commonTime S ≤ A.T := (min_le_left _ _).trans R.P.duration

theorem mutual_profile (s : R.Stopped) (v : S.Stopped) (h : R.SameCell S e) :
    ∃ (W : Profile A.T A.b (profileCost A) (diagPower A)) (G : Linear.System 0 A.T Phase),
      W.Ω = R.Ω e ∧ W.amp = A.amp (A.H+2) (R.seed e) ∧ Controls W G ∧
        EqOn G.L (R.mutualSystem S e).withCentre.L (R.commonSet S) := by
  have hm : 0 ≤ A.H+2 := add_nonneg A.field.nn (by norm_num)
  obtain ⟨W,h₁,h₂,g⟩ := A.profile (R.P.valid R.init h.left) hm
  obtain ⟨G,hg,h₃⟩ := Dress.extend (J:=(R.mutualSystem S e).withCentre) g.joint
    (R.common_T S) (fun t ht => (centre_sub t).trans (R.mutual_bound S s v h ht))
  exact ⟨W,G,h₁,h₂,hg,h₃⟩

end
end NewtonI.Physical.Trial
