import NewtonI.Dressed.Weights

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

/-- Lemma (l:dressed). Both directions, arbitrary common subintervals,
and independent choices of retained outside diagonal terms. -/
theorem lemma_dressed (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (h : R.SameCell S e) (hn : Allowance R.N c ξ) (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (J : Finset (Outside e.l e.r)) (K : Finset (Outside e.r e.l)) :
    Uniform (R.pairSystem S e J K) (R.N^(6*ξ)) := by
  obtain ⟨W,G,hw,hg,hs,he⟩ := R.mutual_profile S a.stopped b.stopped h
  obtain ⟨I,F,D,hD,hd,hm⟩ := R.paid_extras S a b h hn.1 J K
  have hh (s t u : ℝ) (hu : u ∈ uIcc s t) : W.amp s u * W.amp u t = W.amp s t := by
    rw [hg]; exact A.amp_mul hu
  have hbound (t : ℝ) (ht : t ∈ R.commonSet S) :
      2*profileCost A*W.Ω t^2 * ‖(rotate (R.pairSystem S e J K)).L t-G.L t‖ ≤ total D t := by
    rw [hw,he ht]; exact hD t ht
  have hu := Dress.of_profile (J:=rotate (R.pairSystem S e J K)) (D:=D) W (R.common_T S)
    (profile_one A) A.b1 hh hs hbound
  have nn := (Real.rpow_pos_of_pos R.nn (6*ξ)).le
  exact unrotate nn (hu.uniform_of_price hn.1.rate_pos nn
    (paid D hn (one_le_pow₀ A.b1) hp (R.common_short S) hd hm))

end
end NewtonI.Physical.Trial
