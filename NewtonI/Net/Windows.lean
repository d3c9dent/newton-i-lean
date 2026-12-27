import NewtonI.Net.Slow
import CoulombR3.Section1.Net

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Occupation.Curve
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500

variable {A : Cover.Family} {U₀ U t u p d : ℝ} {K : ℕ} {X Y : Curve A U₀ K}

lemma ball_cover {E : Set ℝ} {c r L : ℝ} (hr : 0 ≤ r) (hl : 2*r ≤ L)
    (h : ∀ t ∈ E, |t-c| ≤ r) : CoveredByIntervals E 1 L := by
  refine ⟨1,fun _ => (c-r,c+r),le_rfl,fun _ => ⟨by dsimp; linarith,by dsimp; linarith⟩,?_⟩
  intro t ht
  have h' := abs_le.mp (h t ht)
  exact mem_iUnion.mpr ⟨0,show t ∈ Icc (c-r) (c+r) from ⟨by linarith,by linarith⟩⟩

lemma window_cover (hn : 0 < (A.n:ℝ)) (hU : U₀ ≤ U) (hp : 0 < p)
    (hvol : volume (X.dom Y ∩ {v | ‖X.y Y v‖ ≤ 2*p}) ≤ ENNReal.ofReal (p/(2*U)))
    (hd : 0 < d) (hr : p/U ≤ d) (hw : window A.n U K ≤ C₂ K*d) :
    CoveredByIntervals (X.dom Y ∩ {v | ‖X.y Y v‖ ≤ p}) (4*K+1) ((48+2*C₂ K)*d) := by
  let F (i : ℕ) := {v | v ∈ X.dom Y ∧ ‖X.y Y v‖ ≤ p ∧ X.away Y U v ∧ (X.signature Y v).card = i}
  let G (r : ℝ) := {v | |v-r| ≤ window A.n U K}
  let L := (48+2*C₂ K)*d
  have hu := X.positive.trans_le hU
  have hh (i : ℕ) (_ : i ∈ Finset.range (2*K+1)) : CoveredByIntervals (F i) 1 L := by
    rcases (F i).eq_empty_or_nonempty with he|⟨t,ht,h₁,at',et⟩
    · rw [he]
      exact CoveredByIntervals.mono_card (by decide) (CoveredByIntervals.empty _)
    apply ball_cover (c:=t) (r:=24*p/U) (by positivity)
    · unfold L
      rw [mul_div_assoc]
      linarith only [hr,mul_pos (C₂_pos K) hd]
    intro u hx
    obtain ⟨h',h₂,au,eu⟩ := hx
    rcases le_total t u with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact short_hits hU hp ht h' (same at' au (ordered (et.trans eu.symm))) h₁ h₂ hvol h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact short_hits hU hp h' ht (same au at' (ordered (eu.trans et.symm))) h₂ h₁ hvol h
  have hg (r : ℝ) (_ : r ∈ X.cuts Y) : CoveredByIntervals (G r) 1 L := by
    exact ball_cover (window_pos hn hu K).le (by unfold L; linarith) (fun _ hv => hv)
  have hf := CoveredByIntervals.biUnion_finset _ (E:=F) (C:=fun _ => 1) hh
  have hh' := CoveredByIntervals.biUnion_finset _ (E:=G) (C:=fun _ => 1) hg
  refine CoveredByIntervals.mono_card ?_ (CoveredByIntervals.mono_set ?_ (hf.union hh'))
  · simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_range]
    have h' := X.card Y
    omega
  · rintro t ⟨ht,ht'⟩
    by_cases ha : X.away Y U t
    · left
      have h : (X.signature Y t).card ≤ 2*K := (Finset.card_filter_le _ _).trans (X.card Y)
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le h),ht,ht',ha,rfl⟩
    · right
      unfold away at ha
      push Not at ha
      obtain ⟨r,hr,h⟩ := ha
      exact mem_iUnion₂.mpr ⟨r,hr,h.le⟩

end
end NewtonI.Occupation.Curve
