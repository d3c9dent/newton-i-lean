import NewtonI.Predict.Near

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}
namespace Hard
variable (L : Hard P bg e t)
include L

lemma close (hu : u ∈ P.P.J) (hs : |u-max t 0| ≤ width P.N) :
    ‖diffX P e t u‖ < ‖P.P.y e.l e.r u‖/2 := by
  let F := fun r => ‖diffX P e t r‖ - ‖P.P.y e.l e.r r‖/2
  have sub := uIcc_subset_Icc L.anchor hu
  have hf : ContinuousOn F (uIcc (max t 0) u) :=
    ((cx.mono sub).norm).sub (((P.P.cy e.l e.r).mono sub).norm.div_const _)
  have hi : F (max t 0) < 0 := by
    unfold F
    rw [diffX,L.start.1,sub_self,norm_zero,sub_neg]
    exact half_pos (P.P.rr e.ne L.anchor)
  refine sub_neg.mp (barrier (a:=max t 0) (b:=u) (f:=F) hf hi ?_)
  intro r hr h
  have z := sub hr
  have q : ∀ v ∈ uIoc (max t 0) r, ‖diffV P e t v‖ ≤ width P.N := by
    intro v hv
    have hm := uIoc_subset_uIcc hv
    have hq := uIcc_subset_uIcc_left hr hm
    have hg := L.comparison (sub hq) ((Kepler.Arc.abs_sub_mono hq).trans hs)
      (fun w hw => sub_nonpos.mp (h w (uIcc_subset_uIcc_left hm hw)))
    exact (le_add_of_nonneg_right (integral_nonneg (fun _ => norm_nonneg _))).trans hg
  have x : diffX P e t (max t 0) = 0 := by rw [diffX,L.start.1,sub_self]
  have y := position (t:=t) (e:=e) L.anchor z
  rw [x,sub_zero] at y
  apply sub_neg.mpr
  rw [y]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const q).trans_lt
    (by rw [mul_comm]; exact L.strict z)

lemma near_estimate (hu : u ∈ P.P.J) (hs : |u-max t 0| ≤ width P.N) :
    (∫ r in uIcc (max t 0) u, ‖P.P.force e.l e.r r - guess P e t r‖) ≤ width P.N := by
  have sub := uIcc_subset_Icc L.anchor hu
  have h := L.comparison hu hs fun r hr =>
    (L.close (sub hr) ((Kepler.Arc.abs_sub_mono hr).trans hs)).le
  have i : IntegrableOn (fun r => ‖P.P.force e.l e.r r - guess P e t r‖)
      (uIcc (max t 0) u) :=
    (((P.P.cforce _ _).integrableOn_Icc.mono_set sub).sub
      ((model P).force_int _).integrableOn).norm
  have j : IntegrableOn (fun r => ‖diffF P e t r‖) (uIcc (max t 0) u) :=
    (cf.norm.integrableOn_Icc.mono_set sub)
  refine (setIntegral_mono_on i j measurableSet_uIcc ?_).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  intro r hr
  rw [kick_eq (sub hr),diffF,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

lemma window :
    (∫ r in P.P.J ∩ {r | |r-max t 0| ≤ width P.N},
      ‖P.P.force e.l e.r r - guess P e t r‖) ≤ 2*width P.N := by
  let a := max t 0
  let l := max 0 (a-width P.N)
  let d := min P.P.s (a+width P.N)
  have ha : a ∈ P.P.J := L.anchor
  have hw := L.toBudget.width_pos
  have q : l ≤ a := max_le ha.1 (by linarith only [hw])
  have z : a ≤ d := le_min ha.2 (by linarith only [hw])
  have hl : l ∈ P.P.J := ⟨le_max_left ..,q.trans ha.2⟩
  have hd : d ∈ P.P.J := ⟨ha.1.trans z,min_le_left ..⟩
  have left := L.near_estimate hl (by rw [abs_of_nonpos (sub_nonpos.mpr q)]
                                      linarith only [show a-width P.N ≤ l from le_max_right ..])
  have right := L.near_estimate hd (by rw [abs_of_nonneg (sub_nonneg.mpr z)]
                                       linarith only [show d ≤ a+width P.N from min_le_right ..])
  have eq : P.P.J ∩ {r | |r-max t 0| ≤ width P.N} = Icc l d := by
    ext r
    simp only [mem_inter_iff,mem_Icc,Prefix.J,mem_ofPred_eq,abs_le,l,d,a,max_le_iff,le_min_iff]
    constructor
    · rintro ⟨⟨h,k⟩,g,j⟩; exact ⟨⟨h,by linarith⟩,k,by linarith⟩
    rintro ⟨⟨h,k⟩,g,j⟩;exact ⟨⟨h,g⟩,by linarith,by linarith⟩
  have i : IntegrableOn (fun r => ‖P.P.force e.l e.r r - guess P e t r‖) P.P.J :=
    ((P.P.cforce _ _).integrableOn_Icc.sub ((model P).force_int _).integrableOn).norm
  rw [uIcc_of_ge q,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le q] at left
  rw [uIcc_of_le z,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le z] at right
  rw [eq,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (q.trans z),
    ←intervalIntegral.integral_add_adjacent_intervals
      (i.mono_set (uIcc_subset_Icc hl ha) |>.intervalIntegrable)
      (i.mono_set (uIcc_subset_Icc ha hd) |>.intervalIntegrable),two_mul]
  exact add_le_add left right

end Hard

end
end NewtonI.Predict

