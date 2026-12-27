import NewtonI.Restore.Angle

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}


variable {e : Edge A.n} {v C D : ℝ} {bg : Background}

lemma initial_impulse (ht : t ∈ P.commonSet Q) :
    (2:ℝ) • impact P Q e.l e.r t =
      (Slow.w P Q e t - Slow.w P Q e 0) - Slow.err P Q e 0 t -
        ∫ u in (0:ℝ)..t, Slow.field P Q e u := by
  have a := uIcc_subset_Icc (show 0 ∈ P.commonSet Q from ⟨le_rfl,P.common_zero Q⟩) ht
  have hx := Linear.segment_ftc
    (x:=fun r => Slow.w P Q e r - Slow.err P Q e 0 r)
    (g:=fun r => Slow.sec P Q e r + Slow.field P Q e r)
    (fun r hr => (Slow.dw P Q e 0 (a hr)).mono a)
    (((Slow.csec P Q e).add (Slow.cfield P Q e)).mono a)
  rw [show Slow.err P Q e 0 0 = 0 by simp [Slow.err],sub_zero,
    intervalIntegral.integral_add ((Slow.csec P Q e).mono a).intervalIntegrable
      ((Slow.cfield P Q e).mono a).intervalIntegrable] at hx
  have h : (∫ u in (0:ℝ)..t, Slow.sec P Q e u) = (2:ℝ) • impact P Q e.l e.r t := by
    rw [kick_integral P Q e ht,← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr (fun u hu => Slow.secant P Q e (a hu))
  rw [← h,eq_sub_iff_add_eq,hx]
  abel

lemma paired_impact (h : ∀ t ∈ P.commonSet Q, Slow.phase P Q e t ≤ C)
    (f : ∀ t ∈ P.commonSet Q, ‖Slow.field P Q e t‖ ≤ (A.H+1)*C)
    (a : Partial P Q e.l e.r r) (b : Partial P Q e.r e.l r)
    (h₁ : 4*r ≤ C) (h₂ : 0 ≤ C) : Small P Q e.l e.r ((4+A.H)*C) := by
  intro t ht
  have w (u) (hu : u ∈ P.commonSet Q) : ‖Slow.w P Q e u‖ ≤ C :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (h u hu)
  have v : (0:ℝ) ∈ P.commonSet Q := ⟨le_rfl,P.common_zero Q⟩
  have m := A.field.nn
  have k : ‖∫ u in (0:ℝ)..t, Slow.field P Q e u‖ ≤ (A.H+1)*C := by
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun _ hu => f _ (uIcc_subset_Icc v ht (uIoc_subset_uIcc hu)))).trans
      (mul_le_of_le_one_right (by positivity)
        (Slow.dist_unit (Slow.unit P (P.common_left Q ht)) (Slow.unit P P.P.zero)))
  have hj : ‖(2:ℝ) • impact P Q e.l e.r t‖ ≤ ((C+C)+C)+(A.H+1)*C := by
    rw [initial_impulse (e:=e) ht]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (w _ ht) (w _ v)))
        ((partial_osc a b v ht).trans h₁))) k)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hj
  linarith [mul_nonneg m h₂]

def pairCost (bg : Background) (P : Trial A) (r Y v : ℝ) :=
  (4+A.H)*(A.b^Slow.basePower bg*P.N^(3*v)*(4*r + Slow.diffCost P v Y))

theorem paired (k : Slow.charge bg A) (hv : 0 ≤ v)
    (p : Slow.Small P e v) (q : Slow.Small Q e v) (m : Slow.aligned P Q e)
    (h : Bounded P Q e Y) (hs : s ∈ P.commonSet Q) (z : Slow.phase P Q e s = 0)
    (a : Partial P Q e.l e.r r) (b : Partial P Q e.r e.l r) (hr : 0 ≤ r) :
    Small P Q e.l e.r (pairCost bg P r Y v) := by
  have data (t) (ht : t ∈ P.commonSet Q) : Slow.Data P Q e s t v Y (4*r) :=
    ⟨p,q,hs,ht,fun _ hu => x_test (uIcc_subset_Icc hs ht hu)
      (h _ (uIcc_subset_Icc hs ht hu)).2,fun _ hu => partial_osc a b hs (uIcc_subset_Icc hs ht hu)⟩
  let L := A.b^Slow.basePower bg*P.N^(3*v)*(4*r + Slow.diffCost P v Y)
  have cap (u) (hu : u ∈ P.commonSet Q) : Slow.phase P Q e u ≤ L := by
    have f := Slow.first k hv (data u hu) m
    rw [Slow.bill,z,zero_add] at f
    exact f
  have hd := (data s hs).cost
  have hb : 0 ≤ 4*r := by positivity
  have l : 4*r + Slow.diffCost P v Y ≤ L := le_mul_of_one_le_left (add_nonneg hb hd)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ A.b1) (Real.one_le_rpow P.one (by positivity)))
  refine paired_impact cap ?_ a b (by linarith only [hd,l]) (by linarith only [hd,hb,l])
  intro u hu
  have h₁ := (data u hu).drift right_mem_uIcc
  have h₂ : ‖Slow.x P Q e u‖ ≤ L :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (cap u hu)
  apply (norm_le_norm_sub_add _ (Slow.shift P Q e u)).trans
  have h₃ := (Slow.shift_le (e:=e) hu).trans (mul_le_mul_of_nonneg_left h₂ A.field.nn)
  linarith only [h₁,h₃,l,hb]

end
end NewtonI.Restore
