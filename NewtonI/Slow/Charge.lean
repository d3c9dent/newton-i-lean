import NewtonI.Slow.Both

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q M a b c K B d : ℝ}

open scoped Interval
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}
variable {f : ℝ → ℝ} {H : ℝ}

lemma toll_charge (hM : 1 ≤ M) (hB : 1 ≤ B) (hf : ContinuousOn f (Icc a b))
    (h : (∫ u in Icc a b, f u) ≤ M)
    (k : (∫ u in Icc a b, |u-z| *f u) ≤ B)
    (j : (∫ u in Icc a b, min |u-c| |u-d| *f u) ≤ J) :
    (∫ u in Icc a b, toll M B z c d u*f u) ≤ 2+2*J := by
  let g (u : ℝ) := |u-z| * f u
  let l (u : ℝ) := min |u-c| |u-d| *f u
  have hg : IntegrableOn g (Icc a b) := (((continuousOn_id.sub continuousOn_const).abs).mul hf).integrableOn_Icc
  have hl : IntegrableOn l (Icc a b) := (((continuousOn_id.sub continuousOn_const).abs.inf
    (continuousOn_id.sub continuousOn_const).abs).mul hf).integrableOn_Icc
  have e : (fun u => toll M B z c d u*f u) =
      fun u => M⁻¹*f u + B⁻¹*g u + 2*l u := by
    ext u
    unfold g l toll rad
    ring
  have hx : IntegrableOn (fun u => M⁻¹*f u + B⁻¹*g u) (Icc a b) :=
    (hf.integrableOn_Icc.const_mul _).add (hg.const_mul _)
  rw [e,integral_add hx (hl.const_mul _),
    integral_add (hf.integrableOn_Icc.const_mul _) (hg.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  have hm : 0 < M := by linarith
  have hb : 0 < B := by linarith
  have i := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm.le)
  have w := mul_le_mul_of_nonneg_left k (inv_nonneg.mpr hb.le)
  rw [inv_mul_cancel₀ hm.ne'] at i
  rw [inv_mul_cancel₀ hb.ne'] at w
  unfold g l
  linarith only [i,w,j]

lemma dist_unit {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

lemma toll_final (hM : 1 ≤ M) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (h₀ : Icc a b ⊆ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hf : ContinuousOn f (Icc a b))
    (h : (∫ u in Icc a b, f u) ≤ M)
    (k : (∫ u in Icc a b, |u-z| *f u) ≤ B)
    (j : (∫ u in Icc a b, min |u-c| |u-d| *f u) ≤ J) :
    (∫ u in Icc a b, toll M B z c d u*(2*f u+H)) ≤ 4+4*J+4*H := by
  let T := toll M B z c d
  have hi : IntegrableOn (fun u => T u*f u) (Icc a b) :=
    ((toll_cont ..).continuousOn.mul hf).integrableOn_Icc
  have he : IntegrableOn (fun u => T u*(2*f u+H)) (Icc a b) :=
    ((toll_cont ..).continuousOn.mul ((continuousOn_const.mul hf).add continuousOn_const)).integrableOn_Icc
  have il : IntegrableOn (fun _ => 4*H) (Icc a b) := continuousOn_const.integrableOn_Icc
  have hl : (∫ _ in Icc a b, 4*H) ≤ 4*H := by
    calc
      _ ≤ ∫ _ in Icc (0:ℝ) 1, 4*H :=
        setIntegral_mono_set continuousOn_const.integrableOn_Icc
          (Eventually.of_forall (fun _ => show 0 ≤ 4*H by positivity)) (Eventually.of_forall h₀)
      _ = _ := by simp
  refine (setIntegral_mono_on he ((hi.const_mul 2).add il) measurableSet_Icc ?_).trans ?_
  · intro u hu
    have hd := (div_le_self (abs_nonneg (u-z)) hB).trans (dist_unit (h₀ hu) hz)
    have ht : T u ≤ 4 := by
      unfold T toll rad
      linarith only [div_le_self zero_le_one hM, hd,(min_le_left |u-c| |u-d|).trans (dist_unit (h₀ hu) hc)]
    change T u*(2*f u+H) ≤ 2*(T u*f u)+4*H
    linarith only [mul_le_mul_of_nonneg_right ht hH]
  change (∫ u in Icc a b, 2*(T u*f u)+4*H) ≤ _
  rw [integral_add (hi.const_mul 2) il,integral_const_mul]
  unfold T
  linarith only [hl,toll_charge hM hB hf h k j]

end
end NewtonI.Slow


