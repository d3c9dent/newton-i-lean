import NewtonI.Single.NewMoment

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}
open Particles Physical Physical.Trial Physical.Prefix
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s v Z Y : ℝ} {i j : Fin A.n}

lemma common_total {x : ℝ} (r : 20000000000 ≤ x) : common x ≤ total x 1 := by
  unfold common total
  have x₀ : 1 ≤ x := by linarith
  have b : x ≤ x^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg x),b,x₀]

lemma depth_response (hm : profilePower A = bg.p) (hb : 20000000000 ≤ A.b)
    (hH : A.H ≤ Real.log A.b) 
    (p : R.Stopped) (q : S.Stopped) (h : R.deep e) (k : S.deep e)
    (pin : s ∈ R.traverse p h) (pin' : s ∈ S.traverse q k)
    (hs : s ∈ R.commonSet S) (ht : t ∈ R.commonSet S)
    {x y f : ℝ → R3} (data : Input s t x y f Z) (zero : x s = 0)
    (bound : ∀ u ∈ uIcc s t, ‖f u‖ ≤ (2*R.kernel S e e u+A.H)*‖x u‖) :
    ‖x t‖ ≤ A.b^slowPower (centrePow bg)*Z := by
  have hi := through_pin hm p q h k pin pin'
  have hj : (∫ t in R.commonSet S, R.nearestGap S e e t*R.kernel S e e t) ≤
      near A.b (centrePow bg) := by
    have j := (R.two_mixed S p q h.1 k.1 measurableSet_Icc (Subset.refl (R.commonSet S))).2
    unfold near
    linarith only [j,(angle hm p h.1).2,(angle hm q k.1).2]
  let m := max 1 (∫ t in R.commonSet S, R.kernel S e e t)
  have hM : 1 ≤ m := le_max_left ..
  have hB := common_one (one_le_pow₀ A.b1 (n:=centrePow bg))
  have hU := (R.common_left S).trans (unit R)
  have hC := R.kernel_cont S e e (R.common_left S) (R.common_right S)
  have hF : ContinuousOn (fun u => 2*R.kernel S e e u+A.H) (R.commonSet S) :=
    (continuousOn_const.mul hC).add continuousOn_const
  have h := toll_final hM hB A.field.nn hU (unit R (R.G.nearest e)) (hU hs) hC
    (le_max_right ..) hi hj
  have o : min s t ≤ max s t := min_le_max
  have sub : Icc (min s t) (max s t) ⊆ R.commonSet S := uIcc_subset_Icc hs ht
  have bnd (u) (hu : u ∈ R.commonSet S) : 0 ≤ 2*R.kernel S e e u+A.H :=
    add_nonneg (mul_nonneg (by norm_num) (R.kernel_nonneg S e e u)) A.field.nn
  have g := slow_price (k:=centrePow bg) hb hH (le_refl (1:ℝ))
  rw [mul_one] at g
  apply le_trans _ (mul_le_mul_of_nonneg_right g data.nn)
  refine response_zero (s:=s) (t:=t) ⟨R.G.τ e,S.G.τ e,s,fun u => 2*R.kernel S e e u+A.H,
    o,?_,hM,hB,hF.mono sub,fun _ hu => bnd _ (sub hu),?_⟩ data zero rfl (common_total (hb.trans (le_self_pow₀ A.b1 (by unfold centrePow;omega)))) bound
  · linarith [(hU (sub (left_mem_Icc.mpr o))).1,(hU (sub (right_mem_Icc.mpr o))).2]
  rw [intervalIntegral.integral_of_le o,← integral_Icc_eq_integral_Ioc]
  refine le_trans ?_ h
  exact setIntegral_mono_set (((toll_cont ..).continuousOn.mul hF).integrableOn_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc (fun u hu =>
      mul_nonneg (toll_nn hM hB ..) (bnd u hu))) sub.eventuallySubset

end
end NewtonI.Slow
