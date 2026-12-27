import NewtonI.Slow.Numerics
import NewtonI.Slow.Charge
import NewtonI.Slow.Response
import NewtonI.Coordinates.Loads
import NewtonI.Diagonal.Uniform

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

open Particles Physical Physical.Trial Physical.Prefix
open scoped Interval
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s t u v Z Y : ℝ} {i j : Fin A.n}

structure Small (R : Trial A) (e : Edge A.n) (v : ℝ) : Prop where
  stop : R.Stopped
  listed : R.G.fuse R.L e
  low : R.G.Q e ≤ R.N^(-(1/3:ℝ)+v)

lemma unit (R : Trial A) : R.P.J ⊆ Icc (0:ℝ) 1 :=
  Icc_subset_Icc le_rfl (R.P.duration.trans (A.short.le.trans (by norm_num)))

lemma loaded (p : Small R e v) (hm : profilePower A = bg.p)
    {I : Set ℝ} (h : I ⊆ R.P.J) :
    (∫ t in I, (R.G.path e).D t) ≤ R.N^(3*v)*(A.b^centrePow bg)^3 := by
  have g : R.G.star e ≤ R.N^(3*v)*R.K^3 :=
    R.G.star_of_listed R.L (R.sizes p.stop) p.stop.tests p.listed p.low
  refine le_trans ?_ ((R.D_int_le_star e).trans (g.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (R.sizes p.stop).one) (R.pin_K_bound hm A.large) 3)
      (Real.rpow_nonneg R.nn.le _))))
  exact setIntegral_mono_set ((R.G.path e).cD.integrableOn_Icc (μ:=volume))
    (ae_restrict_of_forall_mem measurableSet_Icc (fun _ ht => (R.G.path e).D_nn ht))
    h.eventuallySubset

lemma total_bound (hm : profilePower A = bg.p) (p : Small R e v) (q : Small S e v) :
    (∫ t in R.commonSet S, R.kernel S e e t) ≤ total (A.b^centrePow bg) (R.N^(3*v)) := by
  have i : IntegrableOn (R.kernel S e e) (R.commonSet S) :=
    (R.kernel_cont S e e (R.common_left S) (R.common_right S)).integrableOn_Icc
  have k : IntegrableOn (fun t => (R.G.path e).D t) (R.commonSet S) :=
    ((R.G.path e).cD.mono (R.common_left S)).integrableOn_Icc
  have l : IntegrableOn (fun t => (S.G.path e).D t) (R.commonSet S) :=
    ((S.G.path e).cD.mono (R.common_right S)).integrableOn_Icc
  apply (setIntegral_mono_on i ((k.add l).const_mul 4) measurableSet_Icc
    (fun t ht => R.kernel_D S e e ht)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add k l]
  have r := loaded q hm (R.common_right S)
  rw [show S.N = R.N from rfl] at r
  unfold total
  linarith only [loaded p hm (R.common_left S),r]

lemma angle (hm : profilePower A = bg.p) (p : R.Stopped) (hp : R.passing e) :
    R.G.θ e ≤ A.b^centrePow bg ∧ R.logPlus e ≤ (centrePow bg:ℝ)*Real.log A.b := by
  have hθ := ((R.sizes p).profiles e hp.1).depth.trans (R.pin_K_bound hm A.large)
  refine ⟨hθ,_root_.max_le (mul_nonneg (by positivity) (Real.log_nonneg A.b1)) ?_⟩
  rw [← Real.log_pow]
  exact Real.log_le_log (R.G.θ_pos e) hθ

lemma roots (hm : profilePower A = bg.p) (p : Small R e v) (q : Small S e v)
    (hp : R.passing e) (hq : S.passing e) :
    ∃ z ∈ R.commonSet S,
      (∫ t in R.commonSet S, |t-z| *R.kernel S e e t) ≤ common (A.b^centrePow bg) ∧
      (∫ t in R.commonSet S, R.nearestGap S e e t*R.kernel S e e t) ≤ near A.b (centrePow bg) := by
  obtain ⟨z,hz,h⟩ := R.minimum S e e
  obtain ⟨i,j⟩ := R.two_mixed S p.stop q.stop hp hq measurableSet_Icc (Subset.refl (R.commonSet S))
  obtain ⟨m,n⟩ := angle hm p.stop hp
  obtain ⟨k,l⟩ := angle hm q.stop hq
  refine ⟨z,hz,h.le.trans (i.trans ?_),?_⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add le_rfl m) (add_le_add le_rfl k)
      (add_nonneg zero_le_one (S.G.θ_pos e).le) (by have := A.bp; positivity)) (by norm_num)
  unfold near
  linarith only [n,l,j]


lemma passages (hm : profilePower A = bg.p) (hb : 20000000000 ≤ A.b)
    (hH : A.H ≤ Real.log A.b) (hv : 0 ≤ v)
    (p : Small R e v) (q : Small S e v) (hp : R.passing e) (hq : S.passing e)
    (hs : s ∈ R.commonSet S) (ht : t ∈ R.commonSet S)
    {x y f : ℝ → R3} (data : Input s t x y f Z)
    (bound : ∀ u ∈ uIcc s t, ‖f u‖ ≤ (2*R.kernel S e e u+A.H)*‖x u‖) :
    ‖x t‖+‖y t‖ ≤ A.b^slowPower (centrePow bg)*R.N^(3*v)*Z := by
  obtain ⟨z,hz,hi,hj⟩ := roots hm p q hp hq
  have hq₁ := Real.one_le_rpow R.one (show 0 ≤ 3*v by positivity)
  have hM := total_one (one_le_pow₀ A.b1 (n:=centrePow bg)) hq₁
  have hB := common_one (one_le_pow₀ A.b1 (n:=centrePow bg))
  have hU := (R.common_left S).trans (unit R)
  have hC := R.kernel_cont S e e (R.common_left S) (R.common_right S)
  have hF : ContinuousOn (fun u => 2*R.kernel S e e u+A.H) (R.commonSet S) :=
    (continuousOn_const.mul hC).add continuousOn_const
  have h := toll_final hM hB A.field.nn hU (unit R (R.G.nearest e)) (hU hz) hC
    (total_bound hm p q) hi hj
  have o : min s t ≤ max s t := min_le_max
  have sub : Icc (min s t) (max s t) ⊆ R.commonSet S := uIcc_subset_Icc hs ht
  have bnd (u) (hu : u ∈ R.commonSet S) : 0 ≤ 2*R.kernel S e e u+A.H :=
    add_nonneg (mul_nonneg (by norm_num) (R.kernel_nonneg S e e u)) A.field.nn
  apply le_trans _ (mul_le_mul_of_nonneg_right (slow_price (k:=centrePow bg) hb hH hq₁) data.nn)
  refine response (s:=s) (t:=t) ⟨R.G.τ e,S.G.τ e,z,fun u => 2*R.kernel S e e u+A.H,
    o,?_,hM,hB,hF.mono sub,fun _ hu => bnd _ (sub hu),?_⟩ data bound
  · linarith [(hU (sub (left_mem_Icc.mpr o))).1,(hU (sub (right_mem_Icc.mpr o))).2]
  rw [intervalIntegral.integral_of_le o,← integral_Icc_eq_integral_Ioc]
  refine le_trans ?_ h
  exact setIntegral_mono_set (((toll_cont ..).continuousOn.mul hF).integrableOn_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc (fun u hu =>
      mul_nonneg (toll_nn hM hB ..) (bnd u hu))) sub.eventuallySubset

end
end NewtonI.Slow

