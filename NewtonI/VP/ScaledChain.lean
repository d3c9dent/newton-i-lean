import NewtonI.VP.JetField

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
ScaledChain, ScaledFlow, ScaledField, ScaledRestart. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- ScaledChain -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

structure Bound (D : ℝ) (C : ℝ) (f : X → Y) (d : X → X →L[ℝ] Y) (b : X → X →L[ℝ] X →L[ℝ] Y) : Prop where
  scale : 1 ≤ D
  pos : 1 ≤ C
  df : ∀ x, HasFDerivAt f (d x) x
  dd : ∀ x, HasFDerivAt d (b x) x
  bd : ∀ x, ‖d x‖ ≤ C
  bb : ∀ x, ‖b x‖ ≤ C*D
  lip : ∀ x y, ‖b x-b y‖ ≤ C*D^2*‖x-y‖


variable {f : X → Y} {d : X → X →L[ℝ] Y} {b : X → X →L[ℝ] X →L[ℝ] Y}

theorem Bound.mono (h : Bound D C f d b) (e : C ≤ M) : Bound D M f d b :=
  ⟨h.scale,h.pos.trans e,h.df,h.dd,fun x => (h.bd x).trans e,
   fun x => (h.bb x).trans (mul_le_mul_of_nonneg_right e (zero_le_one.trans h.scale)),
   fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right e (sq_nonneg D)) (norm_nonneg _))⟩

theorem Bound.full (h : Bound D C f d b) : Jet (C*D^2) f d b := by
  have hc := zero_le_one.trans h.pos
  have hd := h.scale
  have e : C ≤ C*D := le_mul_of_one_le_right hc hd
  have k : C*D ≤ C*D^2 := mul_le_mul_of_nonneg_left (by nlinarith) hc
  exact ⟨h.pos.trans (e.trans k),h.df,h.dd,fun x => (h.bd x).trans (e.trans k),
    fun x => (h.bb x).trans k,h.lip⟩

def Reg (D C : ℝ) (f : X → Y) := Bound D C f (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f))
theorem reg (h : Bound D C f d b) : Reg D C f := by
  unfold Reg
  rw [show fderiv ℝ f = d from funext fun x => (h.df x).fderiv,
    show fderiv ℝ d = b from funext fun x => (h.dd x).fderiv]
  exact h

open ContinuousLinearMap
theorem compose {g : Y → Z} {e : Y → Y →L[ℝ] Z} {a : Y → Y →L[ℝ] Y →L[ℝ] Z}
    (h : Bound D C f d b) (k : Bound D M g e a) :
    Bound D (cost C M) (g ∘ f) (fun x => (e (f x)).comp (d x)) (chain d b f e a) := by
  have hc := zero_lt_one.trans_le h.pos
  have hm := zero_lt_one.trans_le k.pos
  have hp := cp h.pos k.pos
  have hn := zero_le_one.trans hp
  have hd := zero_lt_one.trans_le h.scale
  refine ⟨h.scale,hp,fun x => (k.df _).comp x (h.df x),fun x =>
    ((k.dd _).comp x (h.df x)).clm_comp (h.dd x),?_,?_,?_⟩
  · intro x
    refine ((e _).opNorm_comp_le _).trans ((mul_le_mul (k.bd _) (h.bd x) (norm_nonneg _) hm.le).trans ?_)
    unfold cost
    exact ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · intro x
    apply opNorm_le_of_unit_norm (mul_nonneg hn hd.le)
    intro u hu
    apply opNorm_le_of_unit_norm (mul_nonneg hn hd.le)
    intro v hv
    change ‖e (f x) (b x u v)+a (f x) (d x u) (d x v)‖ ≤ _
    refine (norm_add_le ..).trans ((add_le_add
      (act (k.bd _) (act (act (h.bb x) hu.le) hv.le))
      (act (act (k.bb _) (act (h.bd x) hu.le)) (act (h.bd x) hv.le))).trans ?_)
    have hle : M*C+M*C*C ≤ cost C M := by
      unfold cost
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hle hd.le)
  · intro x y
    have nn := mul_nonneg (mul_nonneg hn (sq_nonneg D)) (norm_nonneg (x-y))
    apply opNorm_le_of_unit_norm nn
    intro u hu
    apply opNorm_le_of_unit_norm nn
    intro v hv
    have dl (w : X) (hw : ‖w‖ = 1) : ‖d x w-d y w‖ ≤ C*D*‖x-y‖*1 :=
      act (mean h.dd h.bb x y) hw.le
    have bl : ‖b x u v-b y u v‖ ≤ C*D^2*‖x-y‖*1*1 := act (act (h.lip x y) hu.le) hv.le
    have fl := mean h.df h.bd x y
    have el := (mean k.dd k.bb (f x) (f y)).trans (mul_le_mul_of_nonneg_left fl (mul_nonneg hm.le hd.le))
    have al := (k.lip (f x) (f y)).trans (mul_le_mul_of_nonneg_left fl (mul_nonneg hm.le (sq_nonneg D)))
    change ‖(e (f x) (b x u v)+a (f x) (d x u) (d x v))-
      (e (f y) (b y u v)+a (f y) (d y u) (d y v))‖ ≤ _
    rw [add_sub_add_comm]
    refine (norm_add_le ..).trans ((add_le_add
      (delta (k.bd _) el bl (act (act (h.bb y) hu.le) hv.le))
      (delta (act (k.bb _) (act (h.bd x) hu.le))
        (delta (k.bb _) al (dl u hu) (act (h.bd y) hu.le)) (dl v hv) (act (h.bd y) hv.le))).trans_eq ?_)
    unfold cost
    ring

end Scaled
end
end NewtonI.VP.Picard
end

/- ScaledFlow -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

theorem of_good {f : X → Y} (hd : 1 ≤ D) (h : Good C f) : Reg D C f := by
  unfold Good at h
  have hp := zero_le_one.trans h.pos
  exact ⟨hd,h.pos,h.df,h.dd,h.bd,fun x => (h.bb x).trans (le_mul_of_one_le_right hp hd),
    fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hp (one_le_pow₀ hd)) (norm_nonneg _))⟩

theorem closedReg [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {u : ℕ → X → Y} {f : X → Y} (h : ∀ n, Reg D C (u n))
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Reg D C f := by
  unfold Reg at h
  have v := fun n => (h n).full
  have a := limitD (v 0).pos (Eventually.of_forall fun n => (v n).df)
    (Eventually.of_forall fun n => (v n).bd)
    (Eventually.of_forall fun n => mean (v n).dd (v n).bb) ht
  have b := limitD (v 0).pos (Eventually.of_forall fun n => (v n).dd)
    (Eventually.of_forall fun n => (v n).bb)
    (Eventually.of_forall fun n => (v n).lip) (fun x => (a x).2)
  exact ⟨(h 0).scale,(h 0).pos,fun x => (a x).1.hasFDerivAt,fun x => (b x).1.hasFDerivAt,
    fun x => le_of_tendsto (a x).2.norm (Eventually.of_forall fun n => (h n).bd x),
    fun x => le_of_tendsto (b x).2.norm (Eventually.of_forall fun n => (h n).bb x),
    fun x y => le_of_tendsto ((b x).2.sub (b y).2).norm (Eventually.of_forall fun n => (h n).lip x y)⟩

section
variable [FiniteDimensional ℝ X] {T s : ℝ} {f : ℝ → X → X}
theorem integrate (h : ∀ t ∈ Icc 0 T, Reg D C (f t)) (hs : s ∈ Icc 0 T)
    (hc : ∀ x, ContinuousOn (fun r => f r x) (Icc 0 T)) (hT : C*T ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Reg D 2 (primitive f s t) := by
  have hi := hs.1.trans hs.2
  have hf : ∀ t ∈ Icc 0 T, Good (C*D^2) (f t) := fun t he => Bound.full (h t he)
  have j := jointValue hf hc
  obtain ⟨j1,j2⟩ := joints hf j hi
  unfold Reg at h
  have hd0 := (h s hs).scale
  have hd1 := zero_le_one.trans hd0
  let d := fun r => fderiv ℝ (f r)
  let b := fun r => fderiv ℝ (d r)
  have hd := integrateD j (fun r hr => (h r hr).df) j1 (fun r hr => (h r hr).bd) hs ht
  have hb := integrateD j1 (fun r hr => (h r hr).dd) j2 (fun r hr => (h r hr).bb) hs ht
  have hp := zero_le_one.trans (h s hs).pos
  have hw : C*|t-s| ≤ 1 :=
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩) hp).trans hT
  have sub := uIcc_subset_Icc hs ht
  have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
      (hg : ∀ u ∈ Icc 0 T, ‖g u‖ ≤ C) : ‖∫ u in s..t, g u‖ ≤ 1 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hg u (sub (uIoc_subset_uIcc hu)))).trans hw
  apply reg (d := fun x => ContinuousLinearMap.id ℝ X + ∫ r in s..t, d r x)
    (b := fun x => ∫ r in s..t, b r x)
  refine ⟨hd0,by norm_num,fun x => (hasFDerivAt_id x).add (hd x),fun x => (hb x).const_add _,?_,?_,?_⟩
  · intro x
    exact (norm_add_le ..).trans ((add_le_add ContinuousLinearMap.norm_id_le
      (bound fun u hu => (h u hu).bd x)).trans (by norm_num))
  · intro x
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu =>
      (h u (sub (uIoc_subset_uIcc hu))).bb x)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hw.trans (by norm_num)) hd1
  intro x y
  have ib (z : X) : IntervalIntegrable (fun r => b r z) volume s t := by
    apply ContinuousOn.intervalIntegrable
    exact j2.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨sub hr,trivial⟩)
  rw [← intervalIntegral.integral_sub (ib x) (ib y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => (h r (sub (uIoc_subset_uIcc hr))).lip x y)).trans ?_
  rw [mul_right_comm _ ‖x-y‖,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw.trans (by norm_num)) (sq_nonneg D)) (norm_nonneg _)

end
open Box
variable {T R L s : ℝ} {f : ℝ → PhasePoint → ℝ}
theorem flow_good (h : Box R L T f) (hs : s ∈ Icc 0 T)
    (hk : K R L*T ≤ 1/2) (hm : cost 2 M*T ≤ 1)
    (hf : ∀ t ∈ Icc 0 T, Reg D M (vector f t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Reg D 2 (fun x => (h.flow hs).atPhase x t) := by
  have hi := hs.1.trans hs.2
  have H (n : ℕ) : (∀ r ∈ Icc 0 T, Reg D 2 (approx f s n r)) ∧
      ∀ x, ContinuousOn (fun r => approx f s n r x) (Icc 0 T) := by
    induction n with
    | zero => exact ⟨fun _ _ => of_good (Bound.scale (hf s hs)) Jet.identity,fun _ => continuousOn_const⟩
    | succ n ih =>
      have cj (x) := h.vc _ (ih.2 x)
      constructor
      · intro r hr
        apply integrate (f := fun u => vector f u ∘ approx f s n u) _ hs cj hm hr
        intro u hu
        exact reg (Scaled.compose (ih.1 u hu) (hf u hu))
      · intro x
        have ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hi).mpr (h.vi _ (ih.2 x))
        have e := intervalIntegral.continuousOn_primitive_interval' ii
          (uIcc_of_le hi ▸ hs : s ∈ [[(0:ℝ),T]])
        rw [uIcc_of_le hi] at e
        exact continuousOn_const.add e
  apply closedReg (u := fun n => approx f s n t) (fun n => (H n).1 t ht)
  intro x
  let u := (h.flow hs).atPhase x
  have cu : ContinuousOn u (Icc 0 T) := (h.flow hs).continuousOn _
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const (c := x)).sub cu)
  have hn : 0 ≤ B := (norm_nonneg _).trans (hB s hs)
  have eq (n : ℕ) (r) (hr : r ∈ Icc 0 T) :
      ‖approx f s n r x-u r‖ ≤ B*(1/2:ℝ)^n := by
    induction n generalizing r with
    | zero => rw [pow_zero,mul_one]; exact hB r hr
    | succ n ih =>
      have sub := uIcc_subset_Icc hs hr
      have ix := ((h.vi _ ((H n).2 x)).mono_set sub).intervalIntegrable (a := s) (b := r)
      have iy := ((h.vi _ cu).mono_set sub).intervalIntegrable (a := s) (b := r)
      change ‖(x + ∫ v in s..r, vector f v (approx f s n v x)) - (h.flow hs).atPhase x r‖ ≤ _
      rw [(h.flow hs).equation x r hr,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub ix iy]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K R L*(B*(1/2:ℝ)^n)) ?_).trans ?_
      · intro v hv
        have hv' := sub (uIoc_subset_uIcc hv)
        exact (h.vlip v hv' _ _).trans (mul_le_mul_of_nonneg_left (ih v hv') (kp R L).le)
      · have hv := (mul_le_mul_of_nonneg_left
          (show |r-s| ≤ T from abs_le.mpr ⟨by linarith [hr.1,hs.2],by linarith [hr.2,hs.1]⟩)
          (kp R L).le).trans hk
        rw [pow_succ,mul_right_comm,mul_comm (K R L * _),← mul_assoc B]
        exact mul_le_mul_of_nonneg_left hv (by positivity)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e : Tendsto (fun n : ℕ => B*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact eq n t ht) e
end Scaled
end
end NewtonI.VP.Picard
end

/- ScaledField -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

variable {T R L : ℝ}
theorem raiseC {g : ℝ → PhasePoint → X} (h : CompactJet R C T g) (he : C ≤ M) :
    CompactJet R M T g :=
  ⟨h.pos.trans he,h.cont,fun t ht x => (h.bd t ht x).trans he,h.supp⟩

theorem cap_scale (A : R3 →L[ℝ] X →L[ℝ] Y) : cap A (C*D) R = cap A C R * D := by
  unfold cap; ring

theorem field {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Reg D C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Reg D (fieldC C R) (selfField g t) := by
  have H : ∀ r ∈ Icc 0 T, Good (C*D^2) (g r) := fun r hr => Bound.full (hj r hr)
  obtain ⟨c1,c2⟩ := joints H h.cont (ht.1.trans ht.2)
  unfold Reg at hj
  have a : CompactJet R C T g :=
    ⟨h.pos.trans hl,h.cont,fun s hs z => (h.bd s hs z).trans hl,h.supp⟩
  have hd := (hj t ht).scale
  have hn := zero_le_one.trans hd
  have hcd : C ≤ C*D := le_mul_of_one_le_right a.pos hd
  have hcd' : C*D ≤ C*D^2 := mul_le_mul_of_nonneg_left (by nlinarith) a.pos
  have b := a.next (fun r hr => (hj r hr).df) c1 (fun r hr => (hj r hr).bd)
  have b' := raiseC b hcd
  have c := b'.next (fun r hr => (hj r hr).dd) c2 (fun r hr => (hj r hr).bb)
  rw [selfField_eq]
  apply reg
  refine ⟨hd,le_max_left ..,a.deriv attractiveK (fun r hr => (hj r hr).df) b ht,
    b'.deriv _ (fun r hr => (hj r hr).dd) c ht,?_,?_,?_⟩
  · exact fun x => (convolution_bound b _ ht x).trans (le_max_of_le_right (le_max_left ..))
  · intro x
    refine (convolution_bound c (liftK (liftK attractiveK)) ht x).trans ?_
    rw [cap_scale]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_left ..))) hn
  · intro x y
    refine (convolution_lip (raiseC c hcd') (liftK (liftK attractiveK)) ht (hj t ht).lip x y).trans ?_
    rw [cap_scale,← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) (sq_nonneg _)) (norm_nonneg _)

open ContinuousLinearMap
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
theorem plus {f g : X → Y} (hf : Reg D C f) (hg : Reg D M g) : Reg D (C+M) (f+g) := by
  unfold Reg at hf hg
  have hp := hf.pos
  have hq := hg.pos
  apply reg
  refine ⟨hf.scale,by linarith,fun x => (hf.df x).add (hg.df x),fun x => (hf.dd x).add (hg.dd x),
    fun x => (norm_add_le ..).trans (add_le_add (hf.bd x) (hg.bd x)),
    fun x => by rw [add_mul]; exact (norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).trans (add_le_add (hf.bb x) (hg.bb x)),?_⟩
  intro x y
  rw [add_sub_add_comm,add_mul C M,add_mul]
  exact (norm_add_le (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)).trans (add_le_add (hf.lip x y) (hg.lip x y))


theorem velocity {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Reg D C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Reg D (vC C R) (Box.vector g t) := by
  have e : Box.vector g t = ⇑((inl ℝ R3 R3).comp (snd ℝ R3 R3)) +
      (⇑(inr ℝ R3 R3) ∘ selfField g t ∘ ⇑(fst ℝ R3 R3)) := by
    funext z
    simp [Box.vector]
  rw [e]
  have hd := Bound.scale (hj t ht)
  exact plus (of_good hd (linear _)) (reg (Scaled.compose (reg (Scaled.compose (of_good hd (linear _))
    (field h hl hj ht))) (of_good hd (linear _))))


end Scaled
end
end NewtonI.VP.Picard
end

/- ScaledRestart -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

open Box
variable {p : PhasePoint → ℝ} {R L T : ℝ}

theorem iterates_good (a : Seed p R L) (hk : K R L*T ≤ 1/2) (hp : Reg D M p)
    (hl : L ≤ C) (hm : M ≤ C) (hc : cost 2 M ≤ C)
    (hw : cost 2 (vC C R)*T ≤ 1) (n : ℕ) :
    ∀ t ∈ Icc 0 T, Reg D C (iter a hk n t) := by
  induction n with
  | zero => exact fun _ _ => Bound.mono hp hm
  | succ n ih =>
    intro t ht
    let h : Box R L T (iter a hk n) := (a.seq hk n).property
    have hg := Scaled.flow_good h ht hk hw (fun r hr => Scaled.velocity h hl ih hr) 0
      ⟨le_rfl,ht.1.trans ht.2⟩
    have eq : iter a hk (n+1) t = p ∘ (fun x => (h.flow ht).atPhase x 0) := by
      funext x
      change p (h.back t x) = _
      rw [h.back_eq ht]; rfl
    rw [eq]
    exact reg ((Scaled.compose hg hp).mono hc)


theorem normalize (a : Seed p R L) (h : Good M p) : ∃ D, Reg D L p := by
  unfold Good at h
  let d := max 1 M
  have hd : 1 ≤ d := le_max_left ..
  have hl := a.l
  have hm : M ≤ L*d := (le_max_right _ _).trans (le_mul_of_one_le_left
    (zero_le_one.trans hd) hl)
  refine ⟨d,hd,hl,h.df,h.dd,?_,fun x => (h.bb x).trans hm,?_⟩
  · intro x
    exact norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
      (show LipschitzWith ⟨L,zero_le_one.trans hl⟩ p from
        LipschitzWith.of_dist_le_mul fun y z => by
          rw [dist_eq_norm,dist_eq_norm]
          exact (a.lip y z).trans (mul_le_mul_of_nonneg_right (show L/2 ≤ L by linarith) (norm_nonneg _)))
  exact fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
    (hm.trans (mul_le_mul_of_nonneg_left (by nlinarith) (zero_le_one.trans hl))) (norm_nonneg _))

def radius (R L : ℝ) :=
  min ((1/2)/K R L) (1/(|cost 2 (vC (max L (cost 2 L)) R)|+1))

theorem positive (R L : ℝ) : 0 < radius R L := by
  have h := kp R L
  unfold radius
  positivity

theorem short {s : ℝ} (h : s ≤ radius R L) : K R L*s ≤ 1/2 := by
  rw [mul_comm]
  exact (le_div_iff₀ (kp R L)).mp (h.trans (min_le_left ..))

theorem construct (a : Seed p R L) (h : Good M p) (ht : 0 ≤ T) (he : T ≤ radius R L) :
    ∃ f, Mild p R L T f ∧ ∃ B, ∀ t ∈ Icc 0 T, Good B (f t) := by
  obtain ⟨D,hD⟩ := normalize a h
  let A := max L (cost 2 L)
  let W := cost 2 (vC A R)
  have hk := short he
  have hw : W*T ≤ 1 := by
    have h' : T*(|W|+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right ..))
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self W) ht]
  have H := Scaled.iterates_good a hk hD (C := A) (le_max_left ..) (le_max_left ..) (le_max_right ..) hw
  obtain ⟨f,b,e,r⟩ := a.limit_exists hk
  refine ⟨f,⟨b,e⟩,A*D^2,fun t hu => ?_⟩
  apply Jet.closed (u := fun n => iter a hk n t) (fun n => Bound.full (H n t hu))
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact r n t hu x) (vanishes L)

theorem propagate {g : ℝ → PhasePoint → ℝ} (a : Seed p R L) (h : Good M p)
    (ht : 0 ≤ T) (he : T ≤ radius R L) (hg : Mild p R L T g) : ∃ B, Good B (g T) := by
  obtain ⟨f,H,B,k⟩ := construct a h ht he
  rw [← Mild.unique a (short he) H hg T ⟨ht,le_rfl⟩]
  exact ⟨B,k T ⟨ht,le_rfl⟩⟩
end Scaled
end
end NewtonI.VP.Picard
end
