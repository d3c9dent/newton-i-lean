import NewtonI.VP.ScaledGlue

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
TowerBasic, TowerLimit, TowerChain, TowerIntegral, TowerFlow, TowerField. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- TowerBasic -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Tower
variable {C D M : ℝ} {n : ℕ}

def J (n : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D C : ℝ) (f : E → F) : Prop :=
  match n with
  | 0 => ∀ x y, ‖f x-f y‖ ≤ C*‖x-y‖
  | k+1 => Differentiable ℝ f ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧ J k D (C*D) (fderiv ℝ f)
termination_by n

variable {f g : X → Y}
theorem base : J 0 D C f ↔ ∀ x y, ‖f x-f y‖ ≤ C*‖x-y‖ := by rw [J]
theorem succ : J (n+1) D C f ↔
    Differentiable ℝ f ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧ J n D (C*D) (fderiv ℝ f) := by rw [J]
theorem mk {d : X → X →L[ℝ] Y} (hd : ∀ x, HasFDerivAt f (d x) x)
    (hb : ∀ x, ‖d x‖ ≤ C) (h : J n D (C*D) d) : J (n+1) D C f := by
  rw [succ,show fderiv ℝ f = d from funext fun x => (hd x).fderiv]
  exact ⟨fun x => (hd x).differentiableAt,hb,h⟩

theorem J.lip (h : J n D C f) : ∀ x y, ‖f x-f y‖ ≤ C*‖x-y‖ := by
  cases n with
  | zero => exact base.mp h
  | succ n =>
    obtain ⟨a,b,_⟩ := succ.mp h
    exact Jet.mean (fun x => (a x).hasFDerivAt) b

theorem J.mono (h : J n D C f) (hc : C ≤ M) (hd : 0 ≤ D) : J n D M f := by
  induction n generalizing Y C M with
  | zero => exact base.mpr fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  | succ n ih =>
    obtain ⟨a,b,k⟩ := succ.mp h
    exact succ.mpr ⟨a,fun x => (b x).trans hc,ih k (mul_le_mul_of_nonneg_right hc hd)⟩

theorem J.lower (h : J (n+1) D C f) : J n D C f := by
  induction n generalizing Y C with
  | zero => exact base.mpr h.lip
  | succ n ih =>
    obtain ⟨a,b,k⟩ := succ.mp h
    exact succ.mpr ⟨a,b,ih k⟩

theorem zeroJ (hc : 0 ≤ C) (hd : 0 ≤ D) : J n D C (fun _ : X => (0:Y)) := by
  induction n generalizing Y C with
  | zero => exact base.mpr fun x y => by simpa using mul_nonneg hc (norm_nonneg (x-y))
  | succ n ih =>
    exact mk (fun x : X => hasFDerivAt_const (𝕜 := ℝ) (0:Y) x) (fun x => (norm_zero).le.trans hc)
      (ih (mul_nonneg hc hd))

theorem linear (A : X →L[ℝ] Y) (h : ‖A‖ ≤ C) (hd : 0 ≤ D) : J n D C A := by
  have hc := (norm_nonneg A).trans h
  cases n with
  | zero =>
    apply base.mpr
    intro x y
    rw [← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  | succ n =>
    apply mk (fun x => A.hasFDerivAt) (fun _ => h)
    cases n with
    | zero => exact base.mpr fun x y => by rw [sub_self,norm_zero]; positivity
    | succ n =>
      exact mk (fun x : X => hasFDerivAt_const (𝕜 := ℝ) A x) (fun _ => (norm_zero).le.trans (mul_nonneg hc hd))
        (zeroJ (by positivity) hd)

theorem J.add (h : J n D C f) (k : J n D M g) : J n D (C+M) (f+g) := by
  induction n generalizing Y C M with
  | zero =>
    apply base.mpr
    intro x y
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact (norm_add_le ..).trans (add_le_add (h.lip _ _) (k.lip _ _))
  | succ n ih =>
    obtain ⟨a,b,c⟩ := succ.mp h
    obtain ⟨e,j,l⟩ := succ.mp k
    apply mk (fun x => (a x).hasFDerivAt.add (e x).hasFDerivAt)
      (fun x => (norm_add_le (fderiv ℝ f x) (fderiv ℝ g x)).trans (add_le_add (b x) (j x)))
    rw [add_mul]
    exact ih c l
end Tower
end
end NewtonI.VP.Picard
end

/- TowerLimit -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Tower
variable {C D M : ℝ} {n : ℕ}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {f : X → Y}

theorem J.closed {u : ℕ → X → Y} (h : ∀ i, J n D C (u i))
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x))) : J n D C f := by
  induction n generalizing Y C with
  | zero =>
    exact base.mpr fun x y => le_of_tendsto ((ht x).sub (ht y)).norm
      (Eventually.of_forall fun i => (h i).lip x y)
  | succ n ih =>
    have a := Jet.limitD (le_max_left 1 (max C (C*D)))
      (D := fun i => fderiv ℝ (u i))
      (Eventually.of_forall fun i x => ((succ.mp (h i)).1 x).hasFDerivAt)
      (Eventually.of_forall fun i x => ((succ.mp (h i)).2.1 x).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
      (Eventually.of_forall fun i x y => ((succ.mp (h i)).2.2.lip x y).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))) ht
    exact succ.mpr ⟨fun x => (a x).1,fun x => le_of_tendsto (a x).2.norm
      (Eventually.of_forall fun i => (succ.mp (h i)).2.1 x),
      ih (fun i => (succ.mp (h i)).2.2) (fun x => (a x).2)⟩

theorem J.regular (h : J n D C f) : ContDiff ℝ n f := by
  induction n generalizing Y C with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y => by
      rw [dist_eq_norm,dist_eq_norm]
      exact (h.lip x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    exact ⟨(succ.mp h).1,by simp,ih (succ.mp h).2.2⟩

theorem of_smooth (h : Jet.Smooth f) (k : ℕ) : ∃ c : ℝ, J k 1 c f := by
  induction k generalizing Y with
  | zero =>
    obtain ⟨c,hc⟩ := h.lip
    exact ⟨c,base.mpr hc⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := h.next.bd
    obtain ⟨c,hc⟩ := ih h.next
    refine ⟨max b c,mk h.diff (fun x => (hb x).trans (le_max_left _ _)) ?_⟩
    rw [mul_one]
    exact hc.mono (le_max_right _ _) zero_le_one

theorem initial_bounds (I : Initial) (k : ℕ) : ∃ c : ℝ, J k 1 c I.p :=
  of_smooth ⟨I.compact,I.smooth⟩ k

theorem smooth_limit {u : ℕ → X → Y}
    (h : ∀ k : ℕ, ∃ d c : ℝ, ∀ i, J k d c (u i))
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x))) : ContDiff ℝ ∞ f := by
  apply contDiff_infty.mpr
  intro k
  obtain ⟨d,c,hk⟩ := h k
  exact (J.closed hk ht).regular
end Tower
end
end NewtonI.VP.Picard
end

/- TowerChain -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard.Tower
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

def B (n : ℕ) (D C : ℝ) (f : X → Y) := (∀ x, ‖f x‖ ≤ C) ∧ J n D (C*D) f
variable {f : X → Y} {g : X → Z}
def F (n : ℕ) : ℝ := 2^(n+1)
theorem oneF (n : ℕ) : 1 ≤ F n := one_le_pow₀ (by norm_num)

theorem B.bilin (h : B n D C f) (k : B n D M g) (hd : 0 ≤ D)
    (A : Y →L[ℝ] Z →L[ℝ] W) (ha : ∀ a b, ‖A a b‖ ≤ ‖a‖*‖b‖) :
    B n D (F n*C*M) (fun x => A (f x) (g x)) := by
  induction n generalizing Y Z W C M with
  | zero =>
    have hc := (norm_nonneg _).trans (h.1 0)
    have hm := (norm_nonneg _).trans (k.1 0)
    constructor
    · intro x
      exact (ha _ _).trans (mul_le_mul ((h.1 x).trans (le_mul_of_one_le_left hc (oneF _)))
        (k.1 x) (norm_nonneg _) (by unfold F; positivity))
    apply base.mpr
    intro x y
    rw [show A (f x) (g x) - A (f y) (g y) =
      A (f x) (g x-g y) + A (f x-f y) (g y) by simp [map_sub] ]
    refine (norm_add_le ..).trans ((add_le_add ((ha _ _).trans
      (mul_le_mul (h.1 x) (k.2.lip x y) (norm_nonneg _) hc)) ((ha _ _).trans
      (mul_le_mul (h.2.lip x y) (k.1 y) (norm_nonneg _) (by positivity)))).trans ?_)
    unfold F
    exact le_of_eq (by ring)
  | succ n ih =>
    have hc := (norm_nonneg _).trans (h.1 0)
    have hm := (norm_nonneg _).trans (k.1 0)
    obtain ⟨a,b,c⟩ := succ.mp h.2
    obtain ⟨d,e,l⟩ := succ.mp k.2
    have r := ih (C := C) (M := M*D) (f := f) (g := fderiv ℝ g)
      ⟨h.1,h.2.lower⟩ ⟨e,l⟩ (A.precompR X) (fun u v =>
        opNorm_le_bound _ (by positivity) fun x => (ha u (v x)).trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (v.le_opNorm _) (norm_nonneg _)))
    have s := ih (C := C*D) (M := M) (f := fderiv ℝ f) (g := g)
      ⟨b,c⟩ ⟨k.1,k.2.lower⟩ (A.precompL X) (fun u v =>
        opNorm_le_bound _ (by positivity) fun x => (ha (u x) v).trans (by
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (u.le_opNorm _) (norm_nonneg _)))
    constructor
    · intro x
      exact (ha _ _).trans (mul_le_mul ((h.1 x).trans (le_mul_of_one_le_left hc (oneF _)))
        (k.1 x) (norm_nonneg _) (by unfold F; positivity))
    rw [show F (n+1)*C*M*D = F n*C*(M*D)+F n*(C*D)*M by unfold F; ring]
    apply mk (fun x => A.hasFDerivAt_of_bilinear (a x).hasFDerivAt (d x).hasFDerivAt)
    · exact fun x => (norm_add_le ..).trans (add_le_add (r.1 x) (s.1 x))
    rw [add_mul]
    exact r.2.add s.2

def cost : ℕ → ℝ → ℝ
  | 0, c => c
  | n+1, c => F n * max 1 (cost n c) * c

theorem J.compose {u : Y → Z} (h : J n D C f) (k : J n D M u)
    (hd : 0 ≤ D) (hm : 0 ≤ M) :
    J n D (cost n C * M) (u ∘ f) := by
  induction n generalizing Z M with
  | zero =>
    apply base.mpr
    intro x y
    rw [cost,mul_comm C, mul_assoc]
    exact (k.lip _ _).trans (mul_le_mul_of_nonneg_left (h.lip x y) hm)
  | succ n ih =>
    obtain ⟨a,b,c⟩ := succ.mp h
    obtain ⟨d,e,l⟩ := succ.mp k
    have r : B n D (max 1 (cost n C)*M) ((fderiv ℝ u) ∘ f) := by
      constructor
      · exact fun x => (e _).trans (le_mul_of_one_le_left hm (le_max_left ..))
      rw [mul_assoc]
      exact (ih h.lower l (mul_nonneg hm hd)).mono
        (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg hm hd)) hd
    have s := r.bilin (show B n D C (fderiv ℝ f) from ⟨b,c⟩) hd
      (compL ℝ X Y Z) (fun x y => opNorm_comp_le _ _)
    rw [cost,show F n * max 1 (cost n C) * C * M =
      F n * (max 1 (cost n C)*M) * C by ring]
    exact mk (fun x => (d (f x)).hasFDerivAt.comp x (a x).hasFDerivAt) s.1 s.2
end
end NewtonI.VP.Picard.Tower
end

/- TowerIntegral -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard.Tower
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {T s t : ℝ} {f : ℝ → X → Y}

theorem joint (h : ∀ r ∈ Icc 0 T, J (n+1) D C (f r))
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (fun r => fderiv ℝ (f r))) (Icc 0 T ×ˢ univ) :=
  Jet.jointD (le_max_left 1 (max C (C*D)))
    (fun r hr x => ((succ.mp (h r hr)).1 x).hasFDerivAt)
    (fun r hr x => ((succ.mp (h r hr)).2.1 x).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun r hr x y => ((succ.mp (h r hr)).2.2.lip x y).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))) hc

theorem integral (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (h : ∀ r ∈ Icc 0 T, J n D C (f r))
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    J n D (C*|t-s|) (fun x => ∫ r in s..t, f r x) := by
  have sub := uIcc_subset_Icc hs ht
  induction n generalizing Y C with
  | zero =>
    apply base.mpr
    intro x y
    have hi (z : X) : IntervalIntegrable (fun r => f r z) volume s t :=
      ContinuousOn.intervalIntegrable (hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hr => ⟨sub hr,trivial⟩))
    rw [← intervalIntegral.integral_sub (hi x) (hi y),mul_right_comm C]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r hr => (h r (sub (uIoc_subset_uIcc hr))).lip x y)
  | succ n ih =>
    have j := joint h hc
    apply mk (Jet.integrateD hc (fun r hr x => ((succ.mp (h r hr)).1 x).hasFDerivAt)
      j (fun r hr => (succ.mp (h r hr)).2.1) hs ht)
    · exact fun x => intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r hr => (succ.mp (h r (sub (uIoc_subset_uIcc hr)))).2.1 x)
    rw [mul_right_comm C]
    exact ih (fun r hr => (succ.mp (h r hr)).2.2) j
end
end NewtonI.VP.Picard.Tower
end

/- TowerFlow -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard.Tower
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

section
variable {T : ℝ} {f : ℝ → X → X}
theorem jointValue (h : ∀ t ∈ Icc 0 T, J n D C (f t))
    (hc : ∀ x, ContinuousOn (fun r => f r x) (Icc 0 T)) :
    ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) := by
  intro p hp
  have v : Tendsto Prod.fst (𝓝[Icc 0 T ×ˢ (univ : Set X)] p) (𝓝[Icc 0 T] p.1) :=
    continuousWithinAt_fst.tendsto_nhdsWithin (fun _ h => h.1)
  apply ((hc p.2 p.1 hp.1).tendsto.comp v).congr_dist
  have hh : Tendsto (fun q : ℝ × X => C * ‖p.2-q.2‖) (𝓝[Icc 0 T ×ˢ univ] p) (𝓝 0) := by
    simpa using (show Continuous (fun q : ℝ × X => C * ‖p.2-q.2‖) by fun_prop).continuousWithinAt
      (s := Icc 0 T ×ˢ univ) (x := p) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [dist_eq_norm]
  exact (h _ hq.1).lip _ _


end
open Box

variable {T R L s : ℝ} {f : ℝ → PhasePoint → ℝ} {k : ℕ}
theorem flow_good (h : Box R L T f) (hs : s ∈ Icc 0 T)
    (hk : K R L*T ≤ 1/2) (hd : 0 ≤ D) (hp : 0 ≤ M) (hm : cost k 2 * M*T ≤ 1)
    (hf : ∀ t ∈ Icc 0 T, J k D M (vector f t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    J k D 2 (fun x => (h.flow hs).atPhase x t) := by
  have hi := hs.1.trans hs.2
  have H (n : ℕ) : (∀ r ∈ Icc 0 T, J k D 2 (approx f s n r)) ∧
      ∀ x, ContinuousOn (fun r => approx f s n r x) (Icc 0 T) := by
    induction n with
    | zero => exact ⟨fun _ _ => linear (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.norm_id_le.trans (by norm_num)) hd,fun _ => continuousOn_const⟩
    | succ n ih =>
      have cj (x) := h.vc _ (ih.2 x)
      constructor
      · intro r hr
        have hh := fun u hu => (ih.1 u hu).compose (hf u hu) hd hp
        have hi' := integral hs hr hh (jointValue hh cj)
        have hl : |r-s| ≤ T := abs_le.mpr ⟨by linarith [hr.1,hs.2],by linarith [hr.2,hs.1]⟩
        have hb : cost k 2 * M * |r-s| ≤ 1 := by
          rcases le_total 0 (cost k 2 * M) with h1|h1
          · exact (mul_le_mul_of_nonneg_left hl h1).trans hm
          · exact (mul_nonpos_of_nonpos_of_nonneg h1 (abs_nonneg _)).trans zero_le_one
        exact ((linear (n := k) (ContinuousLinearMap.id ℝ PhasePoint)
          ContinuousLinearMap.norm_id_le hd).add hi').mono (by linarith) hd
      · intro x
        have ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hi).mpr (h.vi _ (ih.2 x))
        have e := intervalIntegral.continuousOn_primitive_interval' ii
          (uIcc_of_le hi ▸ hs : s ∈ [[(0:ℝ),T]])
        rw [uIcc_of_le hi] at e
        exact continuousOn_const.add e
  apply J.closed (u := fun n => approx f s n t) (fun n => (H n).1 t ht)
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

end
end NewtonI.VP.Picard.Tower
end

/- TowerField -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard.Tower
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

open Jet (cap convolution_bound convolution_lip)
variable {R L T : ℝ}
theorem field_bound [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (n : ℕ) (A : R3 →L[ℝ] X →L[ℝ] Y) (R : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {C D T : ℝ} {g : ℝ → PhasePoint → X},
      CompactJet R C T g → 1 ≤ D → (∀ t ∈ Icc 0 T, J n D C (g t)) →
      ∀ t ∈ Icc 0 T, J n D (H*C) (convK A g t) := by
  induction n generalizing X Y with
  | zero =>
    refine ⟨max 1 (2*cap A 1 R),le_max_left ..,?_⟩
    intro C D T g h hd j t ht
    apply J.mono (base.mpr (convolution_lip h A ht (j t ht).lip)) _ (zero_le_one.trans hd)
    exact (show 2*cap A C R = 2*cap A 1 R*C by unfold cap; ring).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) h.pos)
  | succ n ih =>
    obtain ⟨H,hH,hb⟩ := ih (liftK A)
    refine ⟨max H (cap (liftK A) 1 R),hH.trans (le_max_left ..),?_⟩
    intro C D T g h hd j t ht
    have df := fun r hr x => ((succ.mp (j r hr)).1 x).hasFDerivAt
    have b := h.next df (joint j h.cont) (fun r hr => (succ.mp (j r hr)).2.1)
    apply mk (h.deriv A df b ht)
    · intro x
      exact (convolution_bound b _ ht x).trans ((show cap (liftK A) C R =
          cap (liftK A) 1 R*C by unfold cap; ring).le.trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) h.pos))
    rw [mul_assoc]
    exact (hb (Scaled.raiseC b (le_mul_of_one_le_right h.pos hd)) hd
      (fun r hr => (succ.mp (j r hr)).2.2) t ht).mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg h.pos (zero_le_one.trans hd)))
      (zero_le_one.trans hd)
end
end NewtonI.VP.Picard.Tower
end
