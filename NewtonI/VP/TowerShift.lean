import NewtonI.VP.TowerBasic

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
TowerShift, TowerScale, TowerWindow, TowerUnique. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- TowerShift -/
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

open Box
variable {R L T s d : ℝ} {g : ℝ → PhasePoint → ℝ}

theorem slide (h : Box R L T g) (hs : 0 ≤ s) (he : s+d ≤ T) :
    Box R L d (fun r => g (s+r)) := by
  have sub (r) (hr : r ∈ Icc 0 d) : s+r ∈ Icc 0 T :=
    ⟨add_nonneg hs hr.1,(add_le_add_right hr.2 s).trans he⟩
  refine ⟨⟨h.pos,?_,fun r hr => h.bd _ (sub r hr),fun r hr => h.supp _ (sub r hr)⟩,
    fun r hr => h.lip _ (sub r hr)⟩
  exact h.cont.comp (f := fun q : ℝ × PhasePoint => (s+q.1,q.2))
    (by fun_prop) (fun q hq => ⟨sub _ hq.1,trivial⟩)

theorem back_slide (h : Box R L T g) (hs : 0 ≤ s) (he : s+d ≤ T)
    {r : ℝ} (hr : r ∈ Icc 0 d) (z : PhasePoint) :
    h.back (s+r) z = h.back s ((slide h hs he).back r z) := by
  have sub (t) (ht : t ∈ Icc 0 d) : s+t ∈ Icc 0 T :=
    ⟨add_nonneg hs ht.1,(add_le_add_right ht.2 s).trans he⟩
  have ho : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,hr.1.trans hr.2⟩
  have hh : s ∈ Icc 0 T := by simpa using sub 0 ho
  let U := h.flow (sub r hr)
  let H := slide h hs he
  let V : RoughIntegralFlow 0 d r (vector (fun t => g (s+t))) :=
    ⟨fun w t => U.atPhase w (s+t), fun w =>
      (U.continuousOn w).comp (continuousOn_const.add continuousOn_id) sub,by
      intro w t ht
      change U.atPhase w (s+t) = w + ∫ u in r..t, vector g (s+u) (U.atPhase w (s+u))
      rw [intervalIntegral.integral_comp_add_left (fun v => vector g v (U.atPhase w v)) s]
      exact U.equation w _ (sub t ht)⟩
  have hv := V.restart (H.flow hr) hr hr (kp R L).le H.vi H.vlip z ho
  rw [V.initial hr] at hv
  change (H.flow hr).atPhase z 0 = U.atPhase z (s+0) at hv
  rw [add_zero] at hv
  rw [h.back_eq (sub r hr),h.back_eq hh,H.back_eq hr,hv]
  exact (U.restart (h.flow hh) (sub r hr) hh (kp R L).le h.vi h.vlip z
    (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hs.trans hh.2⟩)).symm
end
end NewtonI.VP.Picard.Tower
end

/- TowerScale -/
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

open Box
variable {R L T : ℝ}

theorem velocity (n : ℕ) (R C : ℝ) (hc : 0 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {L D T : ℝ} {g : ℝ → PhasePoint → ℝ},
      Box R L T g → L ≤ C → 1 ≤ D → (∀ t ∈ Icc 0 T, J n D C (g t)) →
      ∀ t ∈ Icc 0 T, J n D M (vector g t) := by
  obtain ⟨H,hH,hb⟩ := field_bound n attractiveK R
  let A := (inl ℝ R3 R3).comp (snd ℝ R3 R3)
  let B := fst ℝ R3 R3
  let E := inr ℝ R3 R3
  refine ⟨max 1 (‖A‖ + cost n (cost n ‖B‖ * (H*C)) * ‖E‖),le_max_left ..,?_⟩
  intro L D T g h hl hd hj t ht
  have hn := zero_le_one.trans hd
  have hf : J n D (H*C) (selfField g t) := by
    rw [selfField_eq]
    exact hb (Scaled.raiseC h.toCompactJet hl) hd hj t ht
  have e : vector g t = ⇑A + (⇑E ∘ selfField g t ∘ ⇑B) := by
    funext z
    simp [vector,A,B,E]
  rw [e]
  exact ((linear A le_rfl hn).add (((linear B le_rfl hn).compose hf hn
    (mul_nonneg (zero_le_one.trans hH) hc)).compose (linear E le_rfl hn) hn
      (norm_nonneg E))).mono (le_max_right ..) hn

theorem J.scale {f : X → Y} (h : J n D C f) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {E : ℝ} (he : D ≤ E) : J n E C f := by
  induction n generalizing Y C with
  | zero => exact base.mpr h.lip
  | succ n ih =>
    obtain ⟨a,b,c⟩ := succ.mp h
    exact succ.mpr ⟨a,b,(ih c (mul_nonneg hc hd)).mono
      (mul_le_mul_of_nonneg_left he hc) (hd.trans he)⟩

theorem reset {f : X → Y} (h : J n D C f) (hc : 1 ≤ C) (hd : 1 ≤ D)
    (hl : 1 ≤ L) (lip : ∀ x y, ‖f x-f y‖ ≤ L*‖x-y‖) : J n (C*D) L f := by
  cases n with
  | zero => exact base.mpr lip
  | succ n =>
    have hn := zero_le_one.trans hd
    have hp := zero_le_one.trans hc
    obtain ⟨a,_,c⟩ := succ.mp h
    have hL := zero_le_one.trans hl
    have hf : LipschitzWith ⟨L,hL⟩ f := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]; exact lip x y
    exact succ.mpr ⟨a,fun x => norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf,
      (c.scale (mul_nonneg hp hn) hn (le_mul_of_one_le_left hn hc)).mono
        (le_mul_of_one_le_left (mul_nonneg hp hn) hl) (mul_nonneg hp hn)⟩
end
end NewtonI.VP.Picard.Tower
end

/- TowerWindow -/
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

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ}
theorem window (a : Seed p R L) (hk : K R L*T ≤ 1/2)
    (ht : 0 ≤ T) (hp : J n 1 M p) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ i t, t ∈ Icc 0 T → J n D C (iter a hk i t) := by
  let C := max L (max M (cost n 2 * L))
  have hl : L ≤ C := le_max_left ..
  have hc := a.l.trans hl
  have h0 := zero_le_one.trans hc
  have h1 : J n 1 C p := hp.mono (le_max_of_le_right (le_max_left ..)) zero_le_one
  obtain ⟨W,hw,hv⟩ := velocity n R C h0
  let δ := 1/(|cost n 2 * W|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have init (i : ℕ) : iter a hk i 0 = p := by
    cases i with
    | zero => rfl
    | succ i =>
      let h : Box R L T (iter a hk i) := (a.seq hk i).property
      have ho : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
      funext z
      change p (h.back 0 z) = p z
      rw [h.back_eq ho,(h.flow ho).initial ho]
  have step (m : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ i t, t ∈ Icc 0 T →
      t ≤ m*δ → J n D C (iter a hk i t) := by
    induction m with
    | zero =>
      refine ⟨1,le_rfl,?_⟩
      intro i t he h
      rw [le_antisymm (by simpa using h : t ≤ 0) he.1,init]
      exact h1
    | succ m ih =>
      obtain ⟨D,hd,old⟩ := ih
      have hn := zero_le_one.trans hd
      have hd' := one_le_mul_of_one_le_of_one_le hc hd
      have hy := zero_le_one.trans hd'
      refine ⟨C*D,hd',?_⟩
      let s := (m:ℝ)*δ
      have hs : 0 ≤ s := by unfold s; positivity
      intro i
      induction i with
      | zero => exact fun _ _ _ => h1.scale h0 zero_le_one hd'
      | succ i ih =>
        intro t he h
        by_cases e : t ≤ s
        · exact (old _ _ he e).scale h0 hn (le_mul_of_one_le_left hn hc)
        have hst := le_of_not_ge e
        have hS : s ∈ Icc 0 T := ⟨hs,hst.trans he.2⟩
        let d := t-s
        have hh : s+d = t := by unfold d; ring
        have hdt : d ∈ Icc 0 d := ⟨sub_nonneg.mpr hst,le_rfl⟩
        have ho : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,hdt.1⟩
        have hle : d ≤ δ := by rw [Nat.cast_succ] at h; unfold d s; linarith
        have hsmall : cost n 2 * W * d ≤ 1 := by
          have H := (le_div_iff₀ (by positivity : 0 < |cost n 2 * W|+1)).mp hle
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
            (le_add_of_nonneg_right zero_le_one)) hdt.1).trans H
        let b : Box R L T (iter a hk i) := (a.seq hk i).property
        let u := slide b hs (hh.le.trans he.2)
        have hv' := hv u hl hd' (fun r hr => ih (s+r)
          ⟨add_nonneg hs hr.1,((add_le_add_right hr.2 s).trans hh.le).trans he.2⟩
          (((add_le_add_right hr.2 s).trans hh.le).trans h))
        have hj := flow_good u hdt ((mul_le_mul_of_nonneg_left
          (show d ≤ T by linarith [he.2]) (kp R L).le).trans hk)
          hy (zero_le_one.trans hw) hsmall hv' 0 ho
        have hj' := reset (old (i+1) s hS le_rfl) hc hd a.l
          ((a.seq hk (i+1)).property.lip s hS)
        have eq : iter a hk (i+1) t = iter a hk (i+1) s ∘
            (fun z => (u.flow hdt).atPhase z 0) := by
          funext z
          change p (b.back t z) = p (b.back s ((u.flow hdt).atPhase z 0))
          have hb := back_slide b hs (hh.le.trans he.2) hdt z
          rw [u.back_eq hdt] at hb
          rw [← hh]
          exact congrArg p hb
        rw [eq]
        exact (hj.compose hj' hy (zero_le_one.trans a.l)).mono
          (le_max_of_le_right (le_max_right ..)) hy
  obtain ⟨m,hm⟩ := exists_nat_gt (T/δ)
  obtain ⟨D,hd,b⟩ := step m
  exact ⟨D,C,hd,hc,fun i t he => b i t he (he.2.trans ((div_lt_iff₀ hδ).mp hm).le)⟩
end
end NewtonI.VP.Picard.Tower
end

/- TowerUnique -/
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

open Box
variable {R L T s d : ℝ}

/-- A comparison solution needs no second derivatives or field estimates. -/
structure First (T : ℝ) where
  f : ℝ → PhasePoint → ℝ
  fc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  df : ℝ → PhasePoint → (ℝ × PhasePoint) →L[ℝ] ℝ
  derivative : ∀ t ∈ Ioo 0 T, ∀ z, HasFDerivAt (uncurry f) (df t z) (t,z)
  vlasov : ∀ t ∈ Ioo 0 T, ∀ z, df t z (1,z.2,selfField f t z.1) = 0
  phaseD : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ
  phaseDeriv : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (f t) (phaseD t z) z
  phaseC : ContinuousOn (uncurry phaseD) (Icc 0 T ×ˢ univ)
  compact : ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R

namespace First
variable (P : First T)

theorem bounds : ∃ R L : ℝ, 1 ≤ R ∧ 1 ≤ L ∧ Box R L T P.f ∧
    ∀ t ∈ Icc 0 T, ∀ z, ‖P.phaseD t z‖ ≤ L := by
  obtain ⟨r,hr⟩ := P.compact
  let R := max 1 r
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:PhasePoint) R)).exists_bound_of_continuousOn
    (P.fc.mono (prod_mono Subset.rfl (subset_univ _)))
  have j : CompactJet R (max A 0) T P.f := by
    refine ⟨le_max_right ..,P.fc,?_,fun t ht z hz => (hr t ht z hz).trans (le_max_right ..)⟩
    intro t ht z
    by_cases hz : P.f t z = 0
    · rw [hz,norm_zero]; exact le_max_right ..
    exact (hA (t,z) ⟨ht,mem_closedBall_zero_iff.mpr
      ((hr t ht z hz).trans (le_max_right ..))⟩).trans (le_max_left ..)
  obtain ⟨B,hB⟩ := derivative_box j P.phaseDeriv P.phaseC
  let L := max 1 (max (max A 0) B)
  have hl : max A 0 ≤ L := le_max_of_le_right (le_max_left ..)
  have H := Scaled.raiseC hB (show B ≤ L from le_max_of_le_right (le_max_right ..))
  refine ⟨R,L,le_max_left ..,le_max_left ..,⟨Scaled.raiseC j hl,?_⟩,H.bd⟩
  intro t ht z w
  exact Jet.mean (P.phaseDeriv t ht) (H.bd t ht) z w

def c₀ := P.bounds.choose
def cf := P.bounds.choose_spec.choose
theorem hc₀ : 1 ≤ P.c₀ := P.bounds.choose_spec.choose_spec.1
theorem hcf : 0 < P.cf := zero_lt_one.trans_le P.bounds.choose_spec.choose_spec.2.1
theorem jet : Box P.c₀ P.cf T P.f := P.bounds.choose_spec.choose_spec.2.2.1
theorem derivBound : ∀ t ∈ Icc 0 T, ∀ z, ‖P.phaseD t z‖ ≤ P.cf :=
  P.bounds.choose_spec.choose_spec.2.2.2

def shift (s : ℝ) (r : ℝ) := P.f (s+r)
theorem shifted (hs : 0 ≤ s) (hd : s+d ≤ T) (hr : P.c₀ ≤ R) (hl : P.cf ≤ L) :
    Mild (P.f s) R L d (shift P s) := by
  have sub (t) (ht : t ∈ Icc 0 d) : s+t ∈ Icc 0 T :=
    ⟨add_nonneg hs ht.1,(add_le_add_right ht.2 s).trans hd⟩
  have B : Box R L d (shift P s) := by
    refine ⟨⟨P.hcf.le.trans hl,?_,fun t ht z => (P.jet.bd _ (sub t ht) z).trans hl,
      fun t ht z hz => (P.jet.supp _ (sub t ht) z hz).trans hr⟩,?_⟩
    · exact P.fc.comp (f := fun q : ℝ × PhasePoint => (s+q.1,q.2))
        (by fun_prop) (fun q hq => ⟨sub _ hq.1,trivial⟩)
    · intro t ht z w
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => (P.phaseDeriv _ (sub t ht) y).hasFDerivWithinAt)
        (fun y _ => (P.derivBound _ (sub t ht) y).trans hl) convex_univ (mem_univ w) (mem_univ z)
  refine ⟨B,?_⟩
  intro t ht z
  unfold update
  rw [B.back_eq ht]
  let u := (B.flow ht).atPhase z
  have he : u t = z := (B.flow ht).initial ht _
  rcases ht.1.eq_or_lt with h0|h0
  · change P.f (s+t) z = P.f s (u 0)
    rw [h0,he,← h0,add_zero]
  let g := fun r => P.f (s+r) (u r)
  have hu : ContinuousOn u (Icc 0 t) := ((B.flow ht).continuousOn z).mono (Icc_subset_Icc_right ht.2)
  have hc : ContinuousOn g (Icc 0 t) := P.fc.comp
    ((continuousOn_const.add continuousOn_id).prodMk hu)
    (fun _ h => ⟨sub _ (Icc_subset_Icc_right ht.2 h),trivial⟩)
  have hv (r : ℝ) (h : r ∈ Ioo 0 t) : HasDerivAt g 0 r := by
    have ha : s+r ∈ Ioo 0 T := ⟨by linarith [h.1],by linarith [h.2,ht.2]⟩
    have hh := ((hasDerivAt_id' r).const_add s).prodMk
      (path_deriv B ht z (show r ∈ Ioo 0 d from ⟨h.1,h.2.trans_le ht.2⟩))
    rw [← P.vlasov _ ha (u r)]
    exact (P.derivative _ ha _).comp_hasDerivAt r hh
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h0 hc hv
  have hh := sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr h0).ne')
  unfold g at hh
  rw [he,add_zero] at hh
  exact hh

end First

def first (P : ClassicalDensity T) : First T :=
  ⟨P.f,P.fc,P.df,P.derivative,P.vlasov,P.phaseD,P.phaseDeriv,P.phaseC,_,P.jet.supp⟩
end
end NewtonI.VP.Picard.Tower
end
