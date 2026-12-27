import NewtonI.VP.TowerShift

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
TowerPhase, TowerSpace, TowerTime, TowerCommute. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- TowerPhase -/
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

theorem flatten {f : X → Y} (j : J n D C f) (hc : 0 ≤ C) (hd : 1 ≤ D) :
    J n 1 (C*D^n) f := by
  induction n generalizing Y C with
  | zero => rw [pow_zero,mul_one]; exact base.mpr j.lip
  | succ n ih =>
    obtain ⟨a,b,c⟩ := succ.mp j
    refine succ.mpr ⟨a,fun x => (b x).trans (le_mul_of_one_le_right hc (one_le_pow₀ hd)),?_⟩
    rw [mul_one,pow_succ',← mul_assoc]
    exact ih c (mul_nonneg hc (zero_le_one.trans hd))

theorem convergence (a : Seed p R L) (hk : K R L*T ≤ 1/2)
    {f : ℝ → PhasePoint → ℝ} (h : Mild p R L T f) (t) (ht : t ∈ Icc 0 T) (z) :
    Tendsto (fun i => iter a hk i t z) atTop (𝓝 (f t z)) := by
  obtain ⟨g,b,he,hr⟩ := a.limit_exists hk
  rw [← Mild.unique a hk ⟨b,he⟩ h t ht]
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [dist_eq_norm]; exact hr i t ht z)
    (vanishes L)

theorem phase_limit (a : Seed p R L) (hk : K R L*T ≤ 1/2)
    {f : ℝ → PhasePoint → ℝ} (h : Mild p R L T f) (hp : Jet.Smooth p)
    (t) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (f t) := by
  apply smooth_limit _ (convergence a hk h t ht)
  intro k
  obtain ⟨m,hm⟩ := of_smooth hp k
  obtain ⟨d,c,_,_,b⟩ := window a hk (ht.1.trans ht.2) hm
  exact ⟨d,c,fun i => b i t ht⟩

open Scaled
theorem global_bound (P : First T)
    (h : J n 1 M (P.f 0)) : ∃ B, ∀ t ∈ Icc 0 T, J n 1 B (P.f t) := by
  let R := 4 * P.c₀
  let L := max 1 (2 * P.cf)
  have hr : P.c₀ ≤ R := by unfold R; linarith [P.hc₀]
  have hl : P.cf ≤ L := by unfold L; linarith [P.hcf,le_max_right (1:ℝ) (2*P.cf)]
  have a (s : ℝ) (hs : s ∈ Icc 0 T) : Seed (P.f s) R L := by
    refine ⟨by unfold R; linarith [P.hc₀],le_max_left ..,P.jet.toCompactJet.slice hs,
      fun z => (P.jet.bd s hs z).trans hl,fun z hz => (P.jet.supp s hs z hz).trans
        (by unfold R; linarith),?_⟩
    intro z w
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (P.phaseDeriv s hs y).hasFDerivWithinAt)
      (fun y _ => (P.derivBound s hs y).trans (by unfold L; linarith [le_max_right (1:ℝ) (2*P.cf)]))
      convex_univ (mem_univ w) (mem_univ z)
  let δ := radius R L
  have hp : 0 < δ := Scaled.positive R L
  have step (m : ℕ) : ∃ B, ∀ t ∈ Icc 0 T, t ≤ m*δ → J n 1 B (P.f t) := by
    induction m with
    | zero =>
      refine ⟨M,?_⟩
      intro t he hle
      rw [le_antisymm (by simpa using hle : t ≤ 0) he.1]
      exact h
    | succ m ih =>
      obtain ⟨B,hB⟩ := ih
      let s := (m:ℝ)*δ
      by_cases hs : s ≤ T
      · have hs' : s ∈ Icc 0 T := ⟨by unfold s; positivity,hs⟩
        let d := min δ (T-s)
        have hd : 0 ≤ d := le_min hp.le (sub_nonneg.mpr hs)
        have he : s+d ≤ T := by unfold d; linarith [min_le_right δ (T-s)]
        have hk : K R L*d ≤ 1/2 := short (min_le_left ..)
        have H := First.shifted P hs'.1 he hr hl
        obtain ⟨D,C,hD,hC,j⟩ := window (a s hs') hk hd (hB s hs' le_rfl)
        refine ⟨max B (C*D^n),?_⟩
        intro t ht' k
        by_cases e : t ≤ s
        · exact (hB t ht' e).mono (le_max_left ..) zero_le_one
        have htd : t-s ∈ Icc 0 d := by
          rw [Nat.cast_succ] at k
          exact ⟨sub_nonneg.mpr (le_of_not_ge e),le_min (by unfold s; linarith) (by linarith [ht'.2])⟩
        have hj := J.closed (fun i => j i _ htd) (convergence (a s hs') hk H _ htd)
        have hw := (flatten hj (zero_le_one.trans hC) hD).mono (le_max_right B _) zero_le_one
        simpa [First.shift] using hw
      exact ⟨B,fun t he _ => hB t he (he.2.trans (le_of_not_ge hs))⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (T/δ)
  obtain ⟨B,b⟩ := step m
  exact ⟨B,fun t he => b t he (he.2.trans ((div_lt_iff₀ hp).mp hm).le)⟩

theorem phase_smooth (P : ClassicalDensity T) (hp : Jet.Smooth (P.f 0))
    (t) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (P.f t) := by
  apply contDiff_infty.mpr
  intro k
  obtain ⟨_,b⟩ := of_smooth hp k
  obtain ⟨_,j⟩ := global_bound (first P) b
  exact (j t ht).regular
end
end NewtonI.VP.Picard.Tower
end

/- TowerSpace -/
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

def S (k : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (f : ℝ → E → F) : Prop :=
  match k with
  | 0 => ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  | m+1 => ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, Differentiable ℝ (f t)) ∧ S m T (fun t => fderiv ℝ (f t))
termination_by k

variable {T : ℝ} {f : ℝ → X → Y} {g : ℝ → X → Z}
theorem S.cont (h : S n T f) : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) := by
  cases n with
  | zero => rwa [S] at h
  | succ => rw [S] at h; exact h.1

theorem S.congr {u : ℝ → X → Y} (h : S n T f) (he : ∀ t ∈ Icc 0 T, f t = u t) :
    S n T u := by
  have hc : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) :=
    h.cont.congr fun p hp => congrFun (he _ hp.1).symm _
  induction n generalizing Y with
  | zero => rwa [S]
  | succ n ih =>
    rw [S] at h ⊢
    refine ⟨hc,fun t ht => he t ht ▸ h.2.1 t ht,?_⟩
    have e : ∀ t ∈ Icc 0 T, fderiv ℝ (f t) = fderiv ℝ (u t) := fun t ht => by rw [he _ ht]
    exact ih h.2.2 e (h.2.2.cont.congr fun p hp => congrFun (e _ hp.1).symm _)

theorem buildS {d : ℝ → X → X →L[ℝ] Y}
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ))
    (hd : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (f t) (d t x) x)
    (h : S n T d) : S (n+1) T f := by
  rw [S]
  exact ⟨hc,fun t ht x => (hd t ht x).differentiableAt,
    h.congr fun t ht => funext fun x => (hd t ht x).fderiv.symm⟩

theorem S.lower (h : S (n+1) T f) : S n T f := by
  induction n generalizing Y with
  | zero => rw [S]; exact h.cont
  | succ n ih =>
    rw [S] at h ⊢
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem S.plus {u : ℝ → X → Y} (h : S n T f) (k : S n T u) :
    S n T (fun t x => f t x + u t x) := by
  induction n generalizing Y with
  | zero => rw [S]; exact h.cont.add k.cont
  | succ n ih =>
    rw [S] at h k
    exact buildS (h.1.add k.1)
      (fun t ht x => (h.2.1 t ht x).hasFDerivAt.add (k.2.1 t ht x).hasFDerivAt)
      (ih h.2.2 k.2.2)

theorem S.bil (h : S n T f) (k : S n T g) (A : Y →L[ℝ] Z →L[ℝ] W) :
    S n T (fun t x => A (f t x) (g t x)) := by
  induction n generalizing Y Z W with
  | zero => rw [S]; exact (A.continuous.comp_continuousOn h.cont).clm_apply k.cont
  | succ n ih =>
    have a := h.lower
    have b := k.lower
    rw [S] at h k
    exact buildS ((A.continuous.comp_continuousOn h.1).clm_apply k.1)
      (fun t ht x => A.hasFDerivAt_of_bilinear (h.2.1 t ht x).hasFDerivAt (k.2.1 t ht x).hasFDerivAt)
      ((ih a k.2.2 (A.precompR X)).plus (ih h.2.2 b (A.precompL X)))

theorem S.pre (h : S n T f) (A : Z →L[ℝ] X) (B : Y →L[ℝ] W) :
    S n T (fun t x => B (f t (A x))) := by
  induction n generalizing Y W with
  | zero =>
    rw [S]
    exact B.continuous.comp_continuousOn (h.cont.comp (f := fun p : ℝ × Z => (p.1,A p.2))
      (by fun_prop) (fun p hp => ⟨hp.1,trivial⟩))
  | succ n ih =>
    rw [S] at h
    exact buildS (B.continuous.comp_continuousOn (h.1.comp (f := fun p : ℝ × Z => (p.1,A p.2))
      (by fun_prop) (fun p hp => ⟨hp.1,trivial⟩)))
      (fun t ht x => B.hasFDerivAt.comp x ((h.2.1 t ht _).hasFDerivAt.comp x A.hasFDerivAt))
      (ih h.2.2 ((compL ℝ Z Y W B).comp ((compL ℝ Z X Y).flip A)))

theorem J.space [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (h : ∀ t ∈ Icc 0 T, J n D C (f t))
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) : S n T f := by
  induction n generalizing Y C with
  | zero => rwa [S]
  | succ n ih =>
    rw [S]
    exact ⟨hc,fun t ht => (succ.mp (h t ht)).1,
      ih (fun t ht => (succ.mp (h t ht)).2.2) (joint h hc)⟩
end
end NewtonI.VP.Picard.Tower
end

/- TowerTime -/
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

variable {T : ℝ} {f : ℝ → X → Y} {g : ℝ → X → Z}
def DT (T : ℝ) (f d : ℝ → X → Y) :=
  ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (d t x) t

def Q : ℕ → ℝ → (ℝ → X → Y) → Prop
  | 0, T, f => ∀ k, S k T f
  | n+1, T, f => (∀ k, S k T f) ∧ ∃ d, DT T f d ∧ Q n T d

theorem Q.space (h : Q n T f) (k : ℕ) : S k T f := by
  cases n with
  | zero => exact h k
  | succ => exact h.1 k

theorem Q.lower (h : Q (n+1) T f) : Q n T f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨a,d,b,c⟩ := h
    exact ⟨a,d,b,ih c⟩

theorem Q.plus {u : ℝ → X → Y} (h : Q n T f) (k : Q n T u) :
    Q n T (fun t x => f t x + u t x) := by
  induction n generalizing f u with
  | zero => exact fun i => (h.space i).plus (k.space i)
  | succ n ih =>
    obtain ⟨a,d,b,c⟩ := h
    obtain ⟨e,v,l,m⟩ := k
    exact ⟨fun i => (a i).plus (e i),_,fun t ht x => (b t ht x).add (l t ht x),ih c m⟩

theorem Q.bil (h : Q n T f) (k : Q n T g) (A : Y →L[ℝ] Z →L[ℝ] W) :
    Q n T (fun t x => A (f t x) (g t x)) := by
  induction n generalizing f g with
  | zero => exact fun i => (h.space i).bil (k.space i) A
  | succ n ih =>
    have p := h.lower
    have q := k.lower
    obtain ⟨a,d,b,c⟩ := h
    obtain ⟨e,v,l,m⟩ := k
    refine ⟨fun i => (a i).bil (e i) A,_,?_,(ih p m).plus (ih c q)⟩
    intro t ht x
    simpa [precompR,precompL] using (A.hasFDerivAt_of_bilinear (b t ht x).hasFDerivAt
      (l t ht x).hasFDerivAt).hasDerivAt

theorem Q.pre (h : Q n T f) (A : Z →L[ℝ] X) (B : Y →L[ℝ] W) :
    Q n T (fun t x => B (f t (A x))) := by
  induction n generalizing f with
  | zero => exact fun i => (h.space i).pre A B
  | succ n ih =>
    obtain ⟨a,d,b,c⟩ := h
    exact ⟨fun i => (a i).pre A B,_,fun t ht x =>
      B.hasFDerivAt.comp_hasDerivAt t (b t ht (A x)),ih c⟩

theorem steady (n : ℕ) {u : X → Y} (hu : ContDiff ℝ ∞ u) :
    Q n T (fun _ => u) := by
  have aux (i : ℕ) {v : X → Y} (h : ContDiff ℝ ∞ v) : S i T (fun _ => v) := by
    clear hu u
    induction i generalizing Y with
    | zero => rw [S]; exact h.continuous.comp_continuousOn continuousOn_snd
    | succ i ih =>
      rw [S]
      exact ⟨h.continuous.comp_continuousOn continuousOn_snd,
        fun _ _ => h.differentiable (by simp),ih (h.fderiv_right (by simp))⟩
  induction n generalizing u with
  | zero => exact fun i => aux i hu
  | succ n ih => exact ⟨fun i => aux i hu,fun _ _ => 0,
      fun t _ x => hasDerivAt_const t (u x),ih contDiff_const⟩
end
end NewtonI.VP.Picard.Tower
end

/- TowerCommute -/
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

variable {T R : ℝ} {f d : ℝ → PhasePoint → Y}
theorem time_box (hT : 0 < T) (b : CompactJet R C T f) (e : DT T f d)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ)) :
    ∃ M, CompactJet R M T d := by
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:PhasePoint) R)).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  have supp (t) (ht : t ∈ Icc 0 T) (z) (hz : d t z ≠ 0) : ‖z‖ ≤ R := by
    by_contra! hn
    have H : ContinuousOn (fun r => d r z) (Icc 0 T) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨hr,trivial⟩)
    have eq : EqOn (fun r => d r z) (fun _ => 0) (Ioo 0 T) := by
      intro r hr
      have he : (fun u => f u z) =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
        exact by_contra fun ne => (not_le.mpr hn) (b.supp u (Ioo_subset_Icc_self hu) z ne)
      exact (e r hr z).unique ((hasDerivAt_const r (0:Y)).congr_of_eventuallyEq he)
    rw [← closure_Ioo hT.ne] at H ht
    have := mem_closure_iff_nhdsWithin_neBot.mp ht
    exact hz (tendsto_nhds_unique ((H t ht).mono subset_closure).tendsto
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun r hr => (eq hr).symm)))
  refine ⟨max A 0,le_max_right ..,hc,?_,supp⟩
  intro t ht z
  by_cases hz : d t z = 0
  · rw [hz,norm_zero]; exact le_max_right ..
  exact (hA (t,z) ⟨ht,mem_closedBall_zero_iff.mpr (supp t ht z hz)⟩).trans (le_max_left ..)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem slice {u : ℝ → X → Y} (h : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ)) (x : X) :
    ContinuousOn (fun t => u t x) (Icc 0 T) :=
  h.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,trivial⟩)

omit [NormedSpace ℝ X] in
theorem primitive_time [FiniteDimensional ℝ Y] {u v : ℝ → X → Y}
    (hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) (e : DT T u v)
    {t} (ht : t ∈ Icc 0 T) (x : X) :
    u t x = u 0 x + ∫ r in (0:ℝ)..t, v r x := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((slice hu x).mono sub)
    (fun r hr => e r ⟨hr.1,hr.2.trans_le ht.2⟩ x)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact (slice hv x).mono sub))]
  abel

theorem commute [FiniteDimensional ℝ Y] (b : CompactJet R C T f)
    (a : CompactJet R M T d) (e : DT T f d) (hf : S 1 T f) (hd : S 1 T d) :
    DT T (fun t => fderiv ℝ (f t)) (fun t => fderiv ℝ (d t)) := by
  rw [S] at hf hd
  obtain ⟨B,j⟩ := derivative_box a (fun r hr x => (hd.2.1 r hr x).hasFDerivAt) hd.2.2.cont
  intro t ht x
  have ht' := Ioo_subset_Icc_self ht
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht'.1.trans ht'.2⟩
  have hJ := Icc_mem_nhds ht.1 ht.2
  have hi : IntegrableOn (fun r => fderiv ℝ (d r) x) (Icc 0 T) volume := (slice j.cont x).integrableOn_Icc
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable hJ
  have ii : IntervalIntegrable (fun r => fderiv ℝ (d r) x) volume 0 t :=
    ContinuousOn.intervalIntegrable ((slice j.cont x).mono (uIcc_subset_Icc h0 ht'))
  have hh := intervalIntegral.integral_hasDerivAt_right ii hm ((slice j.cont x).continuousAt hJ)
  refine (hh.const_add (fderiv ℝ (f 0) x)).congr_of_eventuallyEq ?_
  filter_upwards [hJ] with r hr
  have eq : f r = fun y => f 0 y + ∫ v in (0:ℝ)..r, d v y :=
    funext (primitive_time b.cont a.cont e hr)
  rw [eq]
  exact (((hf.2.1 0 h0 x).hasFDerivAt.add (Jet.integrateD a.cont
    (fun v hv y => (hd.2.1 v hv y).hasFDerivAt) j.cont j.bd h0 hr x))).fderiv
end
end NewtonI.VP.Picard.Tower
end
