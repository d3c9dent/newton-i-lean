import NewtonI.VP.PicardForce

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
PicardInterpolation, PicardLifespan, PicardUpgrade. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- PicardInterpolation -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {F : ℕ → ℝ → PhasePoint → E} {f : ℝ → PhasePoint → E}
    {D : ℕ → ℝ → PhasePoint → PhasePoint →L[ℝ] E}

theorem interpolate {g : PhasePoint → E} {d : PhasePoint → PhasePoint →L[ℝ] E}
    {b A r : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hr : 0 < r)
    (hd : ∀ z, HasFDerivAt g (d z) z)
    (hs : ∀ z, ‖g z‖ ≤ b) (hl : ∀ x y, ‖d x-d y‖ ≤ A * ‖x-y‖) (x : PhasePoint) :
    ‖d x‖ ≤ A*r + 2*b/r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x+r • v
  have e : y-x = r • v := add_sub_cancel_left ..
  have hy : ‖y-x‖ = r := by rw [e,norm_smul,hv,mul_one,Real.norm_of_nonneg hr.le]
  have h : ‖g y-g x-d x (y-x)‖ ≤ A*r*‖y-x‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z _ => (hd z).hasFDerivWithinAt) ?_ (convex_closedBall x r)
      (mem_closedBall_self hr.le) (by rw [mem_closedBall,dist_eq_norm,hy])
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    exact (hl z x).trans (mul_le_mul_of_nonneg_left hz ha)
  have h' := norm_sub_le (g y-g x) (g y-g x-d x (y-x))
  rw [sub_sub_cancel,e,map_smul,norm_smul,Real.norm_of_nonneg hr.le] at h'
  have h'' := h'.trans (add_le_add ((norm_sub_le ..).trans (add_le_add (hs y) (hs x)))
    (by rw [← map_smul,← e]; exact h : ‖g y-g x-r • d x v‖ ≤ A*r*‖y-x‖))
  rw [hy] at h''
  apply (mul_le_mul_iff_right₀ hr).mp
  field_simp
  nlinarith

theorem upgrade {A : ℝ} (ha : 0 ≤ A)
    (hf : TendstoUniformlyOn (fun n => uncurry (F n)) (uncurry f) atTop (Icc 0 T ×ˢ univ))
    (hd : ∀ n t, t ∈ Icc 0 T → ∀ x, HasFDerivAt (F n t) (D n t x) x)
    (hc : ∀ n, ContinuousOn (uncurry (D n)) (Icc 0 T ×ˢ univ))
    (hl : ∀ n t, t ∈ Icc 0 T → ∀ x y, ‖D n t x - D n t y‖ ≤ A*‖x-y‖) :
    ∃ d : ℝ → PhasePoint → PhasePoint →L[ℝ] E,
      TendstoUniformlyOn (fun n => uncurry (D n)) (uncurry d) atTop (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (f t) (d t x) x := by
  have tail (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T, ∀ x,
      dist (D n t x) (D m t x) < ε := by
    let r := ε/(8*(A+1))
    have hr : 0 < r := by unfold r; positivity
    have ra : r*(8*(A+1)) = ε := div_mul_cancel₀ _ (by positivity)
    let b := ε*r/16
    have hb : 0 < b := by unfold b; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hf b hb)
    refine ⟨N,fun n hn m hm t ht x => ?_⟩
    rw [dist_eq_norm]
    refine (interpolate (g := fun z => F n t z - F m t z) (d := fun z => D n t z-D m t z)
      (A := A+A) (b := b+b) (by positivity) (by positivity) hr
      (fun z => (hd n t ht z).sub (hd m t ht z)) ?_ ?_ x).trans_lt ?_
    · intro z
      rw [← dist_eq_norm]
      exact (dist_triangle _ (f t z) _).trans (add_le_add
        ((dist_comm ..).le.trans (hN n hn (t,z) ⟨ht,trivial⟩).le)
        (hN m hm (t,z) ⟨ht,trivial⟩).le)
    · intro y z
      rw [sub_sub_sub_comm,add_mul]
      exact (norm_sub_le ..).trans (add_le_add (hl n t ht y z) (hl m t ht y z))
    · have eq : 2*(b+b)/r = ε/4 := by unfold b; field_simp; ring
      rw [eq]
      linarith
  let d := fun t z => limUnder atTop (fun n => D n t z)
  have pt (t) (ht : t ∈ Icc 0 T) (z) : Tendsto (fun n => D n t z) atTop (𝓝 (d t z)) := by
    apply CauchySeq.tendsto_limUnder
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := tail ε he
    exact ⟨N,fun n hn m hm => hN n hn m hm t ht z⟩
  have hu : TendstoUniformlyOn (fun n => uncurry (D n)) (uncurry d) atTop (Icc 0 T ×ˢ univ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := tail _ (half_pos he)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro q hq
    refine lt_of_le_of_lt ?_ (half_lt_self he)
    apply le_of_tendsto ((pt q.1 hq.1 q.2).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop N] with m hm using (hN m hm n hn _ hq.1 _).le
  refine ⟨d,hu,hu.continuousOn (Eventually.of_forall hc).frequently,fun t ht x => ?_⟩
  exact hasFDerivAt_of_tendstoUniformly (g := f t) (g' := d t) (f := fun n => F n t) (f' := fun n => D n t)
    (Metric.tendstoUniformly_iff.mpr fun ε he =>
      (Metric.tendstoUniformlyOn_iff.mp hu ε he).mono fun n hn z => hn (t,z) ⟨ht,trivial⟩)
    (fun n => hd n t ht) (fun z => hf.tendsto_at (show (t,z) ∈ Icc 0 T ×ˢ univ from ⟨ht,trivial⟩)) x
end Picard
end
end NewtonI.VP
end

/- PicardLifespan -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
open scoped ContDiff

theorem overlap {T U : ℝ} (P : ClassicalDensity T) (Q : ClassicalDensity U)
    (h0 : P.f 0 = Q.f 0) : ∀ t ∈ Icc 0 (min T U), P.f t = Q.f t :=
  classical_unique (P.shorten (min_le_left T U)) (Q.shorten (min_le_right T U)) h0

theorem from_initial {p : PhasePoint → ℝ} (hp : HasCompactSupport p)
    (hc : ContDiff ℝ ∞ p) (hn : ∀ z, 0 ≤ p z) (hp0 : IsProbabilityMeasure (phaseDensity p)) :
    ∃ R L T, 0 < T ∧ T ≤ 1 ∧ ∃ f : ℝ → PhasePoint → ℝ,
      Mild p R L T f ∧ f 0 = p ∧ (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z) ∧
      (PhaseRegular T f → ∃ P : ClassicalDensity T, P.f = f ∧ P.f 0 = p ∧
        ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : NewtonData s s, B.f = f ∧ B.E = selfField f) := by
  obtain ⟨R,L,T,hT,ht,_,_,f,H,h0,_,hpos,_⟩ := local_picard hp (hc.of_le (by simp)) hn hp0
  refine ⟨R,L,T,hT,ht,f,H,h0,hpos,fun hr => ?_⟩
  obtain ⟨P,he⟩ := H.classical hT hn hp0 hr
  exact ⟨P,he,by rw [he,h0],H.window hT hn hp0 hr⟩

/-- Uniform time of characteristic restart over all prefixes with the same
initial datum, support bound and integrated field gradient bound. -/
theorem uniform_restart {p : PhasePoint → ℝ} (hp : HasCompactSupport p)
    (hc : ContDiff ℝ 1 p) (S A U : ℝ) :
    ∃ R L δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (P : ClassicalDensity T), 0 ≤ T → T ≤ U →
      P.f 0 = p → (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) →
      (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A →
      Seed (P.f T) R L ∧ ∃ g, Mild (P.f T) R L δ g ∧ g 0 = P.f T ∧
        ∀ v, Mild (P.f T) R L δ v → ∀ t ∈ Icc 0 δ, g t = v t := by
  obtain ⟨R₀,L₀,a⟩ := seed_of_smooth hp hc
  let R := 4 * max 1 S
  let L := max L₀ (L₀*Real.exp (U+A))
  let δ := (1/2)/K R L
  have hk := kp R L
  have hδ : 0 < δ := by unfold δ; positivity
  have he : K R L*δ ≤ 1/2 := by unfold δ; rw [mul_div_cancel₀ _ hk.ne']
  refine ⟨R,L,δ,hδ,?_⟩
  intro T P ht hu h0 hs hi
  have l := a.l
  have B : Mild (P.f 0) P.c₀ P.cf T P.f := by
    simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using
      shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
  have ht' : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  have seed : Seed (P.f T) R L := by
    refine ⟨by unfold R; linarith [le_max_left (1:ℝ) S],l.trans (le_max_left ..),
      P.jet.slice ht',?_,?_,?_⟩
    · intro z
      rw [B.fixed T ht' z,update,congrFun h0 (B.toBox.back T z)]
      exact (a.bd _).trans (le_max_left ..)
    · intro z hz
      unfold R
      linarith [hs z hz, le_max_right (1:ℝ) S]
    · intro z w
      refine (gradient_control P ht (C := L₀/2) (by linarith)
        (by rw [h0]; exact a.lip) z w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hh := Real.exp_le_exp.mpr (add_le_add hu hi)
      unfold L
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ L₀ by linarith),
        le_max_right L₀ (L₀*Real.exp (U+A))]
  obtain ⟨g,h,eq,_⟩ := seed.limit_exists he
  have H : Mild (P.f T) R L δ g := ⟨h,eq⟩
  exact ⟨seed,g,H,H.initial hδ.le,fun _ k => Mild.unique seed he H k⟩
end Picard
end
end NewtonI.VP
end

/- PicardUpgrade -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {p : PhasePoint → ℝ} {R L T : ℝ} (a : Seed p R L) (hk : K R L*T ≤ 1/2)

def iter (n : ℕ) := (a.seq hk n).val
def D1 (n : ℕ) (t : ℝ) := fderiv ℝ (iter a hk n t)
def D2 (n : ℕ) (t : ℝ) := fderiv ℝ (D1 a hk n t)

theorem first_bound (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : PhasePoint) :
    ‖D1 a hk n t x‖ ≤ L := by
  have h := (a.seq hk n).property
  exact norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
    (show LipschitzWith ⟨L,h.pos⟩ (iter a hk n t) from
      LipschitzWith.of_dist_le_mul fun y z => by
        rw [dist_eq_norm,dist_eq_norm]; exact h.lip t ht y z)

theorem upgrade_iterates {f : ℝ → PhasePoint → ℝ}
    (rate : ∀ n t, t ∈ Icc 0 T → ∀ z, ‖iter a hk n t z - f t z‖ ≤ err L n)
    (reg : ∀ n, PhaseRegular T (iter a hk n))
    {A : ℝ} (ha : 0 ≤ A)
    (lip : ∀ n t, t ∈ Icc 0 T → ∀ x y, ‖D2 a hk n t x - D2 a hk n t y‖ ≤ A*‖x-y‖) :
    PhaseRegular T f := by
  have hl := zero_le_one.trans a.l
  have h1 (n t) (ht : t ∈ Icc 0 T) (x) :
      HasFDerivAt (iter a hk n t) (D1 a hk n t x) x := ((reg n).diff t ht x).hasFDerivAt
  have h2 (n t) (ht : t ∈ Icc 0 T) (x) :
      HasFDerivAt (D1 a hk n t) (D2 a hk n t x) x := ((reg n).diff2 t ht x).hasFDerivAt
  have hu : TendstoUniformlyOn (fun n => uncurry (iter a hk n)) (uncurry f) atTop (Icc 0 T ×ˢ univ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [(vanishes L).eventually (gt_mem_nhds he)] with n hn
    intro q hq
    rw [dist_comm,dist_eq_norm]
    exact (rate n _ hq.1 _).trans_lt hn
  have hL (n t) (ht : t ∈ Icc 0 T) (x y) :
      ‖D1 a hk n t x - D1 a hk n t y‖ ≤ (A*1 + 2*L/1)*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (h2 n t ht z).hasFDerivWithinAt)
      (fun z _ => interpolate ha hl one_pos (h2 n t ht) (first_bound a hk n t ht) (lip n t ht) z)
      convex_univ (mem_univ y) (mem_univ x)
  obtain ⟨d,ud,cd,hd⟩ := upgrade (by positivity : 0 ≤ A*1 + 2*L/1) hu h1
    (fun n => (reg n).cont) hL
  obtain ⟨dd,_,cdd,hdd⟩ := upgrade ha ud h2 (fun n => (reg n).cont2) lip
  have eq (t) (ht : t ∈ Icc 0 T) : fderiv ℝ (f t) = d t := funext fun x => (hd t ht x).fderiv
  refine ⟨fun t ht x => (hd t ht x).differentiableAt,cd.congr ?_,?_,cdd.congr ?_⟩
  · intro q hq
    exact (hd _ hq.1 _).fderiv
  · intro t ht x
    rw [eq t ht]
    exact (hdd t ht x).differentiableAt
  · intro q hq
    simp only [eq _ hq.1]
    exact (hdd _ hq.1 _).fderiv

theorem classic_of_iterates (ht : 0 < T) (hn : ∀ z, 0 ≤ p z)
    (hp : IsProbabilityMeasure (phaseDensity p))
    (reg : ∀ n, PhaseRegular T (iter a hk n))
    {A : ℝ} (ha : 0 ≤ A)
    (lip : ∀ n t, t ∈ Icc 0 T → ∀ x y, ‖D2 a hk n t x - D2 a hk n t y‖ ≤ A*‖x-y‖) :
    ∃ P : ClassicalDensity T, P.f 0 = p ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : NewtonData s s, B.f = P.f ∧ B.E = selfField P.f := by
  obtain ⟨f,h,he,hr⟩ := a.limit_exists hk
  have H : Mild p R L T f := ⟨h,he⟩
  obtain ⟨P,hP⟩ := H.classical ht hn hp (upgrade_iterates a hk hr reg ha lip)
  exact ⟨P,by rw [hP,H.initial ht.le],P.has_background ht⟩
end Picard
end
end NewtonI.VP
end
