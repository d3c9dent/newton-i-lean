import CoulombR3.Section2.PicardClassical
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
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
end CoulombR3.Section2.Background
