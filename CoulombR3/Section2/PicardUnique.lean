import CoulombR3.Section2.PicardMild
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T s d : ℝ} {f : ℝ → PhasePoint → ℝ}

theorem path_deriv (h : Box R L T f) (hs : s ∈ Icc 0 T) (z : PhasePoint)
    {r : ℝ} (hr : r ∈ Ioo 0 T) :
    HasDerivAt ((h.flow hs).atPhase z) (vector f r ((h.flow hs).atPhase z r)) r := by
  have hJ : Icc 0 T ∈ 𝓝 r := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
  have hc := h.vc _ ((h.flow hs).continuousOn z)
  have hi := hc.integrableOn_Icc (μ := volume)
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable hJ
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_Icc hs (Ioo_subset_Icc_self hr))).intervalIntegrable hm
    (hc.continuousAt hJ)).const_add z
  exact hd.congr_of_eventuallyEq (by filter_upwards [hJ] with u hu using (h.flow hs).equation z u hu)

variable (P : ClassicalDensity T)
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

theorem classical_unique (Q : ClassicalDensity T) (h0 : P.f 0 = Q.f 0) :
    ∀ t ∈ Icc 0 T, P.f t = Q.f t := by
  let R := 4 * max 1 (max P.c₀ Q.c₀)
  let L := 2 * max 1 (max P.cf Q.cf)
  have r : 4 ≤ R := by unfold R; linarith [le_max_left (1:ℝ) (max P.c₀ Q.c₀)]
  have l : 1 ≤ L := by unfold L; linarith [le_max_left (1:ℝ) (max P.cf Q.cf)]
  have rp : P.c₀ ≤ R/4 := by unfold R; linarith [le_max_right (1:ℝ) (max P.c₀ Q.c₀),le_max_left P.c₀ Q.c₀]
  have rq : Q.c₀ ≤ R := by unfold R; linarith [le_max_right (1:ℝ) (max P.c₀ Q.c₀),le_max_right P.c₀ Q.c₀,Q.hc₀]
  have lp : P.cf ≤ L/2 := by unfold L; linarith [le_max_right (1:ℝ) (max P.cf Q.cf),le_max_left P.cf Q.cf]
  have lq : Q.cf ≤ L := by unfold L; linarith [le_max_right (1:ℝ) (max P.cf Q.cf),le_max_right P.cf Q.cf,Q.hcf]
  let δ := (1/2)/K R L
  have hp := kp R L
  have hδ : 0 < δ := by unfold δ; positivity
  have step (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n*δ → P.f t = Q.f t := by
    induction n with
    | zero =>
      intro t ht h
      rw [show t = 0 by simpa using le_antisymm (by simpa using h : t ≤ 0) ht.1]
      exact h0
    | succ n ih =>
      intro t ht h
      rw [Nat.cast_succ] at h
      by_cases he : t ≤ n*δ
      · exact ih _ ht he
      let s := (n:ℝ)*δ
      have hs : s ∈ Icc 0 T := ⟨by unfold s; positivity,(le_of_not_ge he).trans ht.2⟩
      have eq := ih s hs le_rfl
      have a : Seed (P.f s) R L := by
        refine ⟨r,l,P.jet.slice hs,fun z => (P.jet.bd s hs z).trans (by linarith),
          fun z hz => (P.jet.supp s hs z hz).trans rp,?_⟩
        intro z w
        exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ => (P.phaseDeriv s hs y).hasFDerivWithinAt)
          (fun y _ => (P.derivBound s hs y).trans lp) convex_univ (mem_univ w) (mem_univ z)
      have st : s+(t-s) ≤ T := by linarith [ht.2]
      have b := shifted Q hs.1 st rq lq
      rw [← eq] at b
      have hk : K R L*(t-s) ≤ 1/2 := by
        rw [mul_comm,← le_div_iff₀ hp]
        change t-s ≤ δ
        unfold s
        linarith
      have hh := Mild.unique a hk (shifted P hs.1 st (by linarith) (by linarith)) b
        (t-s) ⟨sub_nonneg.mpr (le_of_not_ge he),le_rfl⟩
      simpa [shift] using hh
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  exact step n t ht ((div_lt_iff₀ hδ).mp hn).le
end Picard
end
end CoulombR3.Section2.Background
