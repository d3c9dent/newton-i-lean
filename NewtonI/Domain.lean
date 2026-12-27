import NewtonI.Lifetime

/-! The physical lifetime, open regular domain and measurable endpoint map.
The definition by supremum includes 0 at initial coincidences and ∞ for
global solutions. -/
open MeasureTheory Metric Set Filter Function
open scoped Topology NNReal ENNReal Classical
open CoulombR3.Section1
namespace NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {T U d : ℝ} {x y : State n} {z w : ℝ → State n}

/-- The maximal forward lifespan in (A). -/
def lifetime (x : State n) : ℝ≥0∞ :=
  ⨆ u : {u : ℝ // 0 ≤ u ∧ x ∈ domain u}, ENNReal.ofReal u.val

theorem domain_zero : domain (n:=n) 0 = safe 0 := by
  ext x
  constructor
  · rintro ⟨z,h⟩
    simpa only [h.initial] using h.apart 0 ⟨le_rfl,le_rfl⟩
  intro h
  let f : ℝ → State n := fun t => x + t • rhs x
  have e : f 0 = x := by simp [f]
  refine ⟨f,e,?_,?_⟩
  · intro t ht
    rw [mem_Icc,le_antisymm_iff.symm] at ht
    subst t
    rw [e]
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (rhs x)).const_add x)
  · intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1
    rwa [this,e]

theorem lifetime_gt_iff (hn : 0 < n) (ht : 0 ≤ T) :
    ENNReal.ofReal T < lifetime x ↔ x ∈ domain T := by
  unfold lifetime
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨⟨u,_,h⟩,e⟩
    exact domain_anti (ENNReal.ofReal_lt_ofReal_iff'.mp e).1.le h
  rintro ⟨z,h⟩
  obtain ⟨d,hd,hs⟩ := h.uniform
  obtain ⟨C⟩ := chart_exists hn ht hd
  obtain ⟨U,hU,g⟩ := C.extend (x:=x) ht hd
    (fun t e => (C.coincide h hs e).symm ▸ hs t e)
  exact ⟨⟨U,ht.trans hU.le,C.traj x,g⟩,(ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hU)).mpr hU⟩

theorem lifetime_eq_zero_iff (hn : 0 < n) :
    lifetime x = 0 ↔ ∃ i j, i ≠ j ∧ (x i).1 = (x j).1 := by
  have h := lifetime_gt_iff (x:=x) hn (le_refl (0:ℝ))
  rw [ENNReal.ofReal_zero,domain_zero] at h
  rw [← nonpos_iff_eq_zero,← not_lt,h]
  simp only [safe,CoulombR3.Section2.Particles.safe,CoulombR3.Section2.Particles.diff,
    mem_ofPred_eq,norm_sub_pos_iff]
  push Not
  rfl

theorem local_chart (hn : 0 < n) (ht : 0 ≤ T) (hx : x ∈ domain T) :
    ∃ d : ℝ, 0 < d ∧ ∃ C : Chart n T d, ∀ᶠ y in 𝓝 x, Regular y T (C.traj y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨d,hd,hs⟩ := hz.uniform
  obtain ⟨C⟩ := chart_exists hn ht hd
  have he := C.coincide hz hs
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_Icc.image_of_continuousOn hz.cont).exists_thickening_subset_open
    (open_safe d) (image_subset_iff.mpr hs)
  refine ⟨d,hd,C,?_⟩
  filter_upwards [ball_mem_nhds x (div_pos hδ (Real.exp_pos (C.K*(T+1))))] with y hy
  refine C.regular hd (by linarith) ?_
  intro t h
  apply hsub
  refine mem_thickening_iff.mpr ⟨z t,mem_image_of_mem _ h,?_⟩
  rw [← he h,dist_eq_norm]
  exact (C.stable y x t ⟨h.1,by linarith [h.2]⟩).trans_lt
    ((lt_div_iff₀ (Real.exp_pos _)).mp (by rw [← dist_eq_norm]; exact hy))

theorem open_domain (hn : 0 < n) (ht : 0 ≤ T) : IsOpen (domain (n:=n) T) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨d,_,C,h⟩ := local_chart hn ht hx
  exact h.mono fun y hy => ⟨C.traj y,hy⟩

theorem lifetime_lsc (hn : 0 < n) : LowerSemicontinuous (lifetime (n:=n)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro u
  by_cases h : u = ⊤
  · simp [h]
  rw [show (lifetime (n:=n)) ⁻¹' Ioi u = domain u.toReal by
    ext x
    rw [mem_preimage,mem_Ioi,← lifetime_gt_iff hn ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h]]
  exact open_domain hn ENNReal.toReal_nonneg

/-- Zero is only a totalization outside the domain. The law below uses a
separate cemetery value. -/
def evolve (T : ℝ) (x : State n) : State n :=
  if hx : x ∈ domain T then hx.choose T else 0

theorem Regular.evolve_eq (h : Regular x T z) (hn : 0 < n) {t} (ht : t ∈ Icc 0 T) :
    evolve t x = z t := by
  have hx : x ∈ domain t := ⟨z,h.mono ht.2⟩
  rw [evolve,dite_eq_left hx]
  exact hx.choose_spec.unique (h.mono ht.2) hn ⟨ht.1,le_rfl⟩

theorem continuousAt_evolve (hn : 0 < n) (ht : 0 ≤ T) (hx : x ∈ domain T) :
    ContinuousAt (evolve T) x := by
  obtain ⟨d,_,C,h⟩ := local_chart hn ht hx
  have hc : LipschitzWith ⟨Real.exp (C.K*(T+1)),(Real.exp_pos _).le⟩
      (fun y => C.traj y T) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro y w
    rw [dist_eq_norm,dist_eq_norm,mul_comm]
    exact C.stable y w T ⟨ht,by linarith⟩
  exact hc.continuous.continuousAt.congr (h.mono (fun y hy => (hy.evolve_eq hn ⟨ht,le_rfl⟩).symm))

theorem measurable_evolve (hn : 0 < n) (ht : 0 ≤ T) : Measurable (evolve (n:=n) T) := by
  have hd := open_domain hn ht
  have hc : ContinuousOn (evolve (n:=n) T) (domain T) :=
    fun _ hx => (continuousAt_evolve hn ht hx).continuousWithinAt
  have he : (domain T).indicator (evolve (n:=n) T) = evolve T := by
    funext x
    by_cases hx : x ∈ domain T
    · exact indicator_of_mem hx _
    simp [hx,evolve]
  rw [← he]
  exact hc.measurable_piecewise continuous_zero.continuousOn hd.measurableSet

theorem injOn_evolve (hn : 0 < n) (ht : 0 ≤ T) :
    InjOn (evolve (n:=n) T) (domain T) := by
  rintro x ⟨z,hz⟩ y ⟨w,hw⟩ h
  rw [hz.evolve_eq hn ⟨ht,le_rfl⟩,hw.evolve_eq hn ⟨ht,le_rfl⟩] at h
  exact hz.injective hw hn ht h

theorem regular_motion (hn : 0 < n) (ht : 0 ≤ T) (hx : x ∈ domain T) :
    Regular x T (fun t => if t < 0 then x + t • rhs x else evolve t x) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨d,hd,hs⟩ := hz.uniform
  obtain ⟨C⟩ := chart_exists hn ht hd
  obtain ⟨U,hU,g⟩ := C.extend (x:=x) ht hd
    (fun t e => (C.coincide hz hs e).symm ▸ hs t e)
  let f := fun t : ℝ => if t < 0 then x + t • rhs x else evolve t x
  have e (t : ℝ) (h : t ∈ Icc 0 U) : f t = C.traj x t := by
    rw [show f t = evolve t x from ite_eq_right h.1.not_gt]
    exact g.evolve_eq hn h
  refine ⟨(e _ ⟨le_rfl,ht.trans hU.le⟩).trans g.initial,?_,?_⟩
  · intro t h
    have hu := Icc_subset_Icc_right hU.le h
    change HasDerivAt f (rhs (f t)) t
    rw [e t hu]
    rcases h.1.eq_or_lt with h0 | hp
    · subst t
      rw [g.initial]
      have h0 : f 0 = x := (e 0 hu).trans g.initial
      have l : HasDerivWithinAt f (rhs x) (Iio 0) 0 := by
        have hd' : HasDerivAt (fun s : ℝ => x + s • rhs x) (rhs x) 0 := by
          simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (rhs x)).const_add x)
        exact hd'.hasDerivWithinAt.congr (fun s hs => ite_eq_left hs) (by simp [h0])
      have r : HasDerivWithinAt f (rhs x) (Icc 0 U) 0 := by
        have hh := g.deriv 0 hu
        rw [g.initial] at hh
        exact hh.hasDerivWithinAt.congr e (e 0 hu)
      apply (l.union r).hasDerivAt
      refine mem_of_superset (Iio_mem_nhds (ht.trans_lt hU)) ?_
      exact fun s hs => (lt_or_ge s 0).imp_right fun a => ⟨a,le_of_lt hs⟩
    · apply (g.deriv t hu).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hp (h.2.trans_lt hU)] with s hs using e s hs
  · intro t h
    have hu := Icc_subset_Icc_right hU.le h
    change f t ∈ safe 0
    rw [e t hu]
    exact g.apart t hu
end
end NewtonI.Particles
