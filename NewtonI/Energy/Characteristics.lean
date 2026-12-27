import NewtonI.Energy.Work

/-! Characteristic differentiability on the observation window.
We reason from the integral transport equations. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Energy
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t : ℝ}

lemma pos_deriv (ht : t ∈ Icc 0 B.T) (z : PhasePoint) :
    HasDerivWithinAt (fun u => (B.Φ u z).1) (B.Φ t z).2 (Icc 0 B.T) t := by
  have : Fact (t ∈ Icc 0 B.T) := ⟨ht⟩
  have hc := B.hΦ_cont_vel z
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a:=0) (s:=Icc 0 B.T)
    (hc.mono (uIcc_subset_Icc B.start_time ht) |>.intervalIntegrable)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.add_const z.1).congr
    (fun s hs => sub_eq_iff_eq_add.mp (B.hΦ_ode_pos s hs z))
    (sub_eq_iff_eq_add.mp (B.hΦ_ode_pos t ht z))

lemma vel_deriv (ht : t ∈ Icc 0 B.T) (z : PhasePoint) :
    HasDerivWithinAt (fun u => (B.Φ u z).2) (B.E t (B.Φ t z).1) (Icc 0 B.T) t := by
  have : Fact (t ∈ Icc 0 B.T) := ⟨ht⟩
  have hc : ContinuousOn (fun u => B.E u (B.Φ u z).1) (Icc 0 B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (B.hΦ_cont_pos z)) (fun _ h => ⟨h,trivial⟩)
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a:=0) (s:=Icc 0 B.T)
    (hc.mono (uIcc_subset_Icc B.start_time ht) |>.intervalIntegrable)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.add_const z.2).congr
    (fun s hs => sub_eq_iff_eq_add.mp (B.hΦ_ode_vel s hs z))
    (sub_eq_iff_eq_add.mp (B.hΦ_ode_vel t ht z))

lemma posD (ht : t ∈ Ioo 0 B.T) (z : PhasePoint) :
    HasDerivAt (fun u => (B.Φ u z).1) (B.Φ t z).2 t :=
  (B.pos_deriv (Ioo_subset_Icc_self ht) z).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma velD (ht : t ∈ Ioo 0 B.T) (z : PhasePoint) :
    HasDerivAt (fun u => (B.Φ u z).2) (B.E t (B.Φ t z).1) t :=
  (B.vel_deriv (Ioo_subset_Icc_self ht) z).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma speedD (ht : t ∈ Ioo 0 B.T) (z : PhasePoint) :
    HasDerivAt (fun u => speed (B.Φ u z)) (B.power t (B.Φ t z)) t := by
  have hd := B.velD ht z
  have hh := (hd.inner ℝ hd).const_mul (1/2:ℝ)
  simp only [real_inner_self_eq_norm_sq] at hh
  refine hh.congr_deriv ?_
  rw [power,real_inner_comm (B.E t _)]
  ring

lemma pairD (ht : t ∈ Ioo 0 B.T) (z : PairPoint)
    (hv : 0 < ‖(B.Φ t z.1).1 - (B.Φ t z.2).1‖) :
    HasDerivAt (fun u => invDist (B.both u z)) (rate (B.both t z)) t := by
  let v (u : ℝ) := (B.Φ u z.1).2 - (B.Φ u z.2).2
  have hd : HasDerivAt (fun u => (B.Φ u z.1).1-(B.Φ u z.2).1) (v t) t :=
    (B.posD ht z.1).sub (B.posD ht z.2)
  refine (Particles.reciprocal v hd hv).congr_deriv ?_
  rw [rate,field,gravity,inner_neg_right]
  rfl

end
end NewtonI.NewtonBackground
