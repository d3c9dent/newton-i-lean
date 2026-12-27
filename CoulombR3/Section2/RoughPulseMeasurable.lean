import CoulombR3.Section2.RoughJointHit

open Set MeasureTheory Filter Function
open scoped Interval Topology
namespace CoulombR3.Section2
open CoulombR3.Section1

variable {Ω : Type*} [MeasurableSpace Ω]

theorem rough_measurable_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {f : Ω → ℝ → E} (hf : Measurable (uncurry f)) {l r : Ω → ℝ}
    (hl : Measurable l) (hr : Measurable r) :
    Measurable fun x => ∫ u in l x..r x, f x u := by
  have part (s t : Ω → ℝ) (hs : Measurable s) (ht : Measurable t) :
      Measurable fun x => ∫ u in Ioc (s x) (t x), f x u := by
    let A := {p : Ω × ℝ | s p.1 < p.2 ∧ p.2 ≤ t p.1}
    have ha : MeasurableSet A := (measurableSet_lt (hs.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (ht.comp measurable_fst))
    have h := ((hf.indicator ha).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    convert h using 1
    funext x
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  exact (part l r hl hr).sub (part r l hr hl)

namespace RoughSpatialField
variable (B : RoughSpatialField) {a b : ℝ}

noncomputable def pulseIter (g : ℝ → R3) (s : ℝ) (q : PhasePoint) : ℕ → ℝ → PhasePoint
  | 0 => fun _ => q
  | n+1 => fun t => q + ∫ u in s..t, B.phase g u (pulseIter g s q n u)

set_option maxHeartbeats 800000 in
theorem pulseIter_measurable {g : Ω → ℝ → R3} (hg : Measurable (uncurry g))
    {s : Ω → ℝ} (hs : Measurable s) {q : Ω → PhasePoint} (hq : Measurable q)
    (n : ℕ) : Measurable fun p : Ω × ℝ => B.pulseIter (g p.1) (s p.1) (q p.1) n p.2 := by
  induction n with
  | zero => simp only [pulseIter]; exact hq.comp measurable_fst
  | succ n ih =>
    let f (p : Ω × ℝ) (u : ℝ) := B.phase (g p.1) u (B.pulseIter (g p.1) (s p.1) (q p.1) n u)
    have hpr : Measurable (fun p : (Ω × ℝ) × ℝ => (p.1.1,p.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have hf : Measurable (uncurry f) := (ih.comp hpr).snd.prodMk
      ((B.measurable_value.comp (measurable_snd.prodMk (ih.comp hpr).fst)).add (hg.comp hpr))
    simp only [pulseIter]
    exact (hq.comp measurable_fst).add (rough_measurable_interval (f := f) hf (hs.comp measurable_fst) measurable_snd)

set_option maxHeartbeats 1400000 in
theorem pulseIter_limit {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (q : PhasePoint) :
    Tendsto (fun n => B.pulseIter g s q n t) atTop (𝓝 ((B.flow hs hg).atPhase q t)) := by
  let X := (B.flow hs hg).atPhase q
  let Y := B.pulseIter g s q
  let K := max 1 B.lip
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  have hc : ContinuousOn X (Icc a b) := (B.flow hs hg).continuousOn q
  have hab := hs.1.trans hs.2
  have hY (n : ℕ) : ContinuousOn (Y n) (Icc a b) := by
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (B.phase_integrable hg ih)
      have h := intervalIntegral.continuousOn_primitive_interval' hi
        (uIcc_of_le hab ▸ hs : s ∈ uIcc a b)
      rw [uIcc_of_le hab] at h
      exact continuousOn_const.add h
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuousOn_const (c := q)).sub hc).norm).bddAbove
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM ⟨s,hs,rfl⟩)
  have bound (n : ℕ) (r : ℝ) (hr : r ∈ Icc a b) :
      ‖Y n r - X r‖ ≤ (K * |r-s|)^n / (n.factorial : ℝ) * M := by
    induction n generalizing r with
    | zero =>
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
      exact hM ⟨r,hr,rfl⟩
    | succ n ih =>
      have hi (f : ℝ → PhasePoint) (hf : ContinuousOn f (Icc a b)) :
          IntervalIntegrable (fun u => B.phase g u (f u)) volume s r :=
        ((B.phase_integrable hg hf).mono_set (uIcc_subset_Icc hs hr)).intervalIntegrable
      have hstep : ‖Y (n+1) r - X r‖ ≤ ∫ u in uIoc s r, K * ‖Y n u - X u‖ := by
        change ‖(q + ∫ u in s..r, B.phase g u (Y n u)) - (B.flow hs hg).atPhase q r‖ ≤ _
        rw [(B.flow hs hg).equation q r hr,add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hi _ (hY n)) (hi _ hc)]
        refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
        have hh : IntegrableOn (fun u => K * ‖Y n u - X u‖) (Icc a b) volume := (continuousOn_const.mul ((hY n).sub hc).norm :
          ContinuousOn (fun u => K * ‖Y n u - X u‖) (Icc a b)).integrableOn_Icc
        exact setIntegral_mono_on ((hi _ (hY n)).sub (hi _ hc)).norm.def'
          (hh.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs hr))) measurableSet_uIoc
          (fun u _ => B.phase_lipschitz g u _ _)
      let c := K ^ n * K / (n.factorial : ℝ) * M
      have hi' : IntegrableOn (fun u : ℝ => c * |u-s| ^ n) (uIoc s r) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).abs.pow n)).intervalIntegrable s r).def'
      refine hstep.trans ?_
      have hh : IntegrableOn (fun u => K * ‖Y n u - X u‖) (Icc a b) volume := (continuousOn_const.mul ((hY n).sub hc).norm :
        ContinuousOn (fun u => K * ‖Y n u - X u‖) (Icc a b)).integrableOn_Icc
      calc
        _ ≤ ∫ u in uIoc s r, c * |u-s| ^ n := by
          refine setIntegral_mono_on (hh.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs hr)))
            hi' measurableSet_uIoc fun u hu => ?_
          apply (mul_le_mul_of_nonneg_left (ih u (uIcc_subset_Icc hs hr (uIoc_subset_uIcc hu))) hK).trans_eq
          dsimp [c]
          rw [mul_pow]
          ring
        _ = _ := by
          rw [integral_const_mul, integral_pow_abs_sub_uIoc]
          dsimp [c]
          rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow,pow_succ K]
          have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
          have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => bound n t ht)
    (by simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (K * |t-s|)).mul_const M)


theorem pulse_flow_measurable {g : Ω → ℝ → R3} (hg : Measurable (uncurry g))
    (hi : ∀ x, IntegrableOn (g x) (Icc a b))
    {s t : Ω → ℝ} (hs : Measurable s) (ht : Measurable t)
    (hs' : ∀ x, s x ∈ Icc a b) (ht' : ∀ x, t x ∈ Icc a b)
    {q : Ω → PhasePoint} (hq : Measurable q) :
    Measurable fun x => (B.flow (hs' x) (hi x)).atPhase (q x) (t x) := by
  exact measurable_of_tendsto_metrizable
    (f := fun n x => B.pulseIter (g x) (s x) (q x) n (t x))
    (fun n => (B.pulseIter_measurable hg hs hq n).comp (measurable_id.prodMk ht))
    (tendsto_pi_nhds.mpr fun x => B.pulseIter_limit (hi x) (hs' x) (ht' x) (q x))

end RoughSpatialField

noncomputable def roughKick (force : RoughPin → ℝ → R3) (d : ℝ) (p : RoughPin) : R3 :=
  p.2.2 + (2 : ℝ) • ∫ r in p.1..p.1+d, force p r

theorem roughKick_measurable {force : RoughPin → ℝ → R3} (hf : Measurable (uncurry force))
    (d : ℝ) : Measurable (roughKick force d) :=
  measurable_snd.snd.add ((measurable_const (a := (2 : ℝ))).smul
    (rough_measurable_interval (f := force) hf measurable_fst (measurable_fst.add (measurable_const (a := d)))))

theorem roughKick_rotate (force : RoughPin → ℝ → R3) (d : ℝ) (p : RoughPin)
    (A : R3 →L[ℝ] R3) (hi : IntervalIntegrable (force p) volume p.1 (p.1+d))
    (he : ∀ t, force (p.1,A p.2.1,A p.2.2) t = A (force p t)) :
    roughKick force d (p.1,A p.2.1,A p.2.2) = A (roughKick force d p) := by
  simp only [roughKick,he,map_add,map_smul,A.intervalIntegral_comp_comm hi]


open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1200000 in
theorem rough_pulse_phase_measurable {a b : ℝ} {Y : Type*} [MeasurableSpace Y]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g : Y → RoughVertexForces V a b)
    (hg : ∀ v, Measurable (fun p : Y × ℝ => (g p.1).force v p.2)) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (detached : Finset V) (pin : Y → V → RoughPin) (α : Y → V → PhasePoint)
    (hpin : ∀ v, Measurable (fun y => pin y v)) (hα : ∀ v, Measurable (fun y => α y v))
    (v : V) :
    Measurable (fun y => (roughArrayForest U hU root (g y) h0 detached (pin y)).vertexPhase B h0 (α y) v) := by
  by_cases hd : v ∈ detached
  · have he (y : Y) : (roughArrayForest U hU root (g y) h0 detached (pin y)).vertexPhase B h0 (α y) v =
        α y v := by rw [RoughRootedForest.vertexPhase_parent]; simp [roughArrayForest, hd]
    simpa only [he] using hα v
  · by_cases hv : 0 < U.dist root v
    · let p := treeParent U hU root v hv
      have hrec := rough_pulse_phase_measurable U hU root g hg B h0 detached pin α hpin hα p
      have he (y : Y) : (roughArrayForest U hU root (g y) h0 detached (pin y)).vertexPhase B h0 (α y) v =
          ((g y).pin h0 p v (pin y v)).transport B h0
            ((roughArrayForest U hU root (g y) h0 detached (pin y)).vertexPhase B h0 (α y) p) := by
        rw [RoughRootedForest.vertexPhase_parent]
        simp [roughArrayForest, hd, hv, p]
      let t (y : Y) := projIcc a b (h0.1.trans h0.2) (pin y v).1
      have ht : Measurable (fun y => (t y : ℝ)) :=
        measurable_subtype_coe.comp (continuous_projIcc.measurable.comp (hpin v).fst)
      have hu := B.pulse_flow_measurable (g := fun y => (g y).force p) (hg p)
        (fun y => (g y).integrable p) measurable_const ht (fun _ => h0) (fun y => (t y).property) hrec
      have hh := B.pulse_flow_measurable (g := fun y => (g y).force v) (hg v)
        (fun y => (g y).integrable v) ht measurable_const (fun y => (t y).property) (fun _ => h0)
        (hu.add (hpin v).snd)
      simp only [he]; exact hh
    · have he (y : Y) : (roughArrayForest U hU root (g y) h0 detached (pin y)).vertexPhase B h0 (α y) v =
          α y v := by rw [RoughRootedForest.vertexPhase_parent]; simp [roughArrayForest, hd, hv]
      simpa only [he] using hα v
termination_by U.dist root v
decreasing_by exact Nat.lt_of_succ_le (treeParent_spec U hU root v hv).2.le

end CoulombR3.Section2
