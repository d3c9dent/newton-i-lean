import CoulombR3.Section2.RoughKickBranches
open Set SimpleGraph MeasureTheory Function
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
variable {V : Type*} [Fintype V] [DecidableEq V]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {B : RoughSpatialField} {a T : ℝ} (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (h0 : 0 ∈ Icc (-a) T) (α : V → PhasePoint)

noncomputable def roughPriorTest (B : RoughSpatialField) (E : Set (V → RoughPin))
    (v w z : V) (δ η : ℝ) :=
  let X := roughOrbit U hU root B g h0 α
  roughJointHit E T (δ^3) η (fun p => (p v).1)
    (fun p t => ‖(X p w t).1 - (X p z t).1‖)
    (fun p t => max (|t-(p w).1| - |(p w).1-(p v).1|/2)
      ((Real.exp (max 1 B.lip * (T - (-a))))^2 * |t-(p w).1| - |(p w).1-(p v).1|/4)) ∪
  {p : V → RoughPin | |(p v).1 - (p w).1| ≤ 2*δ}

set_option maxHeartbeats 1200000 in
theorem roughPriorTest_bound (H : RoughShortField B a T)
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    {v w z : V} (hv : 0 < U.dist root v) (hne : v ≠ w)
    (hw : 0 < U.dist root w) (hpar : treeParent U hU root w hw = v)
    (ho : v ∉ (treePath U hU root z).support)
    (hfix : ∀ p x, g (update p v x) = g p)
    {δ η W R : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hD : η ≤ δ^3) (hW : 0 ≤ W)
    (hR : 0 < R) {E : Set (V → RoughPin)} (he : MeasurableSet E)
    (hmw : ∀ p ∈ E, (p w).1 ∈ Icc (-a) T)
    (hs : ∀ p ∈ E, ∀ t ∈ Icc (-a) T,
      ‖(roughOrbit U hU root B g h0 α p w t).2‖ ≤ W ∧
      ‖(roughOrbit U hU root B g h0 α p z t).2‖ ≤ W)
    (ν : Measure RoughPin) (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hd : ν ≤ A • (((volume : Measure ℝ).restrict (Icc (-a) T)).prod
      (μ.prod (roughPinVelocityLaw R)))) :
    let F := roughPriorTest U hU root g h0 α B E v w z δ η
    MeasurableSet F ∧ ∀ p, ν {x | update p v x ∈ F} ≤
      A * ENNReal.ofReal (T+a) *
        ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(1/3))^2 * (η/δ^3)) +
      A * ENNReal.ofReal (4*δ) * ENNReal.ofReal (257 * unitBallVolumeR3 * R^2) := by
  intro F
  have ht := H.tbar_pos.le.trans H.tbar_le
  constructor
  · let X := roughOrbit U hU root B g h0 α
    have hm (x : V) (t : ℝ) (h : t ∈ Icc (-a) T) : Measurable fun p => X p x t :=
      B.pulse_flow_measurable (g := fun p => (g p).force x) (hg x)
        (fun p => (g p).integrable x) measurable_const measurable_const (fun _ => h0) (fun _ => h)
        (rough_pulse_phase_measurable U hU root g hg B h0 ∅ id (fun _ => α)
          (fun y => measurable_pi_apply y) (fun _ => measurable_const) x)
    have sub : Icc 0 T ⊆ Icc (-a) T := Icc_subset_Icc h0.1 le_rfl
    have hc (p : V → RoughPin) (x : V) : ContinuousOn (X p x) (Icc 0 T) :=
      ((B.flow h0 ((g p).integrable x)).continuousOn _).mono sub
    apply MeasurableSet.union
    · exact roughJointHit_measurable he ht (measurable_pi_apply v).fst
        (fun t h => ((hm w t (sub h)).fst.sub (hm z t (sub h)).fst).norm)
        (by intro t _; fun_prop)
        (fun p => ((hc p w).fst.sub (hc p z).fst).norm)
        (by intro p; apply Continuous.continuousOn; fun_prop)
    · exact measurableSet_le ((measurable_pi_apply v).fst.sub (measurable_pi_apply w).fst).abs
        measurable_const
  intro p
  have hm : Measurable (update p v) := by fun_prop
  let : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  have eq (x : RoughPin) (i : V) (t : ℝ) :
      roughOrbit U hU root B g h0 α (update p v x) i t =
      (roughArrayForest U hU root (g p) h0 ∅ (update p v x)).vertexAt B h0
        ((g p).integrable i) α i t :=
    congrArg (fun f : RoughVertexForces V (-a) T =>
      (roughArrayForest U hU root f h0 ∅ (update p v x)).vertexAt B h0
        (f.integrable i) α i t) (hfix p x)
  have hd' : ν ≤ A • volume.prod (μ.prod (roughPinVelocityLaw R)) :=
    hd.trans (by
      intro s
      exact mul_le_mul' le_rfl (Measure.le_iff'.mp
        (Measure.prod_mono (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc (-a) T))
          (le_refl (μ.prod (roughPinVelocityLaw R)))) s))
  have hw' := roughPin_time_window (a := (p w).1-2*δ) (b := (p w).1+2*δ) hR hd'
  rw [show (p w).1+2*δ-((p w).1-2*δ) = 4*δ by ring] at hw'
  by_cases htime : (p w).1 ∈ Icc (-a) T
  case neg =>
    have sub : {x | update p v x ∈ F} ⊆ {x : RoughPin | x.1 ∈ Icc ((p w).1-2*δ) ((p w).1+2*δ)} := by
      intro x hx
      rcases hx with ⟨he',_⟩ | hn
      · have h := hmw _ he'
        rw [update_of_ne hne.symm] at h
        exact (htime h).elim
      change |(update p v x v).1 - (update p v x w).1| ≤ 2*δ at hn
      rw [update_self,update_of_ne hne.symm,abs_le] at hn
      change x.1 ∈ Icc _ _
      exact ⟨by linarith,by linarith⟩
    exact ((measure_mono sub).trans hw').trans le_add_self
  have h := (rough_joint_successor U hU root H (g p) h0 α p hv hw hpar ho htime hR hη hD hW ν μ hd
    (hm he) (by
      intro x hx t ht'
      have hh := hs (update p v x) hx t ht'
      rw [eq,eq] at hh
      exact hh) ht).2
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h hw'))
  intro x hx
  rcases hx with ⟨he',t,ht',hfar,hg',hgap⟩ | hnear
  · left
    refine ⟨he',t,ht',?_,?_,?_⟩
    · simpa using hfar
    · simpa only [update_self,update_of_ne hne.symm] using hg'
    · dsimp only at hgap
      rw [eq,eq] at hgap
      exact hgap
  · right
    change |(update p v x v).1 - (update p v x w).1| ≤ 2*δ at hnear
    rw [update_self,update_of_ne hne.symm] at hnear
    rw [abs_le] at hnear
    change x.1 ∈ Icc _ _
    exact ⟨by linarith,by linarith⟩
end CoulombR3.Section2
