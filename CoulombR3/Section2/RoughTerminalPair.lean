import CoulombR3.Section2.RoughIncidentIntegral
open Set SimpleGraph MeasureTheory Function
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
variable {V : Type*} [Fintype V] [DecidableEq V]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {B : RoughSpatialField} {a T : ℝ} (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (h0 : 0 ∈ Icc (-a) T) (α : V → PhasePoint)

noncomputable def roughEndTest (B : RoughSpatialField) (E : Set (V → RoughPin))
    (v w : V) (δ η : ℝ) :=
  let X := roughOrbit U hU root B g h0 α
  roughJointHit E T δ η (fun p => (p v).1)
    (fun p t => ‖(X p v t).1 - (X p w t).1‖) (fun _ _ => 0) ∪
  {p : V → RoughPin | |(p v).1 - (p w).1| ≤ 2*δ}

set_option maxHeartbeats 1200000 in
theorem roughEndTest_bound (H : RoughShortField B a T)
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    {v w : V} (hv : 0 < U.dist root v) (hne : v ≠ w)
    (ho : v ∉ (treePath U hU root w).support)
    (hfix : ∀ p x, g (update p v x) = g p)
    {δ η W R : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hD : η ≤ δ) (hW : 0 ≤ W)
    (hR : 0 < R) {E : Set (V → RoughPin)} (he : MeasurableSet E)
    (hs : ∀ p ∈ E, ∀ t ∈ Icc (-a) T,
      ‖(roughOrbit U hU root B g h0 α p v t).2‖ ≤ W ∧
      ‖(roughOrbit U hU root B g h0 α p w t).2‖ ≤ W)
    (ν : Measure RoughPin) (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hd : ν ≤ A • (((volume : Measure ℝ).restrict (Icc (-a) T)).prod
      (μ.prod (roughPinVelocityLaw R)))) :
    let F := roughEndTest U hU root g h0 α B E v w δ η
    MeasurableSet F ∧ ∀ p, ν {x | update p v x ∈ F} ≤
      A * ENNReal.ofReal (T+a) *
        ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(14/15))^2 * (η/δ)) +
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
        (fun t h => ((hm v t (sub h)).fst.sub (hm w t (sub h)).fst).norm)
        (fun _ _ => measurable_const) (fun p => ((hc p v).fst.sub (hc p w).fst).norm)
        (fun _ => continuousOn_const)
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
  have h := (rough_joint_terminal U hU root H (g p) h0 α p hv ho hR hη hD hW ν μ hd
    (hm he) (by
      intro x hx t ht'
      have hh := hs (update p v x) hx t ht'
      rw [eq,eq] at hh
      exact hh) ht).2
  have hd' : ν ≤ A • volume.prod (μ.prod (roughPinVelocityLaw R)) :=
    hd.trans (by
      intro s
      exact mul_le_mul' le_rfl (Measure.le_iff'.mp
        (Measure.prod_mono (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc (-a) T))
          (le_refl (μ.prod (roughPinVelocityLaw R)))) s))
  have hw := roughPin_time_window (a := (p w).1-2*δ) (b := (p w).1+2*δ) hR hd'
  rw [show (p w).1+2*δ-((p w).1-2*δ) = 4*δ by ring] at hw
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h hw))
  intro x hx
  rcases hx with ⟨he',t,ht',hfar,hg',hgap⟩ | hnear
  · left
    refine ⟨he',t,ht',?_,le_rfl,?_⟩
    · simpa using hfar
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
