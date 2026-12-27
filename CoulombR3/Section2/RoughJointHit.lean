import CoulombR3.Section2.RoughShortExclusion
import CoulombR3.Section2.RoughShortHardActual

open Set SimpleGraph MeasureTheory
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The launch gap, branch restrictions and endpoint proximity share one time. -/
def roughJointHit {Ω : Type*} (E : Set Ω) (T D η : ℝ) (launch : Ω → ℝ)
    (gap gate : Ω → ℝ → ℝ) : Set Ω :=
  {p | p ∈ E ∧ ∃ t ∈ Icc 0 T, D ≤ |t - launch p| ∧ gate p t ≤ 0 ∧ gap p t ≤ η}

theorem roughJointHit_measurable {Ω : Type*} [MeasurableSpace Ω]
    {E : Set Ω} {T D η : ℝ} {launch : Ω → ℝ} {gap gate : Ω → ℝ → ℝ}
    (hE : MeasurableSet E) (hT : 0 ≤ T) (hl : Measurable launch)
    (hg : ∀ t ∈ Icc 0 T, Measurable fun p => gap p t)
    (hr : ∀ t ∈ Icc 0 T, Measurable fun p => gate p t)
    (cg : ∀ p, ContinuousOn (gap p) (Icc 0 T))
    (cr : ∀ p, ContinuousOn (gate p) (Icc 0 T)) :
    MeasurableSet (roughJointHit E T D η launch gap gate) := by
  let d (p : Ω) (t : Icc 0 T) :=
    max 0 (max (D - |(t : ℝ) - launch p|) (max (gate p t) (gap p t - η)))
  have hm (t : Icc 0 T) : Measurable (fun p => d p t) :=
    measurable_const.max ((measurable_const.sub (measurable_const.sub hl).abs).max
      ((hr t t.property).max ((hg t t.property).sub measurable_const)))
  have hc (p : Ω) : Continuous (d p) :=
    continuous_const.max ((continuous_const.sub (continuous_subtypeVal.sub continuous_const).abs).max
      ((continuousOn_iff_continuous_domRestrict.mp (cr p)).max
        ((continuousOn_iff_continuous_domRestrict.mp (cg p)).sub continuous_const)))
  have he : roughJointHit E T D η launch gap gate =
      E ∩ {p | ∃ t : Icc 0 T, d p t ≤ 0} := by
    ext p
    simp only [roughJointHit,mem_ofPred_eq,mem_inter_iff,d,max_le_iff,le_refl,true_and,
      sub_nonpos,Subtype.exists,exists_prop]
  rw [he]
  exact hE.inter (rough_closeEncounter_measurable hT le_rfl d hm hc (fun _ _ => le_max_left _ _))

theorem rough_joint_gap {V : Type*} [Fintype V] [DecidableEq V]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {Tbar T : ℝ} (g : RoughVertexForces V (-Tbar) T) (B : RoughSpatialField)
    (h0 : 0 ∈ Icc (-Tbar) T) (α : V → PhasePoint) (base : V → RoughPin) (v x y : V) :
    let X := fun (pin : RoughPin) (w : V) (t : ℝ) =>
      ((roughArrayForest U hU root g h0 ∅ (Function.update base v pin)).vertexAt B h0
        (g.integrable w) α w t).1
    (∀ t ∈ Icc 0 T, Measurable fun pin => ‖X pin x t - X pin y t‖) ∧
    ∀ pin, ContinuousOn (fun t => ‖X pin x t - X pin y t‖) (Icc 0 T) := by
  intro X
  have hsub : Icc 0 T ⊆ Icc (-Tbar) T := Icc_subset_Icc_left h0.1
  have hp (w : V) : Measurable (fun pin : RoughPin => Function.update base v pin w) := by
    by_cases hw : w = v
    · subst w
      simp only [Function.update_self]; exact measurable_id
    · simp only [Function.update_of_ne hw]
      exact measurable_const
  constructor
  · intro t ht
    have hm (w : V) : Measurable (fun pin => X pin w t) :=
      ((B.flow_measurable h0 (hsub ht) (g.integrable w)).comp
        (roughArrayForest_phase_measurable U hU root g B h0 ∅ (Function.update base v)
          (fun _ => α) hp (fun _ => measurable_const) w)).fst
    exact ((hm x).sub (hm y)).norm
  · intro pin
    have hc (w : V) : ContinuousOn (X pin w) (Icc 0 T) :=
      (((B.flow h0 (g.integrable w)).continuousOn _).mono hsub).fst
    exact ((hc x).sub (hc y)).norm

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1200000 in
theorem rough_joint_terminal (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T)
    (g : RoughVertexForces V (-Tbar) T)
    (h0 : 0 ∈ Icc (-Tbar) T) (α : V → PhasePoint)
    (base : V → RoughPin) {v w : V} (hv : 0 < U.dist root v)
    (hopp : v ∉ (treePath U hU root w).support)
    {R η D W : ℝ} (hR : 0 < R) (hη : 0 < η) (hηD : η ≤ D) (hW : 0 ≤ W)
    (ν : Measure RoughPin) (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hν : ν ≤ A • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      (μ.prod (roughPinVelocityLaw R)))) {E : Set RoughPin} (hE : MeasurableSet E)
    (hspeed : ∀ pin ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      ‖(F.vertexAt B h0 (g.integrable v) α v t).2‖ ≤ W ∧
      ‖(F.vertexAt B h0 (g.integrable w) α w t).2‖ ≤ W)
    (hT : 0 ≤ T) :
    let X := fun (pin : RoughPin) (x : V) (t : ℝ) =>
        ((roughArrayForest U hU root g h0 ∅ (Function.update base v pin)).vertexAt B h0
          (g.integrable x) α x t).1
    let gap := fun pin t => ‖X pin v t - X pin w t‖
    let gate := fun (pin : RoughPin) (t : ℝ) => (0 : ℝ)
    let hit := roughJointHit E T D η Prod.fst gap gate
    MeasurableSet hit ∧ ν hit ≤ A * ENNReal.ofReal (T+Tbar) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(14/15))^2 * (η/D)) := by
  intro X gap gate hit
  have hgap := rough_joint_gap U hU root g B h0 α base v v w
  have hmeas : MeasurableSet hit := roughJointHit_measurable (gap := gap) (gate := gate) (D := D) (η := η) hE hT measurable_fst
    hgap.1 (by intro t _; unfold gate; fun_prop) hgap.2
    (by intro pin; apply Continuous.continuousOn; unfold gate; fun_prop)
  refine ⟨hmeas,rough_terminal_original_pin_bound U hU root H g h0 α base hv hopp
    hR hη hηD hW ν μ hν hmeas (fun pin hp => hspeed pin hp.1) ?_⟩
  rintro pin ⟨hp,t,ht,hd,hr,hg⟩
  exact ⟨t,ht,hd,hg⟩

set_option maxHeartbeats 1200000 in
theorem rough_joint_successor (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) (g : RoughVertexForces V (-Tbar) T)
    (h0 : 0 ∈ Icc (-Tbar) T) (α : V → PhasePoint)
    (base : V → RoughPin) {v w z : V}
    (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (hopp : v ∉ (treePath U hU root z).support)
    (hm : (base w).1 ∈ Icc (-Tbar) T)
    {R η D W : ℝ} (hR : 0 < R) (hη : 0 < η) (hηD : η ≤ D) (hW : 0 ≤ W)
    (ν : Measure RoughPin) (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hν : ν ≤ A • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      (μ.prod (roughPinVelocityLaw R)))) {E : Set RoughPin} (hE : MeasurableSet E)
    (hspeed : ∀ pin ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      ‖(F.vertexAt B h0 (g.integrable w) α w t).2‖ ≤ W ∧
      ‖(F.vertexAt B h0 (g.integrable z) α z t).2‖ ≤ W)
    (hT : 0 ≤ T) :
    let X := fun (pin : RoughPin) (x : V) (t : ℝ) =>
        ((roughArrayForest U hU root g h0 ∅ (Function.update base v pin)).vertexAt B h0
          (g.integrable x) α x t).1
    let gap := fun pin t => ‖X pin w t - X pin z t‖
    let gate := fun (pin : RoughPin) (t : ℝ) => (max (|t-(base w).1| - |(base w).1-pin.1|/2)
        ((Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-(base w).1| - |(base w).1-pin.1|/4) : ℝ)
    let hit := roughJointHit E T D η Prod.fst gap gate
    MeasurableSet hit ∧ ν hit ≤ A * ENNReal.ofReal (T+Tbar) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(1/3))^2 * (η/D)) := by
  intro X gap gate hit
  have hgap := rough_joint_gap U hU root g B h0 α base v w z
  have hmeas : MeasurableSet hit := roughJointHit_measurable (gap := gap) (gate := gate) (D := D) (η := η) hE hT measurable_fst
    hgap.1 (by intro t _; unfold gate; fun_prop) hgap.2
    (by intro pin; apply Continuous.continuousOn; unfold gate; fun_prop)
  refine ⟨hmeas,rough_successor_original_pin_bound U hU root H g h0 α base hv hw hparent hopp hm
    hR hη hηD hW ν μ hν hmeas (fun pin hp => hspeed pin hp.1) ?_⟩
  rintro pin ⟨hp,t,ht,hd,hr,hg⟩
  simp only [gate,max_le_iff,sub_nonpos] at hr
  exact ⟨t,ht,Or.inr hr,hd,hg⟩

set_option maxHeartbeats 1200000 in
theorem rough_joint_predecessor (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) (g : RoughVertexForces V (-Tbar) T)
    (h0 : 0 ∈ Icc (-Tbar) T) (α : V → PhasePoint)
    (base : V → RoughPin) {v w y z : V}
    (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hy : 0 < U.dist root y)
    (hparent : treeParent U hU root w hw = v)
    (hparent' : treeParent U hU root y hy = w)
    (hopp : v ∉ (treePath U hU root z).support)
    (he : (base w).1 ∈ Icc (-Tbar) T) (hm : (base y).1 ∈ Icc (-Tbar) T)
    {R η D W : ℝ} (hR : 0 < R) (hη : 0 < η) (hηD : η ≤ D) (hW : 0 ≤ W)
    (ν : Measure RoughPin) (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hν : ν ≤ A • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      (μ.prod (roughPinVelocityLaw R)))) {E : Set RoughPin} (hE : MeasurableSet E)
    (hspeed : ∀ pin ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      ‖(F.vertexAt B h0 (g.integrable y) α y t).2‖ ≤ W ∧
      ‖(F.vertexAt B h0 (g.integrable z) α z t).2‖ ≤ W)
    (hmono : ∀ pin ∈ E, (base w).1 ∈ uIcc pin.1 (base y).1)
    (hT : 0 ≤ T) :
    let X := fun (pin : RoughPin) (x : V) (t : ℝ) =>
        ((roughArrayForest U hU root g h0 ∅ (Function.update base v pin)).vertexAt B h0
          (g.integrable x) α x t).1
    let gap := fun pin t => ‖X pin y t - X pin z t‖
    let gate := fun (pin : RoughPin) (t : ℝ) => (max (|t-(base y).1| - |(base y).1-pin.1|/2)
        ((Real.exp (max 1 B.lip * (T - (-Tbar))))^3 * |t-(base y).1| - |(base y).1-pin.1|/4) : ℝ)
    let hit := roughJointHit E T D η Prod.fst gap gate
    MeasurableSet hit ∧ ν hit ≤ A * ENNReal.ofReal (T+Tbar) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(1/3))^2 * (η/D)) := by
  intro X gap gate hit
  have hgap := rough_joint_gap U hU root g B h0 α base v y z
  have hmeas : MeasurableSet hit := roughJointHit_measurable (gap := gap) (gate := gate) (D := D) (η := η) hE hT measurable_fst
    hgap.1 (by intro t _; unfold gate; fun_prop) hgap.2
    (by intro pin; apply Continuous.continuousOn; unfold gate; fun_prop)
  refine ⟨hmeas,rough_predecessor_original_pin_bound U hU root H g h0 α base hv hw hy hparent hparent' hopp he hm
    hR hη hηD hW ν μ hν hmeas (fun pin hp => hspeed pin hp.1) ?_⟩
  rintro pin ⟨hp,t,ht,hd,hr,hg⟩
  simp only [gate,max_le_iff,sub_nonpos] at hr
  exact ⟨hmono pin hp,t,ht,hr,hd,hg⟩

set_option maxHeartbeats 2200000 in
theorem rough_joint_hard_terminal {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure RoughPin) [IsFiniteMeasure ν]
    (A : G → R3 → R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) ν ν)
    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {V : Type*} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (base : V → RoughPin) (α : V → PhasePoint)
    (g : RoughPin → RoughVertexForces V (-Tbar) T) (g₀ : RoughVertexForces V (-Tbar) T)
    {v w : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (hOutside : w ∉ (treePath U hU root (treeParent U hU root v hv)).support)
    (s τ : RoughPin → Icc (-Tbar) T) (j : RoughPin → ℝ) (q : RoughPin → PhasePoint)
    (force : RoughPin → ℝ → R3) (hi : ∀ pin, IntegrableOn (force pin) (Icc (-Tbar) T))
    (hs : ∀ x, (s x : ℝ) = (base v).1)
    (hq : ∀ x, q x =
      let j := treeParent U hU root v hv
      (roughArrayForest U hU root g₀ h0 ∅ base).vertexAt B h0 (g₀.integrable j) α j
        (base v).1 + (base v).2)
    (kick : RoughPin → R3) (hOrb : ∀ x, Measurable (fun g => A g (kick x)))
    {R₀ D p W H K : ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    {E : Set RoughPin} (hE : MeasurableSet E) (good : Set RoughPin)
    (hR : ∀ x ∈ good, R₀ ≤ ‖kick x‖)
    (S : RoughPin → Set R3) (I : RoughPin → Set ℝ) (hI : ∀ x, I x ⊆ Icc (-Tbar) T)
    (target : RoughPin → ℝ → R3) (hZ : ∀ x ∈ good, ∀ t ∈ I x, ∀ r ∈ I x,
      ‖target x t - target x r‖ ≤ W * |t-r|)
    (hForceV : ∀ y ∈ E, (g y).force v = fun t => -force y t)
    (hForceW : ∀ y ∈ E, (g y).force w = force y)
    (hFreeze : ∀ y ∈ E, ∀ j ∈ (treePath U hU root (treeParent U hU root v hv)).support,
      (g y).force j = g₀.force j)
    (hTime : ∀ r x, act (r,x) ∈ E → (act (r,x)).1 = (τ x : ℝ))
    (hT : 0 ≤ T) (gate : RoughPin → ℝ → ℝ)
    (hmGate : ∀ t ∈ Icc 0 T, Measurable fun y => gate y t)
    (hcGate : ∀ y, ContinuousOn (gate y) (Icc 0 T))
    (hTarget : ∀ r x, act (r,x) ∈ E → target (act (r,x)) = target x)
    (hGap : let gap := fun (y : RoughPin) (t : ℝ) => ‖((roughArrayForest U hU root (g y) h0 ∅ (Function.update base w y)).vertexAt B h0
          ((g y).integrable w) α w t).1 - target y t‖
      (∀ t ∈ Icc 0 T, Measurable fun y => gap y t) ∧
      ∀ y, ContinuousOn (gap y) (Icc 0 T))
    (hdata : ∀ r x, act (r,x) ∈ E →
      x ∈ good ∧ A r (kick x) ∈ S x ∧
      let y := act (r,x)
      (∫ u in Icc (-Tbar) T, ‖force y u‖) ≤ K ∧
      (∫ u in {u ∈ Icc (-Tbar) T | H ≤ |u - τ x|}, ‖force y u‖) ≤ K*H ∧
      ‖y.2.1‖ ≤ p ∧
      A r (kick x) = y.2.2 + (2 : ℝ) • ∫ r in (τ x : ℝ)..j x, force y r ∧
      ∀ t ∈ Icc 0 T, D ≤ |t-y.1| → gate y t ≤ 0 → t ∈ I x ∧
        ((j x = (τ x : ℝ) + H ∧ j x ≤ s x ∧ j x ≤ t) ∨
          (j x = (τ x : ℝ) - H ∧ (s x : ℝ) ≤ j x ∧ t ≤ j x))) :
    let gap := fun (y : RoughPin) (t : ℝ) => ‖((roughArrayForest U hU root (g y) h0 ∅ (Function.update base w y)).vertexAt B h0
          ((g y).integrable w) α w t).1 - target y t‖
    let hit := roughJointHit E T D p Prod.fst gap gate
    let hz : IntegrableOn (0 : ℝ → R3) (Icc (-Tbar) T) := integrableOn_zero
    let launch (x : RoughPin) := (B.flow (s x).property hz).atPhase (q x) (τ x)
    let F (x : RoughPin) (u : R3) := (B.flow (τ x).property hz).atPhase
      ((launch x).1,(launch x).2+u)
    let C := T - (-Tbar)
    let L := Real.exp (C * (1 + B.lip))
    let η := p + (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    η ≤ D →
    (∀ x ∈ good, ∀ u ∈ S x, ∀ t ∈ Icc (-Tbar) T, ‖(F x u t).2‖ ≤ W) →
    MeasurableSet hit ∧ ν hit ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(14/15))^2 * (η/D)) * ν univ := by
  intro gap hit hz₀ launch F C L tol htol hSpeed
  have hmHit : MeasurableSet hit := roughJointHit_measurable (gap := gap) (gate := gate)
    (D := D) (η := p) hE hT measurable_fst hGap.1 hmGate hGap.2 hcGate
  refine ⟨hmHit,rough_hard_terminal_actual_fiber rot ν A act hact hinv hmul hiso hzero htrans Hf h0
    U hU root base α g g₀ hv hw hparent hOutside s τ j q force hi hs hq kick hOrb
    hR₀ hp hH hK hW hmHit good hR S I hI target hZ
    (fun y h => hForceV y h.1) (fun y h => hForceW y h.1) (fun y h => hFreeze y h.1)
    (fun r x h => hTime r x h.1) ?_ htol hSpeed⟩
  rintro r x ⟨he,t,ht,hd,hr,hg⟩
  obtain ⟨hgood,hS,hMass,hTail,hx,hkick,hbranch⟩ := hdata r x he
  obtain ⟨ht',hside⟩ := hbranch t ht hd hr
  rw [hTime r x he] at hd
  refine ⟨hgood,hS,hMass,hTail,hx,hkick,t,ht',hd,hside,?_⟩
  unfold gap at hg
  rw [hTarget r x he] at hg
  exact hg

set_option maxHeartbeats 2200000 in
theorem rough_joint_hard_successor {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure RoughPin) [IsFiniteMeasure ν]
    (A : G → R3 → R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) ν ν)
    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {V : Type*} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (base : V → RoughPin) (α : V → PhasePoint)
    (g : RoughPin → RoughVertexForces V (-Tbar) T) (g₀ : RoughVertexForces V (-Tbar) T)
    {v w : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (hOutside : w ∉ (treePath U hU root (treeParent U hU root v hv)).support)
    {z : V} (hz : 0 < U.dist root z) (hnext : treeParent U hU root z hz = w)
    (m : Icc (-Tbar) T) (hm : (m : ℝ) = (base z).1)
    (s τ : RoughPin → Icc (-Tbar) T) (j : RoughPin → ℝ) (q : RoughPin → PhasePoint)
    (force : RoughPin → ℝ → R3) (hi : ∀ pin, IntegrableOn (force pin) (Icc (-Tbar) T))
    (hs : ∀ x, (s x : ℝ) = (base v).1)
    (hq : ∀ x, q x =
      let j := treeParent U hU root v hv
      (roughArrayForest U hU root g₀ h0 ∅ base).vertexAt B h0 (g₀.integrable j) α j
        (base v).1 + (base v).2)
    (kick : RoughPin → R3) (hOrb : ∀ x, Measurable (fun g => A g (kick x)))
    {R₀ D p W H K : ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    {E : Set RoughPin} (hE : MeasurableSet E) (good : Set RoughPin)
    (hR : ∀ x ∈ good, R₀ ≤ ‖kick x‖)
    (S : RoughPin → Set R3) (I : RoughPin → Set ℝ) (hI : ∀ x, I x ⊆ Icc (-Tbar) T)
    (hRoute : ∀ x ∈ good, ∀ t ∈ I x, (m : ℝ) ∈ uIcc (τ x : ℝ) t ∨
      (|t-m| ≤ |(m : ℝ)-(τ x : ℝ)| / 2 ∧
        (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |(m : ℝ)-(τ x : ℝ)| / 4))
    (target : RoughPin → ℝ → R3) (hZ : ∀ x ∈ good, ∀ t ∈ I x, ∀ r ∈ I x,
      ‖target x t - target x r‖ ≤ W * |t-r|)
    (hForceV : ∀ y ∈ E, (g y).force v = fun t => -force y t)
    (hForceW : ∀ y ∈ E, (g y).force w = force y)
    (hFreeze : ∀ y ∈ E, ∀ j ∈ (treePath U hU root (treeParent U hU root v hv)).support,
      (g y).force j = g₀.force j)
    (hForceZ : ∀ y ∈ E, (g y).force z = g₀.force z)
    (hTime : ∀ r x, act (r,x) ∈ E → (act (r,x)).1 = (τ x : ℝ))
    (hT : 0 ≤ T) (gate : RoughPin → ℝ → ℝ)
    (hmGate : ∀ t ∈ Icc 0 T, Measurable fun y => gate y t)
    (hcGate : ∀ y, ContinuousOn (gate y) (Icc 0 T))
    (hTarget : ∀ r x, act (r,x) ∈ E → target (act (r,x)) = target x)
    (hGap : let gap := fun (y : RoughPin) (t : ℝ) => ‖((roughArrayForest U hU root (g y) h0 ∅ (Function.update base w y)).vertexAt B h0
          ((g y).integrable z) α z t).1 - target y t‖
      (∀ t ∈ Icc 0 T, Measurable fun y => gap y t) ∧
      ∀ y, ContinuousOn (gap y) (Icc 0 T))
    (hdata : ∀ r x, act (r,x) ∈ E →
      x ∈ good ∧ A r (kick x) ∈ S x ∧
      let y := act (r,x)
      (∫ u in Icc (-Tbar) T, ‖force y u‖) ≤ K ∧
      (∫ u in {u ∈ Icc (-Tbar) T | H ≤ |u - τ x|}, ‖force y u‖) ≤ K*H ∧
      ‖y.2.1‖ ≤ p ∧
      A r (kick x) = y.2.2 + (2 : ℝ) • ∫ r in (τ x : ℝ)..j x, force y r ∧
      ∀ t ∈ Icc 0 T, D ≤ |t-y.1| → gate y t ≤ 0 → t ∈ I x ∧
        ((j x = (τ x : ℝ) + H ∧ j x ≤ s x ∧ j x ≤ m) ∨
          (j x = (τ x : ℝ) - H ∧ (s x : ℝ) ≤ j x ∧ (m : ℝ) ≤ j x))) :
    let gap := fun (y : RoughPin) (t : ℝ) => ‖((roughArrayForest U hU root (g y) h0 ∅ (Function.update base w y)).vertexAt B h0
          ((g y).integrable z) α z t).1 - target y t‖
    let hit := roughJointHit E T D p Prod.fst gap gate
    let hz : IntegrableOn (0 : ℝ → R3) (Icc (-Tbar) T) := integrableOn_zero
    let launch (x : RoughPin) := (B.flow (s x).property hz).atPhase (q x) (τ x)
    let F (x : RoughPin) (u : R3) :=
      (B.flow m.property (g₀.integrable z)).atPhase
        ((B.flow (τ x).property hz).atPhase ((launch x).1,(launch x).2+u) m + (base z).2)
    let C := T - (-Tbar)
    let L := Real.exp (C * (1 + B.lip))
    let η := p + Real.exp (max 1 B.lip * C) * (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    η ≤ D →
    (∀ x ∈ good, ∀ u ∈ S x, ∀ t ∈ Icc (-Tbar) T, ‖(F x u t).2‖ ≤ W) →
    MeasurableSet hit ∧ ν hit ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(1/3))^2 * (η/D)) * ν univ := by
  intro gap hit hz₀ launch F C L tol htol hSpeed
  have hmHit : MeasurableSet hit := roughJointHit_measurable (gap := gap) (gate := gate)
    (D := D) (η := p) hE hT measurable_fst hGap.1 hmGate hGap.2 hcGate
  refine ⟨hmHit,rough_hard_successor_actual_fiber rot ν A act hact hinv hmul hiso hzero htrans Hf h0
    U hU root base α g g₀ hv hw hparent hOutside hz hnext m hm s τ j q force hi hs hq kick hOrb
    hR₀ hp hH hK hW hmHit good hR S I hI hRoute target hZ
    (fun y h => hForceV y h.1) (fun y h => hForceW y h.1) (fun y h => hFreeze y h.1)
    (fun y h => hForceZ y h.1) (fun r x h => hTime r x h.1) ?_ htol hSpeed⟩
  rintro r x ⟨he,t,ht,hd,hr,hg⟩
  obtain ⟨hgood,hS,hMass,hTail,hx,hkick,hbranch⟩ := hdata r x he
  obtain ⟨ht',hside⟩ := hbranch t ht hd hr
  rw [hTime r x he] at hd
  refine ⟨hgood,hS,hMass,hTail,hx,hkick,t,ht',hd,hside,?_⟩
  unfold gap at hg
  rw [hTarget r x he] at hg
  exact hg

end CoulombR3.Section2
