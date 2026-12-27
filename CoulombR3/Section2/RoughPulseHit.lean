import CoulombR3.Section2.RoughPulseMeasurable

open Set SimpleGraph MeasureTheory Function
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 1500000 in
theorem rough_pulse_terminal {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure RoughPin) [IsFiniteMeasure ν]
    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)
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
    (d : ℝ) (hf : Measurable (uncurry force))
    (hOther : ∀ u, u ≠ v → u ≠ w → ∀ y, (g y).force u = g₀.force u)
    (hBase : ∀ u, Measurable (g₀.force u))
    {R₀ D p W H K : ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    {E : Set RoughPin} (hE : MeasurableSet E) (good : Set RoughPin)
    (hR : ∀ x ∈ good, R₀ ≤ ‖roughKick force d x‖)
    (S : RoughPin → Set R3) (I : RoughPin → Set ℝ) (hI : ∀ x, I x ⊆ Icc (-Tbar) T)
    (opp : V)
    (hOpp : ∀ t ∈ Icc (-Tbar) T, ‖((roughArrayForest U hU root g₀ h0 ∅ base).vertexAt
      B h0 (g₀.integrable opp) α opp t).2‖ ≤ W)
    (hForceV : ∀ y, (g y).force v = fun t => -force y t)
    (hForceW : ∀ y, (g y).force w = force y)
    (hFreeze : ∀ y ∈ E, ∀ j ∈ (treePath U hU root (treeParent U hU root v hv)).support,
      (g y).force j = g₀.force j)
    (hTime : ∀ r x, act (r,x) ∈ E → (act (r,x)).1 = (τ x : ℝ))
    (hT : 0 ≤ T) (gate : RoughPin → ℝ → ℝ)
    (hmGate : ∀ t ∈ Icc 0 T, Measurable fun y => gate y t)
    (hcGate : ∀ y, ContinuousOn (gate y) (Icc 0 T))
    (hEquiv : ∀ r x, act (r,x) ∈ E → ∀ t, force (act (r,x)) t = A r (force x t))
    (hCut : ∀ r x, act (r,x) ∈ E → j x = x.1+d ∧ j x ∈ Icc (-Tbar) T)
    (hdata : ∀ r x, act (r,x) ∈ E →
      x ∈ good ∧ A r (roughKick force d x) ∈ S x ∧
      let y := act (r,x)
      (∫ u in Icc (-Tbar) T, ‖force y u‖) ≤ K ∧
      (∫ u in {u ∈ Icc (-Tbar) T | H ≤ |u - τ x|}, ‖force y u‖) ≤ K*H ∧
      ‖y.2.1‖ ≤ p ∧
      ∀ t ∈ Icc 0 T, D ≤ |t-y.1| → gate y t ≤ 0 → t ∈ I x ∧
        ((j x = (τ x : ℝ) + H ∧ j x ≤ s x ∧ j x ≤ t) ∨
          (j x = (τ x : ℝ) - H ∧ (s x : ℝ) ≤ j x ∧ t ≤ j x))) :
    let target := fun (_ : RoughPin) (t : ℝ) =>
      ((roughArrayForest U hU root g₀ h0 ∅ base).vertexAt B h0 (g₀.integrable opp) α opp t).1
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
  intro target gap hit hz₀ launch F C L tol htol hSpeed
  have hpin (u : V) : Measurable (fun y : RoughPin => Function.update base w y u) := by
    by_cases hu : u = w
    · subst u
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne hu]
      exact measurable_const
  have hsub : Icc 0 T ⊆ Icc (-Tbar) T := Icc_subset_Icc_left h0.1
  have hg (u : V) : Measurable (fun p : RoughPin × ℝ => (g p.1).force u p.2) := by
    by_cases hv' : u = v
    · subst u
      simp only [hForceV]
      exact hf.neg
    by_cases hw' : u = w
    · subst u
      simp only [hForceW]
      exact hf
    simp only [hOther u hv' hw']
    exact (hBase u).comp measurable_snd
  have mt (t : ℝ) (_ : t ∈ Icc 0 T) : Measurable fun y => target y t := measurable_const
  have ct (y : RoughPin) : ContinuousOn (target y) (Icc 0 T) :=
    (((B.flow h0 (g₀.integrable opp)).continuousOn _).mono hsub).fst
  have hZ : ∀ x ∈ good, ∀ t ∈ I x, ∀ r ∈ I x, ‖target x t - target x r‖ ≤ W * |t-r| :=
    fun x _ t ht r hr => B.position_speed h0 (g₀.integrable opp)
      ((roughArrayForest U hU root g₀ h0 ∅ base).vertexPhase B h0 α opp) hOpp
      ⟨t,hI x ht⟩ ⟨r,hI x hr⟩
  have hphase := rough_pulse_phase_measurable U hU root g hg B h0 ∅ (Function.update base w)
    (fun _ => α) hpin (fun _ => measurable_const) w
  have hgap : (∀ t ∈ Icc 0 T, Measurable fun y => gap y t) ∧
      ∀ y, ContinuousOn (gap y) (Icc 0 T) := by
    constructor
    · intro t ht
      have hh := B.pulse_flow_measurable (g := fun y => (g y).force w) (hg w)
        (fun y => (g y).integrable w) measurable_const measurable_const
        (fun _ => h0) (fun _ => hsub ht) hphase
      exact (hh.fst.sub (mt t ht)).norm
    · intro y
      exact ((((B.flow h0 ((g y).integrable w)).continuousOn _).mono hsub).fst.sub (ct y)).norm
  refine rough_joint_hard_terminal rot ν (fun r => ⇑(A r)) act hact hinv hmul hiso hzero htrans Hf h0
    U hU root base α g g₀ hv hw hparent hOutside  s τ j q force hi hs hq
    (roughKick force d) (fun x => hOrbit _) hR₀ hp hH hK hW hE good hR S I hI  target hZ
    (fun y _ => hForceV y) (fun y _ => hForceW y) hFreeze  hTime hT gate hmGate hcGate (fun _ _ _ => rfl) hgap ?_ htol hSpeed
  intro r x he
  obtain ⟨hGood,hS,hMass,hTail,hx,hside⟩ := hdata r x he
  refine ⟨hGood,hS,hMass,hTail,hx,?_,hside⟩
  have ht : x.1 = (τ x : ℝ) := by simpa only [hRot] using hTime r x he
  obtain ⟨hj,hj'⟩ := hCut r x he
  have ha : x.1 ∈ Icc (-Tbar) T := ht.symm ▸ (τ x).property
  have hb : x.1+d ∈ Icc (-Tbar) T := hj ▸ hj'
  have hint := ((hi x).mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h := roughKick_rotate force d x (A r) hint (by simpa only [hRot] using hEquiv r x he)
  rw [← h,hRot,hj,← ht]
  rfl

set_option maxHeartbeats 1500000 in
theorem rough_pulse_successor {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure RoughPin) [IsFiniteMeasure ν]
    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)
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
    (d : ℝ) (hf : Measurable (uncurry force))
    (hOther : ∀ u, u ≠ v → u ≠ w → ∀ y, (g y).force u = g₀.force u)
    (hBase : ∀ u, Measurable (g₀.force u))
    {R₀ D p W H K : ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    {E : Set RoughPin} (hE : MeasurableSet E) (good : Set RoughPin)
    (hR : ∀ x ∈ good, R₀ ≤ ‖roughKick force d x‖)
    (S : RoughPin → Set R3) (I : RoughPin → Set ℝ) (hI : ∀ x, I x ⊆ Icc (-Tbar) T)
    (hRoute : ∀ x ∈ good, ∀ t ∈ I x, (m : ℝ) ∈ uIcc (τ x : ℝ) t ∨
      (|t-m| ≤ |(m : ℝ)-(τ x : ℝ)| / 2 ∧
        (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |(m : ℝ)-(τ x : ℝ)| / 4))
    (opp : V)
    (hOpp : ∀ t ∈ Icc (-Tbar) T, ‖((roughArrayForest U hU root g₀ h0 ∅ base).vertexAt
      B h0 (g₀.integrable opp) α opp t).2‖ ≤ W)
    (hForceV : ∀ y, (g y).force v = fun t => -force y t)
    (hForceW : ∀ y, (g y).force w = force y)
    (hFreeze : ∀ y ∈ E, ∀ j ∈ (treePath U hU root (treeParent U hU root v hv)).support,
      (g y).force j = g₀.force j)
    (hForceZ : ∀ y ∈ E, (g y).force z = g₀.force z)
    (hTime : ∀ r x, act (r,x) ∈ E → (act (r,x)).1 = (τ x : ℝ))
    (hT : 0 ≤ T) (gate : RoughPin → ℝ → ℝ)
    (hmGate : ∀ t ∈ Icc 0 T, Measurable fun y => gate y t)
    (hcGate : ∀ y, ContinuousOn (gate y) (Icc 0 T))
    (hEquiv : ∀ r x, act (r,x) ∈ E → ∀ t, force (act (r,x)) t = A r (force x t))
    (hCut : ∀ r x, act (r,x) ∈ E → j x = x.1+d ∧ j x ∈ Icc (-Tbar) T)
    (hdata : ∀ r x, act (r,x) ∈ E →
      x ∈ good ∧ A r (roughKick force d x) ∈ S x ∧
      let y := act (r,x)
      (∫ u in Icc (-Tbar) T, ‖force y u‖) ≤ K ∧
      (∫ u in {u ∈ Icc (-Tbar) T | H ≤ |u - τ x|}, ‖force y u‖) ≤ K*H ∧
      ‖y.2.1‖ ≤ p ∧
      ∀ t ∈ Icc 0 T, D ≤ |t-y.1| → gate y t ≤ 0 → t ∈ I x ∧
        ((j x = (τ x : ℝ) + H ∧ j x ≤ s x ∧ j x ≤ m) ∨
          (j x = (τ x : ℝ) - H ∧ (s x : ℝ) ≤ j x ∧ (m : ℝ) ≤ j x))) :
    let target := fun (_ : RoughPin) (t : ℝ) =>
      ((roughArrayForest U hU root g₀ h0 ∅ base).vertexAt B h0 (g₀.integrable opp) α opp t).1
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
  intro target gap hit hz₀ launch F C L tol htol hSpeed
  have hpin (u : V) : Measurable (fun y : RoughPin => Function.update base w y u) := by
    by_cases hu : u = w
    · subst u
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne hu]
      exact measurable_const
  have hsub : Icc 0 T ⊆ Icc (-Tbar) T := Icc_subset_Icc_left h0.1
  have hg (u : V) : Measurable (fun p : RoughPin × ℝ => (g p.1).force u p.2) := by
    by_cases hv' : u = v
    · subst u
      simp only [hForceV]
      exact hf.neg
    by_cases hw' : u = w
    · subst u
      simp only [hForceW]
      exact hf
    simp only [hOther u hv' hw']
    exact (hBase u).comp measurable_snd
  have mt (t : ℝ) (_ : t ∈ Icc 0 T) : Measurable fun y => target y t := measurable_const
  have ct (y : RoughPin) : ContinuousOn (target y) (Icc 0 T) :=
    (((B.flow h0 (g₀.integrable opp)).continuousOn _).mono hsub).fst
  have hZ : ∀ x ∈ good, ∀ t ∈ I x, ∀ r ∈ I x, ‖target x t - target x r‖ ≤ W * |t-r| :=
    fun x _ t ht r hr => B.position_speed h0 (g₀.integrable opp)
      ((roughArrayForest U hU root g₀ h0 ∅ base).vertexPhase B h0 α opp) hOpp
      ⟨t,hI x ht⟩ ⟨r,hI x hr⟩
  have hphase := rough_pulse_phase_measurable U hU root g hg B h0 ∅ (Function.update base w)
    (fun _ => α) hpin (fun _ => measurable_const) z
  have hgap : (∀ t ∈ Icc 0 T, Measurable fun y => gap y t) ∧
      ∀ y, ContinuousOn (gap y) (Icc 0 T) := by
    constructor
    · intro t ht
      have hh := B.pulse_flow_measurable (g := fun y => (g y).force z) (hg z)
        (fun y => (g y).integrable z) measurable_const measurable_const
        (fun _ => h0) (fun _ => hsub ht) hphase
      exact (hh.fst.sub (mt t ht)).norm
    · intro y
      exact ((((B.flow h0 ((g y).integrable z)).continuousOn _).mono hsub).fst.sub (ct y)).norm
  refine rough_joint_hard_successor rot ν (fun r => ⇑(A r)) act hact hinv hmul hiso hzero htrans Hf h0
    U hU root base α g g₀ hv hw hparent hOutside hz hnext m hm s τ j q force hi hs hq
    (roughKick force d) (fun x => hOrbit _) hR₀ hp hH hK hW hE good hR S I hI hRoute target hZ
    (fun y _ => hForceV y) (fun y _ => hForceW y) hFreeze hForceZ hTime hT gate hmGate hcGate (fun _ _ _ => rfl) hgap ?_ htol hSpeed
  intro r x he
  obtain ⟨hGood,hS,hMass,hTail,hx,hside⟩ := hdata r x he
  refine ⟨hGood,hS,hMass,hTail,hx,?_,hside⟩
  have ht : x.1 = (τ x : ℝ) := by simpa only [hRot] using hTime r x he
  obtain ⟨hj,hj'⟩ := hCut r x he
  have ha : x.1 ∈ Icc (-Tbar) T := ht.symm ▸ (τ x).property
  have hb : x.1+d ∈ Icc (-Tbar) T := hj ▸ hj'
  have hint := ((hi x).mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h := roughKick_rotate force d x (A r) hint (by simpa only [hRot] using hEquiv r x he)
  rw [← h,hRot,hj,← ht]
  rfl

end CoulombR3.Section2
