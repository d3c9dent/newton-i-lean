import CoulombR3.Section2.RoughKickSpeed

open Set SimpleGraph MeasureTheory Function
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 2400000 in
theorem rough_kick_terminal {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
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
    {E : Set RoughPin} (hE : MeasurableSet E)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : H ≤ δ) (hd : d = H ∨ d = -H)
    (Q : RoughPin → ℝ)
    (hpin : ∀ y ∈ E, y.1 ∈ Icc δ (T-δ) ∧ δ ≤ Q y ∧ Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖force y t‖) ≤ K * Q y ∧
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖force y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick force d y‖)
    (hscale : R₀ ≤ δ / K)
    (hqv : ∀ x, ‖(q x).2‖ + 3 * (B.bound * (T - (-Tbar))) + 2*K ≤ W)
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
    (hside : ∀ y ∈ E, ∀ t ∈ Icc 0 T, D ≤ |t-y.1| → gate y t ≤ 0 →
      ((d = H ∧ y.1+d ≤ (base v).1 ∧ y.1+d ≤ t) ∨
        (d = -H ∧ (base v).1 ≤ y.1+d ∧ t ≤ y.1+d))) :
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
    MeasurableSet hit ∧ ν hit ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(14/15))^2 * (η/D)) * ν univ := by
  intro target gap hit hz₀ launch F C L tol htol
  let good := {x | ∃ r, act (r,x) ∈ E}
  let S := fun (_ : RoughPin) => Metric.closedBall (0:R3) (2*K)
  let I := fun (x : RoughPin) => {t | t ∈ Icc 0 T}
  have hI : ∀ x, I x ⊆ Icc (-Tbar) T :=
    fun _ _ ht => Icc_subset_Icc_left h0.1 ht
  have cut (r x) (he : act (r,x) ∈ E) : x.1+d ∈ Icc (-Tbar) T := by
    have ht := (hpin _ he).1
    rw [hRot] at ht
    change δ ≤ x.1 ∧ x.1 ≤ T-δ at ht
    rcases hd with h|h <;> constructor <;> linarith [h0.1]
  have eq (r x) (he : act (r,x) ∈ E) :
      roughKick force d (act (r,x)) = A r (roughKick force d x) := by
    have ht : x.1 = (τ x : ℝ) := by simpa only [hRot] using hTime r x he
    have hx : x.1 ∈ Icc (-Tbar) T := ht.symm ▸ (τ x).property
    rw [hRot]
    exact roughKick_rotate force d x (A r)
      ((hi x).mono_set (uIcc_subset_Icc hx (cut r x he))).intervalIntegrable
      (by simpa only [hRot] using hEquiv r x he)
  have hr : ∀ x ∈ good, R₀ ≤ ‖roughKick force d x‖ := by
    rintro x ⟨r,he⟩
    obtain ⟨_,hq',_,_,_,_,hk⟩ := hpin _ he
    rw [eq r x he,← dist_zero_right,← hzero r,(hiso r).dist_eq,dist_zero_right] at hk
    exact hscale.trans ((div_le_div_of_nonneg_right hq' hK).trans hk)
  have speed : ∀ x ∈ good, ∀ u ∈ S x, ∀ t ∈ Icc (-Tbar) T, ‖(F x u t).2‖ ≤ W := by
    intro x _ u hu t ht
    have hu' := mem_closedBall_zero_iff.mp hu
    have h1 := rough_launch_speed B hz₀ (s x).property (τ x).property (q x)
    simp only [Pi.zero_apply,norm_zero,integral_zero,add_zero] at h1
    change ‖(launch x).2‖ ≤ _ at h1
    have h2 := rough_launch_speed B hz₀ (τ x).property ht
      ((launch x).1,(launch x).2+u)
    simp only [Pi.zero_apply,norm_zero,integral_zero,add_zero] at h2
    refine h2.trans ?_
    linarith [hqv x,norm_add_le (launch x).2 u,mul_nonneg B.bound_nonneg (sub_nonneg.mpr (h0.1.trans h0.2))]
  refine rough_pulse_terminal rot ν A act hact hRot hOrbit hinv hmul hiso hzero htrans Hf h0
    U hU root base α g g₀ hv hw hparent hOutside s τ (fun x => x.1+d) q force hi hs hq d hf
    hOther hBase hR₀ hp hH hK hW hE good hr S I hI opp hOpp
    hForceV hForceW hFreeze hTime hT gate hmGate hcGate hEquiv (fun r x he => ⟨rfl,cut r x he⟩)
    ?_ htol speed
  intro r x he
  obtain ⟨_,_,hle,hx,hmass,htail,_⟩ := hpin _ he
  have hm' := hmass.trans (mul_le_of_le_one_right hK hle)
  have ht := hTime r x he
  have hy : (act (r,x)).1 = x.1 := by rw [hRot]
  refine ⟨⟨r,he⟩,?_,?_,?_,hx,?_⟩
  · rw [← eq r x he]
    apply mem_closedBall_zero_iff.mpr
    apply rough_kick_size (hi _) (ht.symm ▸ (τ x).property) (by rw [hy]; exact cut r x he)
    linarith [norm_nonneg (act (r,x)).2.1]
  · linarith [norm_nonneg (act (r,x)).2.1,norm_nonneg (act (r,x)).2.2]
  · rw [← ht]
    exact htail
  · intro t htt hf' hg'
    have hh := hside _ he t htt hf' hg'
    refine ⟨htt,?_⟩
    rw [hs,← ht,← hy]
    rcases hh with ⟨h,a,b⟩ | ⟨h,a,b⟩
    · exact Or.inl ⟨by rw [h],a,b⟩
    · exact Or.inr ⟨by rw [h]; ring,a,b⟩

set_option maxHeartbeats 2400000 in
theorem rough_kick_successor {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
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
    {E : Set RoughPin} (hE : MeasurableSet E)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : H ≤ δ) (hd : d = H ∨ d = -H)
    (Q : RoughPin → ℝ)
    (hpin : ∀ y ∈ E, y.1 ∈ Icc δ (T-δ) ∧ δ ≤ Q y ∧ Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖force y t‖) ≤ K * Q y ∧
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖force y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick force d y‖)
    (hscale : R₀ ≤ δ / K)
    (hqv : ∀ x, ‖(q x).2‖ + 3 * (B.bound * (T - (-Tbar))) + 2*K +
      ‖(base z).2.2‖ + (∫ t in Icc (-Tbar) T, ‖g₀.force z t‖) ≤ W)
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
    (hside : ∀ y ∈ E, ∀ t ∈ Icc 0 T, D ≤ |t-y.1| → gate y t ≤ 0 →
      ((m : ℝ) ∈ uIcc y.1 t ∨ (|t-m| ≤ |(m : ℝ)-y.1| / 2 ∧
        (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |(m : ℝ)-y.1| / 4)) ∧
      ((d = H ∧ y.1+d ≤ (base v).1 ∧ y.1+d ≤ (m : ℝ)) ∨
        (d = -H ∧ (base v).1 ≤ y.1+d ∧ (m : ℝ) ≤ y.1+d))) :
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
    MeasurableSet hit ∧ ν hit ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(1/3))^2 * (η/D)) * ν univ := by
  intro target gap hit hz₀ launch F C L tol htol
  let good := {x | ∃ r, act (r,x) ∈ E}
  let S := fun (_ : RoughPin) => Metric.closedBall (0:R3) (2*K)
  let I := fun (x : RoughPin) => {t | t ∈ Icc 0 T ∧
    ((m : ℝ) ∈ uIcc (τ x : ℝ) t ∨ (|t-m| ≤ |(m : ℝ)-(τ x : ℝ)| / 2 ∧
        (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |(m : ℝ)-(τ x : ℝ)| / 4))}
  have hI : ∀ x, I x ⊆ Icc (-Tbar) T :=
    fun _ _ ht => Icc_subset_Icc_left h0.1 ht.1
  have cut (r x) (he : act (r,x) ∈ E) : x.1+d ∈ Icc (-Tbar) T := by
    have ht := (hpin _ he).1
    rw [hRot] at ht
    change δ ≤ x.1 ∧ x.1 ≤ T-δ at ht
    rcases hd with h|h <;> constructor <;> linarith [h0.1]
  have eq (r x) (he : act (r,x) ∈ E) :
      roughKick force d (act (r,x)) = A r (roughKick force d x) := by
    have ht : x.1 = (τ x : ℝ) := by simpa only [hRot] using hTime r x he
    have hx : x.1 ∈ Icc (-Tbar) T := ht.symm ▸ (τ x).property
    rw [hRot]
    exact roughKick_rotate force d x (A r)
      ((hi x).mono_set (uIcc_subset_Icc hx (cut r x he))).intervalIntegrable
      (by simpa only [hRot] using hEquiv r x he)
  have hr : ∀ x ∈ good, R₀ ≤ ‖roughKick force d x‖ := by
    rintro x ⟨r,he⟩
    obtain ⟨_,hq',_,_,_,_,hk⟩ := hpin _ he
    rw [eq r x he,← dist_zero_right,← hzero r,(hiso r).dist_eq,dist_zero_right] at hk
    exact hscale.trans ((div_le_div_of_nonneg_right hq' hK).trans hk)
  have speed : ∀ x ∈ good, ∀ u ∈ S x, ∀ t ∈ Icc (-Tbar) T, ‖(F x u t).2‖ ≤ W := by
    intro x _ u hu t ht
    have hu' := mem_closedBall_zero_iff.mp hu
    have h1 := rough_launch_speed B hz₀ (s x).property (τ x).property (q x)
    simp only [Pi.zero_apply,norm_zero,integral_zero,add_zero] at h1
    change ‖(launch x).2‖ ≤ _ at h1
    have h2 := rough_launch_speed B hz₀ (τ x).property m.property
      ((launch x).1,(launch x).2+u)
    simp only [Pi.zero_apply,norm_zero,integral_zero,add_zero] at h2
    have h3 := rough_launch_speed B (g₀.integrable z) m.property ht
      ((B.flow (τ x).property hz₀).atPhase ((launch x).1,(launch x).2+u) m + (base z).2)
    refine h3.trans ?_
    rw [Prod.snd_add]
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    linarith [hqv x,norm_add_le (launch x).2 u]
  refine rough_pulse_successor rot ν A act hact hRot hOrbit hinv hmul hiso hzero htrans Hf h0
    U hU root base α g g₀ hv hw hparent hOutside hz hnext m hm s τ (fun x => x.1+d) q force hi hs hq d hf
    hOther hBase hR₀ hp hH hK hW hE good hr S I hI (fun _ _ _ ht => ht.2) opp hOpp
    hForceV hForceW hFreeze hForceZ hTime hT gate hmGate hcGate hEquiv (fun r x he => ⟨rfl,cut r x he⟩)
    ?_ htol speed
  intro r x he
  obtain ⟨_,_,hle,hx,hmass,htail,_⟩ := hpin _ he
  have hm' := hmass.trans (mul_le_of_le_one_right hK hle)
  have ht := hTime r x he
  have hy : (act (r,x)).1 = x.1 := by rw [hRot]
  refine ⟨⟨r,he⟩,?_,?_,?_,hx,?_⟩
  · rw [← eq r x he]
    apply mem_closedBall_zero_iff.mpr
    apply rough_kick_size (hi _) (ht.symm ▸ (τ x).property) (by rw [hy]; exact cut r x he)
    linarith [norm_nonneg (act (r,x)).2.1]
  · linarith [norm_nonneg (act (r,x)).2.1,norm_nonneg (act (r,x)).2.2]
  · rw [← ht]
    exact htail
  · intro t htt hf' hg'
    have hh := hside _ he t htt hf' hg'
    refine ⟨⟨htt,by rw [← ht]; exact hh.1⟩,?_⟩
    rw [hs,← ht,← hy]
    rcases hh.2 with ⟨h,a,b⟩ | ⟨h,a,b⟩
    · exact Or.inl ⟨by rw [h],a,b⟩
    · exact Or.inr ⟨by rw [h]; ring,a,b⟩

end CoulombR3.Section2
