import CoulombR3.Section2.RoughShortHardReplay

open Set SimpleGraph MeasureTheory
open scoped ENNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 2300000 in
/-- The hard rotation estimate for an original pin fiber, testing the
hard child on the actual pin-dependent forest. -/
theorem rough_hard_terminal_actual_fiber {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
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
    (hdata : ∀ r x, act (r,x) ∈ E →
      x ∈ good ∧ A r (kick x) ∈ S x ∧
      let y := act (r,x)
      (∫ u in Icc (-Tbar) T, ‖force y u‖) ≤ K ∧
      (∫ u in {u ∈ Icc (-Tbar) T | H ≤ |u - τ x|}, ‖force y u‖) ≤ K*H ∧
      ‖y.2.1‖ ≤ p ∧
      A r (kick x) = y.2.2 + (2 : ℝ) • ∫ r in (τ x : ℝ)..j x, force y r ∧
      ∃ t ∈ I x, D ≤ |t - τ x| ∧
        ((j x = (τ x : ℝ) + H ∧ j x ≤ s x ∧ j x ≤ t) ∨
          (j x = (τ x : ℝ) - H ∧ (s x : ℝ) ≤ j x ∧ t ≤ j x)) ∧
        ‖((roughArrayForest U hU root (g y) h0 ∅ (Function.update base w y)).vertexAt B h0
          ((g y).integrable w) α w t).1 - target x t‖ ≤ p) :
    let hz : IntegrableOn (0 : ℝ → R3) (Icc (-Tbar) T) := integrableOn_zero
    let launch (x : RoughPin) := (B.flow (s x).property hz).atPhase (q x) (τ x)
    let F (x : RoughPin) (u : R3) := (B.flow (τ x).property hz).atPhase
      ((launch x).1,(launch x).2+u)
    let C := T - (-Tbar)
    let L := Real.exp (C * (1 + B.lip))
    let η := p + (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    η ≤ D →
    (∀ x ∈ good, ∀ u ∈ S x, ∀ t ∈ Icc (-Tbar) T, ‖(F x u t).2‖ ≤ W) →
    ν E ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(14/15))^2 * (η/D)) * ν univ := by
  intro hz₀ launch F C L tol htol hSpeed
  refine rough_hard_terminal_pin_orbit rot ν A act hact hinv hmul hiso hzero htrans Hf h0 s τ j q force hi kick hOrb hR₀ hp hH hK hW hE good hR S I hI target hZ ?_ htol hSpeed
  intro r x he
  obtain ⟨hg,hS,hMass,hTail,hx,hkick,t,ht,hd,hSide,hHit⟩ := hdata r x he
  refine ⟨hg,hS,hMass,hTail,hx,hkick,t,ht,hd,hSide,?_⟩
  let y := act (r,x)
  have hy : y = ((τ x : ℝ),y.2.1,y.2.2) := Prod.ext (hTime r x he) rfl
  have hReplay := rough_hard_replay_from_predecessor U hU root B h0 (g y) g₀ base α hv hw hparent
    (force y) (hi y) (hForceV y he) (hForceW y he) (hFreeze y he) hOutside
    (τ x).property (hI x ht) (hs x ▸ (s x).property) y.2.1 y.2.2
  dsimp only at hReplay
  have hUpdate : Function.update base w ((τ x : ℝ),y.2.1,y.2.2) = Function.update base w y :=
    congrArg (Function.update base w) hy.symm
  rw [hUpdate] at hReplay
  let s' : Icc (-Tbar) T := ⟨(base v).1,hs x ▸ (s x).property⟩
  have hS_eq : s' = s x := Subtype.ext (hs x).symm
  let q' := (roughArrayForest U hU root g₀ h0 ∅ base).vertexAt B h0
    (g₀.integrable (treeParent U hU root v hv)) α (treeParent U hU root v hv)
    (base v).1 + (base v).2
  have hQ_eq : q' = q x := (hq x).symm
  let child (ss : Icc (-Tbar) T) (qq : PhasePoint) (r : ℝ) :=
    (B.flow (τ x).property (hi y)).atPhase
      ((B.flow ss.property (hi y).neg).atPhase qq (τ x) + y.2) r
  change (roughArrayForest U hU root (g y) h0 ∅ (Function.update base w y)).vertexAt B h0
    ((g y).integrable w) α w t = child s' q' t at hReplay
  rw [hS_eq,hQ_eq] at hReplay
  change ‖(child (s x) (q x) t).1 - target x t‖ ≤ p
  rw [← hReplay]
  exact hHit

set_option maxHeartbeats 2300000 in
/-- The hard rotation estimate for an original pin fiber, testing the
terminal successor on the actual pin-dependent forest. -/
theorem rough_hard_successor_actual_fiber {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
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
    (hdata : ∀ r x, act (r,x) ∈ E →
      x ∈ good ∧ A r (kick x) ∈ S x ∧
      let y := act (r,x)
      (∫ u in Icc (-Tbar) T, ‖force y u‖) ≤ K ∧
      (∫ u in {u ∈ Icc (-Tbar) T | H ≤ |u - τ x|}, ‖force y u‖) ≤ K*H ∧
      ‖y.2.1‖ ≤ p ∧
      A r (kick x) = y.2.2 + (2 : ℝ) • ∫ r in (τ x : ℝ)..j x, force y r ∧
      ∃ t ∈ I x, D ≤ |t - τ x| ∧
        ((j x = (τ x : ℝ) + H ∧ j x ≤ s x ∧ j x ≤ m) ∨
          (j x = (τ x : ℝ) - H ∧ (s x : ℝ) ≤ j x ∧ (m : ℝ) ≤ j x)) ∧
        ‖((roughArrayForest U hU root (g y) h0 ∅ (Function.update base w y)).vertexAt B h0
          ((g y).integrable z) α z t).1 - target x t‖ ≤ p) :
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
    ν E ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(1/3))^2 * (η/D)) * ν univ := by
  intro hz₀ launch F C L tol htol hSpeed
  refine rough_hard_successor_pin_orbit rot ν A act hact hinv hmul hiso hzero htrans Hf h0 m (base z).2 (g₀.integrable z)
    s τ j q force hi kick hOrb hR₀ hp hH hK hW hE good hR S I hI hRoute target hZ ?_ htol hSpeed
  intro r x he
  obtain ⟨hg,hS,hMass,hTail,hx,hkick,t,ht,hd,hSide,hHit⟩ := hdata r x he
  refine ⟨hg,hS,hMass,hTail,hx,hkick,t,ht,hd,hSide,?_⟩
  let y := act (r,x)
  have hy : y = ((τ x : ℝ),y.2.1,y.2.2) := Prod.ext (hTime r x he) rfl
  have hReplay := rough_hard_replay_through_successor U hU root B h0 (g y) g₀ base α hv hw hz hparent hnext
    (force y) (hi y) (hForceV y he) (hForceW y he) (hForceZ y he) (hFreeze y he) hOutside
    (τ x).property (hI x ht) (hs x ▸ (s x).property) (hm ▸ m.property) y.2.1 y.2.2
  dsimp only at hReplay
  have hUpdate : Function.update base w ((τ x : ℝ),y.2.1,y.2.2) = Function.update base w y :=
    congrArg (Function.update base w) hy.symm
  rw [hUpdate] at hReplay
  let s' : Icc (-Tbar) T := ⟨(base v).1,hs x ▸ (s x).property⟩
  have hS_eq : s' = s x := Subtype.ext (hs x).symm
  let q' := (roughArrayForest U hU root g₀ h0 ∅ base).vertexAt B h0
    (g₀.integrable (treeParent U hU root v hv)) α (treeParent U hU root v hv)
    (base v).1 + (base v).2
  have hQ_eq : q' = q x := (hq x).symm
  let child (ss : Icc (-Tbar) T) (qq : PhasePoint) (r : ℝ) :=
    (B.flow (τ x).property (hi y)).atPhase
      ((B.flow ss.property (hi y).neg).atPhase qq (τ x) + y.2) r
  let m' : Icc (-Tbar) T := ⟨(base z).1,hm ▸ m.property⟩
  have hM_eq : m' = m := Subtype.ext hm.symm
  let endpoint (ss : Icc (-Tbar) T) (qq : PhasePoint) (mm : Icc (-Tbar) T) :=
    (B.flow mm.property (g₀.integrable z)).atPhase (child ss qq mm + (base z).2) t
  change (roughArrayForest U hU root (g y) h0 ∅ (Function.update base w y)).vertexAt B h0
    ((g y).integrable z) α z t = endpoint s' q' m' at hReplay
  rw [hS_eq,hQ_eq,hM_eq] at hReplay
  change ‖(endpoint (s x) (q x) m).1 - target x t‖ ≤ p
  rw [← hReplay]
  exact hHit

end CoulombR3.Section2
