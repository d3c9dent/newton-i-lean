import CoulombR3.Section2.RoughShortDependency
import CoulombR3.Section2.RoughShortHit

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At an actual incoming pin the child's orbit is the continuation
of the parent's phase plus the pin offset. -/
theorem roughArrayForest_child_at
    {a b : ℝ} (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g : RoughVertexForces V a b) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (p : V → RoughPin) (α : V → PhasePoint) {v : V} (hv : 0 < U.dist root v)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let P := roughArrayForest U hU root g h0 ∅ p
    let w := treeParent U hU root v hv
    let pin := g.pin h0 w v (p v)
    P.vertexAt B h0 (g.integrable v) α v t =
      (B.flow pin.time_mem (g.integrable v)).atPhase
        (P.vertexAt B h0 (g.integrable w) α w pin.time + pin.offset) t := by
  intro P w pin
  unfold RoughRootedForest.vertexAt
  have he : P.parent v = some (w,pin) := by simp [P,w,pin,roughArrayForest,hv]
  have hh : P.vertexPhase B h0 α v = pin.transport B h0 (P.vertexPhase B h0 α w) := by
    rw [RoughRootedForest.vertexPhase_parent,he]
  rw [hh]
  exact B.flow_restart pin.time_mem h0 ht (g.integrable v) _

set_option maxHeartbeats 1400000 in
/-- Replay an incoming pin in raw supported time coordinates. -/
theorem roughArrayForest_child_at_raw
    {a b : ℝ} (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g : RoughVertexForces V a b) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (p : V → RoughPin) (α : V → PhasePoint) {v : V} (hv : 0 < U.dist root v)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x u : R3) (hp : p v = (s,x,u)) :
    let F := roughArrayForest U hU root g h0 ∅ p
    let w := treeParent U hU root v hv
    F.vertexAt B h0 (g.integrable v) α v t =
      (B.flow hs (g.integrable v)).atPhase (F.vertexAt B h0 (g.integrable w) α w s + (x,u)) t := by
  intro F w
  let r₀ : RoughFrozenPin a b := ⟨s,hs,(x,u),g.force w,g.force v,g.integrable w,g.integrable v⟩
  have he : g.pin h0 w v (p v) = r₀ := by
    rw [hp]
    exact congrArg (fun k : Icc a b =>
      (⟨k,k.property,(x,u),g.force w,g.force v,g.integrable w,g.integrable v⟩ :
        RoughFrozenPin a b)) (projIcc_of_mem (h0.1.trans h0.2) hs)
  let run (pin : RoughFrozenPin a b) :=
    (B.flow pin.time_mem (g.integrable v)).atPhase
      (F.vertexAt B h0 (g.integrable w) α w pin.time + pin.offset) t
  calc
    _ = run (g.pin h0 w v (p v)) := roughArrayForest_child_at U hU root g B h0 p α hv ht
    _ = run r₀ := congrArg run he
    _ = _ := rfl

/-- Updating a pin outside the root-to-endpoint path leaves the actual
endpoint orbit unchanged. The forces in this statement are frozen. -/
theorem roughArrayForest_update_outside
    {a b : ℝ} (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g : RoughVertexForces V a b) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (p : V → RoughPin) (α : V → PhasePoint) (pin : RoughPin) {v w : V}
    (hw : v ∉ (treePath U hU root w).support) (t : ℝ) :
    (roughArrayForest U hU root g h0 ∅ (Function.update p v pin)).vertexAt B h0
      (g.integrable w) α w t =
    (roughArrayForest U hU root g h0 ∅ p).vertexAt B h0 (g.integrable w) α w t := by
  unfold RoughRootedForest.vertexAt
  rw [roughArrayForest_ancestor U hU root g B h0 ∅ (Function.update p v pin) p α α w
    (fun y hy => Function.update_of_ne (by rintro rfl; exact hw hy) _ _) (fun _ _ => rfl)]

theorem rough_child_not_ancestor_of_parent (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root v : V) (hv : 0 < U.dist root v) :
    v ∉ (treePath U hU root (treeParent U hU root v hv)).support := by
  intro h
  let p := treePath U hU root (treeParent U hU root v hv)
  have h₁ := U.dist_le (p.takeUntil v h)
  have h₂ := p.length_takeUntil_le_length h
  have hh := treePath_length U hU root (treeParent U hU root v hv)
  change p.length = _ at hh
  rw [hh] at h₂
  have h₃ := (treeParent_spec U hU root v hv).2
  omega

set_option maxHeartbeats 1800000 in
/-- Conditioning on all other pins, varying a terminal ordinary pin
preserves the parent and opposite endpoint and supplies the actual
ordinary short-hit fiber. -/
theorem rough_terminal_original_pin_bound (U : SimpleGraph V) (hU : U.IsTree)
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
    (hhit : ∀ pin ∈ E,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      ∃ t ∈ Icc 0 T, D ≤ |t - pin.1| ∧
        ‖(F.vertexAt B h0 (g.integrable v) α v t).1 -
          (F.vertexAt B h0 (g.integrable w) α w t).1‖ ≤ η) :
    ν E ≤ A * ENNReal.ofReal (T+Tbar) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(14/15))^2 * (η/D)) := by
  rw [← sub_neg_eq_add]
  apply rough_ordinary_pin_fiber hR ν μ hν hE
  intro a ha x
  let j := treeParent U hU root v hv
  let F₀ := roughArrayForest U hU root g h0 ∅ base
  let P₀ := F₀.vertexAt B h0 (g.integrable j) α j a
  let Z (t : ℝ) := (F₀.vertexAt B h0 (g.integrable w) α w t).1
  let X (u : R3) (t : ℝ) :=
    (B.flow ha (g.integrable v)).atPhase (P₀.1+x,P₀.2+u) t
  let I := Icc (0 : ℝ) T
  have hI : I ⊆ Icc (-Tbar) T := Icc_subset_Icc_left h0.1
  have hfix (pin : RoughPin) (y : V) (hy : v ∉ (treePath U hU root y).support) (t : ℝ) :=
    roughArrayForest_update_outside U hU root g B h0 base α pin hy t
  have hx (u : R3) {t : ℝ} (ht : t ∈ Icc (-Tbar) T) :
      (roughArrayForest U hU root g h0 ∅ (Function.update base v (a,x,u))).vertexAt B h0
        (g.integrable v) α v t = X u t := by
    rw [roughArrayForest_child_at_raw U hU root g B h0 _ α hv ha ht x u (Function.update_self ..)]
    rw [hfix _ _ (rough_child_not_ancestor_of_parent U hU root v hv)]
    rfl
  by_cases hne : ({u : R3 | (a,x,u) ∈ E} : Set R3).Nonempty
  · obtain ⟨u₀,hu₀⟩ := hne
    have hz (t : ℝ) (ht : t ∈ Icc (-Tbar) T) :
        ‖(F₀.vertexAt B h0 (g.integrable w) α w t).2‖ ≤ W := by
      have h := (hspeed (a,x,u₀) hu₀ t ht).2
      rwa [hfix _ w hopp t] at h
    have hzlip (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ I) :
        ‖Z t - Z r‖ ≤ W * |t-r| :=
      B.position_speed h0 (g.integrable w) _ hz ⟨t,hI ht⟩ ⟨r,hI hr⟩
    refine (measure_mono (fun u hu => ?_)).trans
      (H.terminal_hit ha (g.integrable v) (P₀.1+x) P₀.2 hI Z hη hηD hW hzlip)
    refine ⟨fun t ht => ?_,?_⟩
    · have hh := (hspeed (a,x,u) hu t ht).1
      rwa [hx u ht] at hh
    · obtain ⟨t,ht,hd,hh⟩ := hhit (a,x,u) hu
      rw [hx u (hI ht),hfix _ w hopp t] at hh
      exact ⟨t,ht,hd,hh⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty]
    exact bot_le

end CoulombR3.Section2
