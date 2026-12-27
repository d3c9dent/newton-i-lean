import CoulombR3.Section2.RoughShortTerminal

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators

namespace NewtonI.Retry
open CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1800000 in
/-- Conditioning on all other pins, varying a terminal ordinary pin
preserves the parent and opposite endpoint and supplies the actual
ordinary short-hit fiber. -/
theorem terminal_clock (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T)
    (g : RoughVertexForces V (-Tbar) T)
    (h0 : 0 ∈ Icc (-Tbar) T) (rootAt : ℝ → V → PhasePoint)
    (base : V → RoughPin) {v w : V} (hv : 0 < U.dist root v)
    (hopp : v ∉ (treePath U hU root w).support)
    {R η D W : ℝ} (hR : 0 < R) (hη : 0 < η) (hηD : η ≤ D) (hW : 0 ≤ W)
    (ν : Measure RoughPin) (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hν : ν ≤ A • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      (μ.prod (roughPinVelocityLaw R)))) {E : Set RoughPin} (hE : MeasurableSet E)
    (hspeed : ∀ pin ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      ‖(F.vertexAt B h0 (g.integrable v) (rootAt pin.1) v t).2‖ ≤ W ∧
      ‖(F.vertexAt B h0 (g.integrable w) (rootAt pin.1) w t).2‖ ≤ W)
    (hhit : ∀ pin ∈ E,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      ∃ t ∈ Icc (-Tbar) T, D ≤ |t - pin.1| ∧
        ‖(F.vertexAt B h0 (g.integrable v) (rootAt pin.1) v t).1 -
          (F.vertexAt B h0 (g.integrable w) (rootAt pin.1) w t).1‖ ≤ η) :
    ν E ≤ A * ENNReal.ofReal (T+Tbar) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(14/15))^2 * (η/D)) := by
  rw [← sub_neg_eq_add]
  apply rough_ordinary_pin_fiber hR ν μ hν hE
  intro a ha x
  let α := rootAt a
  let j := treeParent U hU root v hv
  let F₀ := roughArrayForest U hU root g h0 ∅ base
  let P₀ := F₀.vertexAt B h0 (g.integrable j) α j a
  let Z (t : ℝ) := (F₀.vertexAt B h0 (g.integrable w) α w t).1
  let X (u : R3) (t : ℝ) :=
    (B.flow ha (g.integrable v)).atPhase (P₀.1+x,P₀.2+u) t
  let I := Icc (-Tbar) T
  have hI : I ⊆ Icc (-Tbar) T := Subset.rfl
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
      change ‖(F₀.vertexAt B h0 (g.integrable w) α w t).2‖ ≤ W
      change ‖((roughArrayForest U hU root g h0 ∅ (Function.update base v (a,x,u₀))).vertexAt B h0 (g.integrable w) α w t).2‖ ≤ W at h
      rwa [hfix _ w hopp t] at h
    have hzlip (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ I) :
        ‖Z t - Z r‖ ≤ W * |t-r| :=
      B.position_speed h0 (g.integrable w) _ hz ⟨t,hI ht⟩ ⟨r,hI hr⟩
    refine (measure_mono (fun u hu => ?_)).trans
      (H.terminal_hit ha (g.integrable v) (P₀.1+x) P₀.2 hI Z hη hηD hW hzlip)
    refine ⟨fun t ht => ?_,?_⟩
    · have hh := (hspeed (a,x,u) hu t ht).1
      change ‖((roughArrayForest U hU root g h0 ∅ (Function.update base v (a,x,u))).vertexAt B h0 (g.integrable v) α v t).2‖ ≤ W at hh
      rwa [hx u ht] at hh
    · obtain ⟨t,ht,hd,hh⟩ := hhit (a,x,u) hu
      change ‖((roughArrayForest U hU root g h0 ∅ (Function.update base v (a,x,u))).vertexAt B h0 (g.integrable v) α v t).1 - ((roughArrayForest U hU root g h0 ∅ (Function.update base v (a,x,u))).vertexAt B h0 (g.integrable w) α w t).1‖ ≤ η at hh
      rw [hx u (hI ht),hfix _ w hopp t] at hh
      exact ⟨t,ht,hd,hh⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty]
    exact bot_le

end NewtonI.Retry


