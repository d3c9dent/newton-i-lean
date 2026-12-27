import CoulombR3.Section2.RoughShortProduct

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1800000 in
/-- A chosen ordinary pin with an actual fixed successor has the
original velocity-law hit estimate. The witness can follow a monotone
route or a short final return from the successor's pin time. -/
theorem rough_successor_original_pin_bound (U : SimpleGraph V) (hU : U.IsTree)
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
    (hhit : ∀ pin ∈ E,
      let F := roughArrayForest U hU root g h0 ∅ (Function.update base v pin)
      let m := (base w).1
      ∃ t ∈ Icc 0 T, (m ∈ uIcc pin.1 t ∨
        (|t-m| ≤ |m-pin.1|/2 ∧
          (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |m-pin.1|/4)) ∧
        D ≤ |t-pin.1| ∧
        ‖(F.vertexAt B h0 (g.integrable w) α w t).1 -
          (F.vertexAt B h0 (g.integrable z) α z t).1‖ ≤ η) :
    ν E ≤ A * ENNReal.ofReal (T+Tbar) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(1/3))^2 * (η/D)) := by
  rw [← sub_neg_eq_add]
  apply rough_ordinary_pin_fiber hR ν μ hν hE
  intro a ha x
  let m := (base w).1
  let δw := (base w).2
  let j := treeParent U hU root v hv
  let F₀ := roughArrayForest U hU root g h0 ∅ base
  let P₀ := F₀.vertexAt B h0 (g.integrable j) α j a
  let Z (t : ℝ) := (F₀.vertexAt B h0 (g.integrable z) α z t).1
  let X (u : R3) (t : ℝ) := (B.flow hm (g.integrable w)).atPhase
    ((B.flow ha (g.integrable v)).atPhase (P₀ + (x,u)) m + δw) t
  let I := {t ∈ Icc (0 : ℝ) T | m ∈ uIcc a t ∨
    (|t-m| ≤ |m-a|/2 ∧ (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |m-a|/4)}
  have hI : I ⊆ Icc (-Tbar) T := fun _ ht => ⟨h0.1.trans ht.1.1,ht.1.2⟩
  have hne : w ≠ v := by
    intro hh
    have hd := (treeParent_spec U hU root w hw).2
    rw [hparent,hh] at hd
    omega
  have hfix (pin : RoughPin) (t : ℝ) :=
    roughArrayForest_update_outside U hU root g B h0 base α pin hopp t
  have hx (u : R3) {t : ℝ} (ht : t ∈ Icc (-Tbar) T) :
      (roughArrayForest U hU root g h0 ∅ (Function.update base v (a,x,u))).vertexAt B h0
        (g.integrable w) α w t = X u t := by
    have hp : (Function.update base v (a,x,u)) w = (m,δw.1,δw.2) := Function.update_of_ne hne _ _
    rw [roughArrayForest_child_at_raw U hU root g B h0 _ α hw hm ht _ _ hp,hparent]
    rw [roughArrayForest_child_at_raw U hU root g B h0 _ α hv ha hm x u (Function.update_self ..)]
    rw [roughArrayForest_update_outside U hU root g B h0 base α (a,x,u)
      (rough_child_not_ancestor_of_parent U hU root v hv) a]

  by_cases hmass : ({u : R3 | (a,x,u) ∈ E} : Set R3).Nonempty
  · obtain ⟨u₀,hu₀⟩ := hmass
    have hz (t : ℝ) (ht : t ∈ Icc (-Tbar) T) :
        ‖(F₀.vertexAt B h0 (g.integrable z) α z t).2‖ ≤ W := by
      have h := (hspeed (a,x,u₀) hu₀ t ht).2
      rwa [hfix _ t] at h
    have hzlip (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ I) :
        ‖Z t - Z r‖ ≤ W * |t-r| :=
      B.position_speed h0 (g.integrable z) _ hz ⟨t,hI ht⟩ ⟨r,hI hr⟩
    refine (measure_mono (fun u hu => ?_)).trans
      (H.successor_hit ha hm (g.integrable v) (g.integrable w)
        (P₀.1+x) P₀.2 δw hI Z hη hηD hW (fun _ ht => ht.2) hzlip)
    refine ⟨fun t ht => ?_,?_⟩
    · have hh := (hspeed (a,x,u) hu t ht).1
      rwa [hx u ht] at hh
    · obtain ⟨t,ht,hroute,hd,hh⟩ := hhit (a,x,u) hu
      have hmem : t ∈ I := ⟨ht,hroute⟩
      rw [hx u (hI hmem),hfix _ t] at hh
      exact ⟨t,hmem,hd,hh⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hmass,measure_empty]
    exact bot_le

end CoulombR3.Section2
