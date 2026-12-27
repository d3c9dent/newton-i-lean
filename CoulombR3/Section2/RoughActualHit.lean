import CoulombR3.Section2.RoughActualGood

open Set SimpleGraph MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

theorem RoughSpatialField.position_speed (B : RoughSpatialField)
    {a b : ℝ} (h0 : 0 ∈ Icc a b) {f : ℝ → R3} (hf : IntegrableOn f (Icc a b))
    (q : PhasePoint) {W : ℝ} (hW : ∀ u ∈ Icc a b, ‖((B.flow h0 hf).atPhase q u).2‖ ≤ W)
    (t u : Icc a b) :
    ‖(B.transport hf ⟨0,h0⟩ q t).1 - (B.transport hf ⟨0,h0⟩ q u).1‖ ≤ W * |(t : ℝ) - u| := by
  let F := B.flow h0 hf
  let φ r := B.phase f r (F.atPhase q r)
  have hint : IntegrableOn φ (Icc a b) := B.phase_integrable hf (F.continuousOn q)
  have hi (s r : Icc a b) : IntervalIntegrable φ volume s r :=
    (hint.mono_set (uIcc_subset_Icc s.property r.property)).intervalIntegrable
  have hd : F.atPhase q t - F.atPhase q u = ∫ r in (u : ℝ)..(t : ℝ), φ r := by
    rw [F.equation q t t.property,F.equation q u u.property,add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hi ⟨0,h0⟩ t) (hi ⟨0,h0⟩ u)]
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  have hD := congrArg fst hd
  change (F.atPhase q t).1 - (F.atPhase q u).1 = fst _ at hD
  change ‖(F.atPhase q t).1 - (F.atPhase q u).1‖ ≤ _
  rw [hD, ← fst.intervalIntegral_comp_comm (hi u t)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  exact hW r (uIcc_subset_Icc u.property t.property (uIoc_subset_uIcc hr))

namespace RoughCutLayout

variable {V : Type*} [Fintype V] [DecidableEq V] {Rest : Type*} {n k : ℕ}
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
variable (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

theorem endpointTests_of_actual_hits {T η C : ℝ} (hT : T ≤ b) (centre opp : Fin k → V)
    (s : RoughArrayState n (Rest → RoughPin))
    (hSpeed : ∀ v (t : Icc a b), ‖(L.trajectory B g h0 z ∅ s v t).2‖ ≤ C)
    (hHit : ∀ i, ∃ t : Icc 0 T,
      let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hT⟩
      ‖(L.trajectory B g h0 z ∅ s (centre i) t').1 -
        (L.trajectory B g h0 z ∅ s (opp i) t').1‖ ≤ η) :
    s ∈ L.EndpointTests B g h0 z (η := η) (C := C) (W := C) hT centre opp ∅ := by
  intro i
  let c (t : Icc 0 T) : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hT⟩
  have hl (v : V) (u t : Icc 0 T) :
      ‖(L.trajectory B g h0 z ∅ s v (c u)).1 - (L.trajectory B g h0 z ∅ s v (c t)).1‖ ≤
      C * |(u : ℝ) - t| :=
    B.position_speed h0 (g.integrable v) _ (fun r hr => hSpeed v ⟨r,hr⟩) (c u) (c t)
  exact ⟨fun t => hSpeed _ (c t),hl (centre i),hl (opp i),hHit i⟩

end RoughCutLayout
end CoulombR3.Section2
