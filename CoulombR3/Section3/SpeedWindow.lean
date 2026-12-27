import CoulombR3.Section3.SpeedEnroll
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

lemma pulse_compare {s b a d Q : ℝ} {F G : ℝ → ℝ} {E : Set ℝ}
    (m : MeasurableSet E) (p : 0 < b) (q : 0 < Q)
    (ini : ∀ t ∈ E ∩ Icc (-b) 0, a ≤ Q*d)
    (pos : ∀ t ∈ E ∩ Ioc 0 s, F t ≤ Q*G t) :
    pulseTimeMeasure s b a F E ≤ ENNReal.ofReal Q * pulseTimeMeasure s b d G E := by
  simp only [pulseTimeMeasure,add_apply,smul_apply,smul_eq_mul,Measure.restrict_apply m,
    withDensity_apply _ m,Measure.restrict_restrict m,mul_add]
  apply add_le_add
  · by_cases h : (E ∩ Icc (-b) 0).Nonempty
    · rw [← mul_assoc,← ENNReal.ofReal_mul q.le,← mul_div_assoc]
      obtain ⟨t,u⟩ := h
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (ini t u) p.le)) le_rfl
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty,mul_zero]
    exact bot_le
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (m.inter measurableSet_Ioc)] with t ht
  rw [← ENNReal.ofReal_mul q.le]
  exact ENNReal.ofReal_le_ofReal (pos t ht)

lemma weight_density {n r q l : ℝ} (np : 0 < n) (rp : 0 < r) (qp : 0 < q)
    (lp : 0 < l) (q₁ : q ≤ Q) :
    (n*r^3)⁻¹ ≤ Q * (l⁻¹ * (n*r^2)⁻¹ + (1+|Real.log q|)^2 / (n*r^3*q)) := by
  have one : 1 ≤ (1+|Real.log q|)^2 := one_le_pow₀ (by simp)
  have k : (n*r^3)⁻¹ = q*(1/(n*r^3*q)) := by field_simp
  rw [k]
  refine mul_le_mul q₁ (le_add_of_nonneg_of_le (by positivity)
    (div_le_div_of_nonneg_right one (by positivity))) (by positivity) (qp.le.trans q₁)

lemma initial_density {n r q : ℝ} (np : 0 < n) (rp : 0 < r) (qp : 0 < q)
    (q₁ : q ≤ Q) : (n*r^2*q)⁻¹ ≤ Q * (n*r^2*q^2)⁻¹ := by
  calc
    _ = q * (n*r^2*q^2)⁻¹ := by field_simp
    _ ≤ _ := by gcongr

end
end CoulombR3.Section3.VelocityTest
