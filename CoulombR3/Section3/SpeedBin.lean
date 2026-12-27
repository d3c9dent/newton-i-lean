import CoulombR3.Section3.SpeedWindow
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

include tr
theorem bin_le (e : LocalEdge P) (j : ℕ) :
    (e.dStar B.Tbar).real (e.scaleWindow j) ≤
      A * Real.log P.N * LocalEdge.dyadicScale j * Section3.weight B A e := by
  have l := log_pos_of_three_le tr.three
  have p := tr.pos
  let E := e.scaleWindow j
  let q := LocalEdge.dyadicScale j
  let w := P.pulseInitialWindow e.left e.right B.Tbar
  let μ := pulseTimeMeasure P.t₁ w (P.N * P.r e.left e.right 0 ^ 2 *
    P.qScale e.left e.right 0 ^ 2)⁻¹ (P.pulseWeightDensity e.left e.right B.T)
  have sep (t : ℝ) (h : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [tr.zero] using h)
  have a := sep 0 ⟨le_rfl,tr.nn⟩
  have b := P.qScale_pos_of_r_pos a
  have wp : 0 < w := lt_min B.hTbar (div_pos a b)
  have qp : 0 < q := by unfold q LocalEdge.dyadicScale; positivity
  have h : e.dStar B.Tbar E ≤ ENNReal.ofReal q * μ E := by
    refine pulse_compare (e.scaleWindow_measurable tr.zero j) wp qp ?_ ?_
    · intro t ht
      have u := ht.1.2
      rw [max_eq_right ht.2.2,min_eq_right tr.nn] at u
      exact initial_density P.hN a b u
    intro t ht
    have u := ht.1.2
    rw [max_eq_left ht.2.1.le,min_eq_right ht.2.2] at u
    have a₁ := sep t ⟨ht.2.1.le,ht.2.2⟩
    exact weight_density P.hN a₁ (P.qScale_pos_of_r_pos a₁) (blockLen_pos B.hT tr.three) u
  have z : e.dStar B.Tbar E ≤ ENNReal.ofReal (A * Real.log P.N * q) * e.omega B.T B.Tbar A E := by
    change _ ≤ _ * (ENNReal.ofReal ((A * Real.log P.N)⁻¹) * μ E)
    rw [←mul_assoc,← ENNReal.ofReal_mul (by positivity),
      show A*Real.log P.N*q*(A*Real.log P.N)⁻¹=q by field_simp]
    exact h
  let := (Sync.omega_law e tr.zero B.hT B.hTbar tr.pos tr.three).finite
  rw [← tr.bill e]
  have d := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (z.trans (mul_le_mul' le_rfl (measure_mono (subset_univ E))))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at d
  exact d

lemma wt_le (e : LocalEdge P) (E : Set ℝ) :
    Wt e B.T B.Tbar A E P.t₁ ≤ Section3.weight B A e := by
  rw [Wend e _ _ _ tr.nn,←tr.bill e]
  let := (Sync.omega_law e tr.zero B.hT B.hTbar tr.pos tr.three).finite
  exact measureReal_mono (subset_univ E)

end
end CoulombR3.Section3.VelocityTest
