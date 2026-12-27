import CoulombR3.Section3.SeedFixed
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

theorem original_charge (ap : 0 < A) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (bound : Heavy r B A hn hc (a.J.map H.hom)) (eq : τ (history P 0) = P.t₁)
    {R : Set (State n × TreeVolume.Times a.q)}
    (h : covering a.q E R (history P 0)) (m : MeasurableSet R)
    (s : T ⊆ Prod.mk (history P 0) ⁻¹' E) :
    contribution r B A ε hn hc (a.J.map H.hom) H T b₂ ≤
      ENNReal.ofReal (inflate r H ε r.g 2) * sectionMass B A τ a.turn R (history P 0) := by
  have fin := clocks_finite vc.1
  let y := history P 0
  have b : MeasurableSet (Prod.mk y ⁻¹' R) := m.preimage (measurable_const.prodMk measurable_id)
  have v : (Pins.timeProduct (clocks B A hn hc) H) T ≤
      ((Pins.timeProduct (clocks B A hn hc) H).map (project a.q)) (Prod.mk y ⁻¹' R) := by
    rw [Measure.map_apply (project_meas a.q) b]
    exact (measure_mono s).trans (measure_mono_ae ((dominated vc.1).ae_le h))
  rw [physical_projection vc.1 vc.2.1 eq a.turn,smul_apply,smul_eq_mul] at v
  have z := ENNReal.ofReal_le_ofReal (vc.polynomial ap bound)
  rw [ENNReal.ofReal_mul (amplify_nn bound.nn),
    ENNReal.ofReal_prod_of_nonneg (f:=weights B A hn hc) (fun _ _ => measureReal_nonneg)] at z
  unfold contribution
  refine (mul_le_mul' (mul_le_mul' le_rfl (min_le_right ..)) v).trans ?_
  rw [mul_one,←mul_assoc]
  exact mul_le_mul' z le_rfl

lemma omitted_live {q : Branch H} {v : TreeVolume.Times q}
    (h : omittedIntegral q μ T v ≠ 0) :
    ∃ t ∈ T, project q t = v := by
  obtain ⟨w,hw⟩ := nonempty_of_measure_ne_zero h
  exact ⟨_,hw,project_stitch q v w⟩

end
end CoulombR3.Section3.Specification
