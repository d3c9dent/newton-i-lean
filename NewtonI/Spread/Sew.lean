-- Adapted from CoulombR3/Section3/SpreadSew.lean for Newton-I §8.7.
import NewtonI.Spread.Change
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}


namespace Layout
variable (h : Layout D I) {y₁ : (I → PhasePoint) × PhasePoint}

variable {len : 2 ≤ D.dist u v} {c₀ : Loop V} {pp qq : I → ℝ} {w₀ : Config I}

def trunk (C : ℝ) (pp qq : I → ℝ) (y : Config I) := ∏ i, atom C (pp i) (qq i) (y.1 i).2

lemma trunk_m : Measurable (trunk C pp qq) := by
  refine Finset.measurable_prod _ fun i _ => (atom_m ..).comp ?_
  fun_prop

lemma sew (data : RoughFieldData B.Tbar B.T) (pp qq : I → ℝ) (τ : V → ℝ)
    (P : V → PhasePoint) :
    let x := h.pull u v B data.field τ P
    trunk C pp qq x.1 * h.probe u v len B data.field C R D₁ a b x.1 x.2 =
      (roundTrip h.tree u v len).test B data.field C R D₁
        (h.extend u v pp a) (h.extend u v qq b) τ P := by
  let x := liftOut (h.reindex u v) τ
  let r := roundTrip h.tree u v len
  change (∏ i, atom C (pp i) (qq i) ((h.readout B data.field x.1 P).1 i)) *
    (if r.ok B C D₁ (h.extend u v x.1 x.2) ∧
        h.initial B data.field (pack x.1 (h.readout B data.field x.1 P)) ∈ boxPhase R V then
      alongEdge B data.field C a b x.2
        (h.initial B data.field (pack x.1 (h.readout B data.field x.1 P))) u v else 0) =
      r.test B data.field C R D₁ _ _ _ _
  have e : h.extend u v x.1 x.2 = τ := h.extend_eq u v τ
  rw [e,Loop.test]
  by_cases l : r.ok B C D₁ τ
  · have m : ∀ i, x.1 i ∈ B.interval := fun i => l.1 (h.reindex u v i)
    rw [ite_eq_left l,h.restore data m,Loop.phase]
    by_cases q : P ∈ boxPhase R V
    · rw [ite_eq_left (And.intro l q),indicator_of_mem q,h.full_product,e]
      rfl
    rw [ite_eq_right (fun g => q g.2),indicator_of_notMem q,mul_zero]
  simp [l]
end Layout

end
end NewtonI.Spread
