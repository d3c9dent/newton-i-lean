-- Adapted from CoulombR3/Section3/SpreadProbe.lean for Newton-I §8.7.
import NewtonI.Spread.Symmetry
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

def probe (u v : V) (len : 2 ≤ D.dist u v) (B : Coarse.Kit) (L : RoughSpatialField)
    (C R D₁ a b : ℝ) (y : Config I) (s : ℝ) :=
  let τ := h.extend u v (fun i => (y.1 i).1) s
  if (roundTrip h.tree u v len).ok B C D₁ τ ∧ h.initial B L y ∈ boxPhase R V
  then alongEdge B L C a b s (h.initial B L y) u v else 0

def cost (u v : V) (len : 2 ≤ D.dist u v) (B : Coarse.Kit) (L : RoughSpatialField)
    (C R D₁ a b : ℝ) (y : Config I) :=
  ∫⁻ s, h.probe u v len B L C R D₁ a b y s

lemma probe_m :
    Measurable (uncurry (h.probe u v len B L C R D₁ a b)) := by
  have i : Measurable fun x : Config I × ℝ => h.initial B L x.1 :=
    h.initial_m.comp measurable_fst
  have s (j : V) : Measurable fun x : Config I × ℝ =>
      move B L x.2 (h.initial B L x.1 j) :=
    (move_m ..).comp (measurable_snd.prodMk ((measurable_pi_apply j).comp i))
  have e : Measurable fun x : Config I × ℝ => h.extend u v (fun j => (x.1.1 j).1) x.2 :=
    (h.extend_m u v).comp ((show Measurable (fun x : Config I × ℝ =>
      fun j : I => (x.1.1 j).1) by fun_prop).prodMk measurable_snd)
  exact Measurable.ite (((roundTrip h.tree u v len).ok_m.preimage e).inter (boxPhase_m.preimage i))
    ((atom_m ..).comp ((s u).sub (s v))) measurable_const

lemma cost_m : Measurable (h.cost u v len B L C R D₁ a b) :=
  h.probe_m.lintegral_prod_right'


end Layout

end
end NewtonI.Spread
