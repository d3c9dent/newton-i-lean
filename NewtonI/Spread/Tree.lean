-- Adapted from CoulombR3/Section3/SpreadTree.lean for Newton-I §8.7.
import NewtonI.Spread.Sew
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



structure Valid (C a b : ℝ) : Prop where
  left : 0 < a
  right : 0 < b
  le : a ≤ C*b
  top : b ≤ C

namespace Layout
variable (h : Layout D I) {y₁ : (I → PhasePoint) × PhasePoint}

variable {len : 2 ≤ D.dist u v} {c₀ : Loop V} {pp qq : I → ℝ} {w₀ : Config I}

lemma scales (u v : V) (cp : 1 ≤ C)
    (s : ∀ i, Valid C (pp i) (qq i)) (w : Valid C a b) :
    Scales C (h.extend u v pp a) (h.extend u v qq b) := by
  have d (i) : Valid C (h.extend u v pp a i) (h.extend u v qq b i) := by
    unfold extend
    split
    · exact s _
    exact w
  exact ⟨cp,fun i => (d i).left,fun i => (d i).right,fun i => (d i).le,fun i => (d i).top⟩

theorem pinned (data : RoughFieldData B.Tbar B.T)
    (cp : 1 ≤ C) (hr : 0 ≤ R) (s : ∀ i, Valid C (pp i) (qq i)) (w : Valid C a b)
    (pd : 0 < D₁) (u₀ : D₁ ≤ 1) (l : Fintype.card V ≤ k) :
    (∫⁻ t, ∫⁻ z, trunk C pp qq (pack t z) *
      h.cost u v len B data.field C R D₁ a b (pack t z) ∂(volume.prod volume)) ≤
      Loop.allowance B data.field C R k * ENNReal.ofReal D₁⁻¹ := by
  let f (x : Config I × ℝ) := trunk C pp qq x.1 * h.probe u v len B data.field C R D₁ a b x.1 x.2
  have mf : Measurable f := (trunk_m.comp measurable_fst).mul h.probe_m
  refine le_trans (le_of_eq ?_) ((roundTrip h.tree u v len).tree_cost (h.scales u v cp s w) hr data pd u₀ l)
  refine Eq.trans ?_ ((h.change u v data f mf).trans ?_)
  · apply lintegral_congr
    intro t
    apply lintegral_congr
    intro z
    have g := h.probe_m (len:=len) (B:=B) (L:=data.field) (C:=C) (R:=R) (D₁:=D₁) (a:=a) (b:=b)
    have k : Measurable (h.probe u v len B data.field C R D₁ a b (pack t z)) :=
      g.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_const_mul _ k).symm
  exact lintegral_congr fun τ => lintegral_congr fun P => h.sew data pp qq τ P
end Layout

end
end NewtonI.Spread
