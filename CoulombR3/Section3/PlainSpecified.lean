import CoulombR3.Section3.PlainChord
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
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

theorem lemma_3_13_inside (u : Request r B A ε D₀ Z b₀ k i hn hc (.specified J ξ cut))
    (s : Result r B A k i hn hc (.specified J ξ cut) q) :
    let w := weights B A hn hc
    let I := J.map H.hom
    let U := Reduction.edges I \ (retained H q.tree ∩ Reduction.edges I)
    capFactor (P.N^r.ζ) w I * (∏ e ∈ U, w e) = (∏ e ∈ U, min (w e) (P.N^r.ζ)) ∧
    capFactor (P.N^r.ζ) w I * (∏ e ∈ U, w e) ≤ P.N^(r.ζ * (U.card:ℝ)) := by
  have h := (high_request u s).inside s.tree (Real.rpow_pos_of_pos P.hN _)
    (fun _ _ => measureReal_nonneg) (held_request u s)
  refine ⟨h,?_⟩
  rw [h,Real.rpow_mul P.hN.le,Real.rpow_natCast,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => le_min measureReal_nonneg (Real.rpow_nonneg P.hN.le _))
    (fun _ _ => min_le_right _ _)

theorem lemma_3_13_cancelA (ap : 0 < A)
    (u : Request r B A ε D₀ Z b₀ k i hn hc (.specified J ξ cut))
    (s : Result r B A k i hn hc (.specified J ξ cut) q) :
    let w := weights B A hn hc
    let U := Reduction.edges (J.map H.hom)
    let S := retained H q.tree
    capFactor (P.N^r.ζ) w H * (∏ e ∈ Reduction.edges H \ S, w e) /
      (capFactor (P.N^r.ζ) w (J.map H.hom) * (∏ e ∈ U, w e)) =
      (∏ e ∈ Reduction.edges H \ (S ∪ U), min (w e) (P.N^r.ζ)) * ∏ e ∈ S ∩ U, (w e)⁻¹ :=
  (high_request u s).quotient s.sub.2 s.tree P.hN (fun _ _ => measureReal_nonneg)
    (held_request u s) (fun e _ => positive_request ap u e)
end
end CoulombR3.Section3.FirstEquality
