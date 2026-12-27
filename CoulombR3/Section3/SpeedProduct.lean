import CoulombR3.Section3.SpeedPeak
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
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {I₀ Y : Full n} {k₀ : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    {e f e₀ : Sym2 (Fin n)} {Λ : Sym2 (Fin n) → ℝ}
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))

lemma sub_product {G₀ : G.Subgraph} (p : 1 < N) (pos : ∀ e, 0 < w e) (e₁ : E₁ ⊆ E₂) (s : E₂ ⊆ Reduction.edges G₀)
    (paid : N^x ≤ ∏ e ∈ E₁, w e) (l : Reduction.loss N w G₀ ≤ ζ) :
    (∏ j ∈ E₂, (w j)⁻¹) ≤ N^(ζ-x) := by
  have np := zero_lt_one.trans p
  have d : ∑ j ∈ E₂ \ E₁, negContrib N w j ≤ ζ :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.sdiff_subset).trans s)
      (fun _ _ _ => negContrib_nonneg ..)) l
  have t := (neg_product p (E₁:=E₂ \ E₁) (w:=w) (fun e _ => pos e)).trans
    (Real.rpow_le_rpow_of_exponent_le p.le d)
  rw [← Finset.prod_sdiff e₁,show (∏ e ∈ E₁, (w e)⁻¹) = (∏ e ∈ E₁, w e)⁻¹ from Finset.prod_inv_distrib w,Real.rpow_sub np,div_eq_mul_inv]
  refine mul_le_mul t (by simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos np _) paid) ?_ (by positivity)
  exact inv_nonneg.mpr (Finset.prod_nonneg fun i _ => (pos i).le)

include vc
lemma raw_le (ap : 0 < A) (T : Set (Pins.Times n)) (b₂ : ℝ≥0∞) (v : TreeVolume.Times a.q) :
    rawCost a.q a.J B A hn hc T b₂ v ≤
      ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) := by
  have fin := clocks_finite vc.1
  let μ := clocks B A hn hc
  have p : ∀ j, μ j univ ≠ 0 := by
    intro j e
    have f : 0 < (μ j univ).toReal := positive_request ap vc.1 j
    simp [e] at f
  let ν := fun j : Rest (label a.q) => Pins.along H μ j.val
  have pn (j : Rest (label a.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,Pins.along,z] using p j.val
    simp [ν,Pins.along,z]
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  have f₃ : IsProbabilityMeasure (probabilities a.q μ) := by
    change IsProbabilityMeasure (Measure.pi fun j => probability (ν j)); infer_instance
  rw [weight_id ap vc.1,rawCost]
  exact (mul_le_of_le_one_right' (show omittedIntegral a.q μ T v ≤ 1 from prob_le_one (μ:=probabilities a.q μ))).trans
    (mul_le_of_le_one_right' (min_le_right ..))

theorem earned (ap : 0 < A) {F : Finset (Sym2 (Fin n))} (sub : F ⊆ keptSet a)
    (paid : (n:ℝ)^x ≤ ∏ e ∈ F, Section3.total B A (labels hn hc) e)
    (l : Reduction.loss n (Section3.total B A (labels hn hc)) (a.J.map H.hom) ≤ ζ) :
    inverseTree a.q a.J (Section3.total B A (labels hn hc)) ≤ (n:ℝ)^(ζ-x) := by
  refine sub_product (by exact_mod_cast (show 1 < n by omega)) ?_ sub Finset.inter_subset_right paid l
  rw [weight_id ap vc.1]
  exact positive_request ap vc.1

end
end CoulombR3.Section3.VelocityTest
