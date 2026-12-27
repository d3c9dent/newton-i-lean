import CoulombR3.Section3.AnchorMotion
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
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
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

def Response (s t : ℝ) (k : ℝ → ℝ) (X V : ℝ → PhasePoint) (Y : ℝ) :=
  IntervalIntegrable V volume s t ∧ IntervalIntegrable k volume s t ∧
  (∀ u ∈ uIcc s t, 0 ≤ k u) ∧
  (∀ u ∈ uIcc s t, ∀ v ∈ uIcc s t, X v - X u = ∫ r in u..v, V r) ∧
  ∃ f : ℝ → PhasePoint, IntervalIntegrable f volume s t ∧
    (∀ v ∈ uIcc s t, ‖f v‖ ≤ k v * ‖X v‖) ∧
    (∀ v ∈ uIcc s t, ‖V v - V s - ∫ r in s..v, f r‖ ≤ Y)

namespace Response
variable {k₁ : ℝ → ℝ} {X₁ V₁ : ℝ → PhasePoint}
    (resp : Response s t k₁ X₁ V₁ Y₀)
    (len : |t-s| ≤ 1) (c : 0 ≤ C) (y₀ : 0 ≤ Y₀)

include resp in
lemma drift (v : ∀ u ∈ uIcc s t, ‖V₁ u‖ ≤ M) :
    ‖X₁ t - X₁ s‖ ≤ M * |t-s| := by
  rw [resp.2.2.2.1 _ left_mem_uIcc _ right_mem_uIcc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => v u (uIoc_subset_uIcc hu)

include resp len c y₀ in
lemma response (m₁ : ∫ u in uIcc s t, |u-τ| * k₁ u ≤ C) :
    let W := ‖V₁ s‖+Y₀
    (X₁ s = 0 → τ = s → ∀ u ∈ uIcc s t, ‖V₁ u‖ ≤ Coordinates.gain C * W) ∧
    (∀ u ∈ uIcc s t, ‖V₁ u‖ ≤ multiplier C * (1+∫ u in uIcc s t, k₁ u) * (W+‖X₁ s‖)) := by
  obtain ⟨i,l,m,wx,f,j,force,rest⟩ := resp
  let g := fun v => V₁ v - V₁ s - ∫ r in s..v, f r
  have wv (v) : V₁ v = V₁ s + (g v - g s) + ∫ r in s..v, f r := by
    unfold g; simp; abel
  have v (v) (hv : v ∈ uIcc s t) : ‖V₁ s‖ + ‖g v - g s‖ ≤ ‖V₁ s‖+Y₀ := by
    simpa [g] using rest v hv
  have y₀' := add_nonneg (norm_nonneg (V₁ s)) y₀
  rcases le_total s t with d|d
  · rw [uIcc_of_le d] at m wx force v m₁ ⊢
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le d] at m₁ ⊢
    have q := first_moment_estimate_forward d ((le_abs_self _).trans len) c y₀'
      i j l m wx (fun v _ => wv v) force v
    refine ⟨fun a b => ?_,(q.2 τ m₁).1⟩
    subst τ
    simpa only [a,norm_zero,mul_zero,add_zero,Coordinates.gain] using (q.1 m₁).1
  rw [uIcc_of_ge d] at m wx force v m₁ ⊢
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le d] at m₁ ⊢
  rw [abs_sub_comm] at len
  have q := first_moment_estimate_backward d ((le_abs_self _).trans len) c y₀'
    i.symm j.symm l.symm m wx (fun v _ => wv v) force v
  refine ⟨fun a b => ?_,(q.2 τ m₁).1⟩
  subst τ
  simpa only [a,norm_zero,mul_zero,add_zero,Coordinates.gain] using (q.1 m₁).1
end Response

end
end CoulombR3.Section3.Anchor
