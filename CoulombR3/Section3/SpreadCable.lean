import CoulombR3.Section3.SpreadRetained
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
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
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

lemma cable (p : G.Walk u v) (f : V → R3)
    (step : ∀ y z, s(y,z) ∈ p.edges → ‖f y - f z‖ ≤ W) :
    ‖f u - f v‖ ≤ p.length*W := by
  induction p with
  | nil => simp
  | @cons i j k h p ih =>
    have l := step i j (by simp)
    have r := ih (fun y z m => step y z (by simp [m]))
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f j) _).trans (add_le_add l r)

lemma step_close {f g : ℝ → R3}
    (v₁ : ‖f t - f s‖ ≤ W) (v₂ : ‖g t - g s‖ ≤ W)
    (v₃ : ‖f s - g s‖ ≤ R) :
    ‖f t - g t‖ ≤ W+R+W := by
  have p := norm_sub_le_norm_sub_add_norm_sub (f t) (f s) (g s)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g s) _).trans
    (add_le_add (p.trans (add_le_add v₁ v₃)) ((norm_sub_rev ..).le.trans v₂))

lemma orient_step {f : V → R3}
    (step : ∀ y (h : 0 < G.dist o y), s(y,treeParent G tree o y h) ∈ (treePath _ tree u v).edges →
      ‖f y - f (treeParent G tree o y h)‖ ≤ W)
    (y z : V) (m : s(y,z) ∈ (treePath _ tree u v).edges) :
    ‖f y - f z‖ ≤ W := by
  have e : G.Adj y z := Walk.edges_subset_edgeSet _ m
  have k (i j : V) (adj : G.Adj i j) (a : G.dist o i = G.dist o j + 1)
      (p : s(i,j) ∈ (treePath _ tree u v).edges) : ‖f i - f j‖ ≤ W := by
    have h : 0 < G.dist o i := by omega
    have w := (stem_unique tree o o adj a).2
    rw [first_stem h] at w
    have d := step i h
    rw [w] at d
    exact d p
  rcases tree.dist_eq_dist_add_one_of_adj o e with l|l
  · exact k _ _ e l m
  rw [norm_sub_rev]
  exact k _ _ e.symm l (by rwa [Sym2.eq_swap])

end
end CoulombR3.Section3.Spread
