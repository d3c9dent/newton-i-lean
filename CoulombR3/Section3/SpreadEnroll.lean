import CoulombR3.Section3.SpreadMaximum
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


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

def marked (H : Full n) : Mode H → Option (Sym2 (Fin n))
  | .plain => none
  | .specified J _ p => p.map (onEdges J)

variable {𝓕 : VelocityTest.Plan r n i}
lemma enroll_cut (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ Y.edgeSet) (wm : e₀ ∈ S₀) (lic : Licensed r U P B A)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ Y) (idx : Fin i)
    (apply₀ : ∀ {H : Full n} (a : Route r H), a.J.map H.hom = Y → removed a = selectCut r U B hn hc e₀ →
      a.Compatible B U A ε D₀ Z b₀ k hn hc →
      (𝓕 a idx).Costs B U A θ ∧ (𝓕 a idx).Captures B U bM d Z A k b hn hc 1) :
    (file 𝓕 B U A θ).Admits B U bM d ε D₀ Z A b₀ η k b hn hc := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => Y,fun _ _ => some (),by simp,?_⟩
  rintro ⟨⟩
  refine ⟨⟨I₀,g⟩,fun H le => ⟨idx,rfl,?_⟩⟩
  intro _
  obtain ⟨x,h⟩ := g.done.2.2.2.1.nonempty
  let ξ : (Y.comap H.hom).verts := ⟨⟨x,le.1 h⟩,h⟩
  obtain ⟨cut,allow,sel⟩ := lift_cut (J:=Y.comap H.hom) cy (by rw [within le];exact sub) wm lic
  refine ⟨ξ,cut,allow,?_⟩
  intro a e vc
  have m : a.J.map H.hom = Y := by rw [(Mode.specified.inj e).1,within le]
  have u : removed a = selectCut r U B hn hc e₀ :=
    (congrArg (marked H) e).trans sel
  obtain ⟨c,z⟩ := apply₀ a m u vc
  change (VelocityTest.safe (𝓕 a idx) B U A θ).Captures _ _ _ _ _ _ _ _ _ _ _
  rw [VelocityTest.safe,ite_eq_left c]
  exact z


end
end CoulombR3.Section3.Spread
