import CoulombR3.Section3.AnchorOffer
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

def Same (v : V) (p p' : I → RoughPin) := ∀ j, j ≠ h.idx v → p j = p' j

def Quiet (v w : V) : Prop :=
  ∀ (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p p' : I → RoughPin), Same h v p p' → h.plant B L X p w = h.plant B L X p' w

lemma Quiet.walk (e : Quiet h v w) (s : Same h v p p') (t : ℝ) :
    h.walk B L X p w t = h.walk B L X p' w t := by
  rw [Frame.walk,e B L X p p' s];rfl

lemma ends (w : V) (g : ¬h.free w) : Quiet h v w := by
  intro B L X p p' _
  conv_lhs => rw [Frame.plant,dite_eq_right g]
  conv_rhs => rw [Frame.plant,dite_eq_right g]

lemma diff (m : h.free v) (b : h.free w) (ne : v ≠ w) : h.idx v ≠ h.idx w :=
  fun e => ne ((h.out_idx m.1).symm.trans ((congrArg h.out e).trans (h.out_idx b.1)))

lemma previous (m : h.free v) (b : h.free w) (ne : v ≠ w) (c : Quiet h v (h.pred w)) :
    Quiet h v w := by
  intro B L X p p' s
  have eq := s _ (diff h m b ne).symm
  conv_lhs => rw [Frame.plant,dite_eq_left b]
  conv_rhs => rw [Frame.plant,dite_eq_left b]
  simp only [eq,c _ _ _ p p' s]

lemma low (m : h.free v) (d : D.dist h.left w ≤ D.dist h.left v) (ne : v ≠ w) :
    Quiet h v w := by
  induction w using WellFounded.induction (measure (D.dist h.left)).wf with
  | h w ih =>
    by_cases b : h.free w
    · have t : D.dist h.left (h.pred w) < D.dist h.left w := (h.below w b.1).le
      exact previous h m b ne (ih _ t (t.le.trans d)
        (fun e => (t.trans_le d).ne (congrArg (D.dist h.left) e.symm)))
    exact ends h w b

lemma parent (m : h.free v) : Quiet h v (h.pred v) := by
  have t : D.dist h.left (h.pred v) < D.dist h.left v := (h.below v m.1).le
  exact low h m t.le (fun e => t.ne (congrArg (D.dist h.left) e.symm))

lemma idx_ne (b : h.free w) : h.idx w ≠ h.slot := by
  apply (h.free_iff _).mp;rw [h.out_idx b.1];exact b

def ticket (w : V) (b : h.free w) : Others h.slot := ⟨h.idx w,idx_ne h b⟩

lemma ticket_ne (m : h.free v) (b : h.free w) (ne : v ≠ w) : ticket h v m ≠ ticket h w b :=
  fun e => diff h m b ne (congrArg Subtype.val e)
end Pivot

end
end CoulombR3.Section3.OneChord
