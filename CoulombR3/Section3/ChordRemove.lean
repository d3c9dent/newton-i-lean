import CoulombR3.Section3.ChordExceptional
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

abbrev Target := Option (Option (Others h.slot))

def center (k : Target h) (o : Input h.slot) := match k with
  | none => (0 : ℝ)
  | some none => pin o.1.1
  | some (some i) => (o.2.2 i).1

lemma center_m (k : Target h) : Measurable (center h k) := by
  rcases k with _|(_|i)
  · exact measurable_const
  · exact measurable_fst.fst.max measurable_const
  · exact ((measurable_pi_apply i).comp measurable_snd.snd).fst

def closeTo (δ : ℝ) (i : Others h.slot) (k : Target h) : Set (Input h.slot) :=
  {o | k ≠ some (some i) ∧ |(o.2.2 i).1 - center h k o| ≤ δ}

lemma closeTo_paid (law : Laws h r B A n l μ) (i : Others h.slot) (k : Target h) :
    Paid h μ (windowsFee r B A n l * ENNReal.ofReal δ) (closeTo h δ i k) := by
  refine chargeTime h law i ?_ ?_
  · have mi : Measurable (fun o : Input h.slot => o.2.2 i) :=
      (measurable_pi_apply i).comp measurable_snd.snd
    exact (Known.const _).both (Known.le (mi.fst.sub (center_m h k)).abs measurable_const)
  intro j Y π
  refine ⟨center h k (j,Y,π),fun q a => ?_⟩
  have c : center h k (j,Y,update π i q) = center h k (j,Y,π) := by
    rcases k with _|(_|v)
    · rfl
    · rfl
    · exact congrArg Prod.fst (update_of_ne (show v ≠ i from fun e =>
        a.1 (congrArg (fun x => some (some x)) e)) ..)
  simpa only [c,update_self] using a.2

def remove (δ u₁ : ℝ) : Set (Input h.slot) :=
  ⋃ i, slowPin h u₁ i ∪ ⋃ k, closeTo h δ i k

def badCost (r : Coordinates.Range) (B : ExtendedBackground) (A δ u₁ : ℝ) (n l : ℕ) :=
  (l:ℝ≥0∞)*(speedFee r B A n l * ENNReal.ofReal (u₁^2) +
    ((l+2:ℕ):ℝ≥0∞)*(windowsFee r B A n l * ENNReal.ofReal δ))

lemma remove_paid (law : Laws h r B A n l μ) (p : 0 < u₁) :
    Paid h μ (badCost r B A δ u₁ n l) (remove h δ u₁) := by
  have c : Fintype.card (Target h) ≤ l+2 := by
    simpa only [Target,Fintype.card_option,Nat.add_assoc] using Nat.add_le_add_right law.1 2
  exact Paid.join h law.1 fun i => Paid.union h (chargeSpeed h law i p)
    (Paid.join h c (closeTo_paid h law i))

def Clear (δ u₁ : ℝ) (o : Input h.slot) :=
  Apart h δ (h.bundle o) ∧ ∀ i, i ≠ h.slot →
    u₁ < ‖(h.bundle o i).2.2‖ ∧ δ < |(h.bundle o i).1| ∧ δ < |(h.bundle o i).1-pin o.1.1|

lemma clear (e : o ∉ remove h δ u₁) : Clear h δ u₁ o := by
  have f (i : Others h.slot) := mt (mem_iUnion_of_mem i) e
  have c (i : Others h.slot) (k : Target h) (ne : k ≠ some (some i)) :
      δ < |(o.2.2 i).1-center h k o| :=
    lt_of_not_ge fun b => f i (Or.inr (mem_iUnion_of_mem k (show o ∈ closeTo h δ i k from ⟨ne,b⟩)))
  have eq (i : Others h.slot) : h.bundle o i.val = o.2.2 i := merge_other .. 
  constructor
  · intro i j m q n
    rw [eq ⟨i,m⟩,eq ⟨j,q⟩]
    exact c _ (some (some ⟨j,q⟩)) (fun b => n (congrArg Subtype.val
      (Option.some.inj (Option.some.inj b))).symm)
  intro i m
  rw [eq ⟨i,m⟩]
  exact ⟨lt_of_not_ge fun b => f ⟨i,m⟩ (Or.inl b),
    by simpa [center] using c ⟨i,m⟩ none (by simp),c _ (some none) (by simp)⟩
end Pivot

end
end CoulombR3.Section3.OneChord
