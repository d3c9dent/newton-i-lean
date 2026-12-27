import NewtonI.Chord.Exceptional

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {π₁ : Tariff} {l : ℕ} {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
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

lemma closeTo_paid (law : Laws h π₁ B l μ) (i : Others h.slot) (k : Target h) :
    Paid h μ (windowsFee π₁ B l * ENNReal.ofReal δ) (closeTo h δ i k) := by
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

def badCost (π₁ : Tariff) (B : Coarse.Kit) (δ u₁ : ℝ) (l : ℕ) :=
  (l:ℝ≥0∞)*(speedFee π₁ B l * ENNReal.ofReal (u₁^2) +
    ((l+2:ℕ):ℝ≥0∞)*(windowsFee π₁ B l * ENNReal.ofReal δ))

lemma remove_paid (law : Laws h π₁ B l μ) (p : 0 < u₁) :
    Paid h μ (badCost π₁ B δ u₁ l) (remove h δ u₁) := by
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
end NewtonI.Chord
