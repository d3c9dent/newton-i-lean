import CoulombR3.Section3.AnchorClocks
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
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


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}

namespace Frame
variable (h : Frame D I)

variable {φ : V → Fin n} {m₁ : Bool} {D₁ : ℝ}

lemma plant_congr {p' : I → RoughPin} (eq : ∀ j, j ≠ h.slot → p j = p' j)
    (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair) (y : V) :
    h.plant B L X p y = h.plant B L X p' y := by
  induction y using WellFounded.induction (measure (D.dist h.left)).wf with
  | h y ih =>
    conv_lhs => rw [plant]
    conv_rhs => rw [plant]
    by_cases u : h.free y
    · have v := (h.free_iff (h.idx y)).mp (by rw [h.out_idx u.1];exact u)
      have b : D.dist h.left (h.pred y) < D.dist h.left y := (h.below y u.1).le
      simp only [dite_eq_left u,eq _ v,ih _ b]
    simp only [dite_eq_right u]

def launch (mode : Bool) (y : Input h.slot) := if mode then 0 else pin y.1.1
def bundle (y : Input h.slot) := merge h.slot y.1 y.2.2
def travel (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (L : RoughSpatialField) (n : ℕ) (mode : Bool) (y : Input h.slot) :=
  h.walk B L (follow B n (sourceCap B r U) (h.launch mode y) y.2.1) (h.bundle y)

lemma bundle_m : Measurable h.bundle :=
  merge_m measurable_fst measurable_snd.snd
lemma launch_m (mode : Bool) : Measurable (h.launch mode) := by
  change Measurable (fun y => h.launch mode y)
  unfold launch pin
  split_ifs;exact measurable_const;exact measurable_fst.fst.max measurable_const

lemma travel_m (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (L : RoughSpatialField) (n : ℕ) (mode : Bool) (i : V)
    {u : Input h.slot → ℝ} (m : Measurable u) :
    Measurable (fun y => h.travel r B U L n mode y i (u y)) :=
  h.walk_m B L (moves _ _ _ (h.launch_m _) measurable_snd.fst) h.bundle_m _ m

lemma recover {y : Input h.slot} (eq : ∀ j : Others h.slot, y.2.2 j = p j.val)
    (init : y.2.1 = x) (s₁ : h.launch m₁ y = s) (i : V) (t : ℝ) :
    h.travel r B U L n m₁ y i t =
      h.walk B L (follow B n (sourceCap B r U) s x) p i t := by
  have a : ∀ j, j ≠ h.slot → h.bundle y j = p j := by
    intro j m
    exact (merge_other _ _ _ ⟨j,m⟩).trans (eq ⟨j,m⟩)
  rw [travel,init,s₁,walk,walk,h.plant_congr a]
end Frame

end
end CoulombR3.Section3.Anchor
