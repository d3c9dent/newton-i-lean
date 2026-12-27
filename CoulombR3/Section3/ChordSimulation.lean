import CoulombR3.Section3.ChordSqueeze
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

variable {H₁ Q D₁ D₂ : ℝ} {Z₁ Y₁ X₁ : ℝ → PhasePoint}

def Hit (N : ℝ) (a b : PhasePoint) :=
  ‖a.1-b.1‖ ≤ 3*broad N ∧ (floorV N/2 ≤ ‖a.2-b.2‖ → ‖a.1-b.1‖ ≤ 3*thin N)

lemma Hit.symm (e : Hit N z z') : Hit N z' z := by
  unfold Hit
  rw [norm_sub_rev,norm_sub_rev z'.2]
  exact e

def Sound (T : ℝ) (N : ℝ) (p : I → RoughPin) (x : V) :=
  tick h p x ∈ Icc 0 T ∧ ‖(p (h.idx x)).2.1‖ ≤ thin N

structure Simulation (B : ExtendedBackground) (W C H₁ Q T N : ℝ)
    (p : I → RoughPin) (f : V → ℝ → PhasePoint) : Prop where
  fits : T ≤ B.T
  low : N^(-(1/3:ℝ)) ≤ Q
  wires : ∀ i, i ≠ h.slot → (p i).1 ∈ Kick.span B
  bounded : ∀ x, Limited B W (f x)
  size : ∀ x y, ¬h.free x → ¬h.free y → x ≠ y → ∀ s ∈ Icc 0 T,
    ‖(f x s).2 - (f y s).2‖ ≤ H₁*Q + 2*thin N
  sep : ∀ i, i ≠ h.slot → (p i).1 ∈ Icc 0 T → ∀ x y, ¬h.free x → ¬h.free y → x ≠ y →
    Q*gap N ≤ C*(‖(f x (p i).1).1-(f y (p i).1).1‖ + 2*thin N)

variable {f : V → ℝ → PhasePoint}

lemma Simulation.time (z : Simulation h B W C H₁ Q T N p f) (g : h.free x) :
    tick h p x ∈ Kick.span B := z.wires _ (idx_ne h g)

lemma Simulation.steps (_z : Simulation h B W C H₁ Q T N (h.bundle o) (h.walk B L X (h.bundle o)))
    (q : Clear h (gap N) (floorV N) o) (g : h.free x)
    (paid : Sound h T N (h.bundle o) x) :
    let f := h.walk B L X (h.bundle o)
    let s := tick h (h.bundle o) x
    ‖(f x s).1-(f (h.pred x) s).1‖ ≤ thin N ∧
      floorV N ≤ ‖(f x s).2-(f (h.pred x) s).2‖ := by
  intro f s
  let i := h.idx x
  have u := paid.2
  have v := (q.2 i (idx_ne h g)).1.le
  have m : f x s - f (h.pred x) s = h.direct i (h.bundle o i).2 :=
    sub_eq_iff_eq_add'.mpr (h.step g ..)
  change ‖(f x s - f (h.pred x) s).1‖ ≤ _ ∧ _ ≤ ‖(f x s - f (h.pred x) s).2‖
  rw [m,Frame.direct]
  split
  · exact ⟨u,v⟩
  · simpa using And.intro u v

lemma Simulation.open_pin (z : Simulation h B W C H₁ Q T N p f) (g : h.free x) (δ : ℝ) :
    Open h B δ p x x := ⟨z.time h g,z.time h g,.inl rfl⟩

lemma seek (ht : t ∈ Icc 0 B.T) (hs : s ∈ Kick.span B) : |t-s| ≤ allowance δ x x := by
  rw [allowance,ite_eq_left rfl,abs_le]
  constructor <;> linarith [ht.1,ht.2,hs.1,hs.2,B.hT_le_one,B.hTbar_le]
end Pivot

end
end CoulombR3.Section3.OneChord
