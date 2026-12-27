import NewtonI.Chord.Squeeze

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
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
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

open CoulombR3.Section3.Anchor (pay)
variable {k₀ : ℝ}
open NewtonI.Seed (mu₁)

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

structure Simulation (B : Coarse.Kit) (W C H₁ Q T N : ℝ)
    (p : I → RoughPin) (f : V → ℝ → PhasePoint) : Prop where
  fits : T ≤ B.T
  low : N^(-(1/3:ℝ)) ≤ Q
  wires : ∀ i, i ≠ h.slot → (p i).1 ∈ B.interval
  bounded : ∀ x, Limited B W (f x)
  size : ∀ x y, ¬h.free x → ¬h.free y → x ≠ y → ∀ s ∈ Icc 0 T,
    ‖(f x s).2 - (f y s).2‖ ≤ H₁*Q + 2*thin N
  sep : ∀ i, i ≠ h.slot → (p i).1 ∈ Icc 0 T → ∀ x y, ¬h.free x → ¬h.free y → x ≠ y →
    Q*gap N ≤ C*(‖(f x (p i).1).1-(f y (p i).1).1‖ + 2*thin N)

variable {f : V → ℝ → PhasePoint}

lemma Simulation.time (z : Simulation h B W C H₁ Q T N p f) (g : h.free x) :
    tick h p x ∈ B.interval := z.wires _ (idx_ne h g)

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

lemma seek (ht : t ∈ Icc 0 B.T) (hs : s ∈ B.interval) : |t-s| ≤ allowance δ x x := by
  rw [allowance,ite_eq_left rfl,abs_le]
  constructor <;> linarith [ht.1,ht.2,hs.1,hs.2,shortTime B,B.span]
end Pivot

end
end NewtonI.Chord
