import CoulombR3.Section3.JoinedRaise
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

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

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

open CoreGraph
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}


def dropOne (g : Frame D I) (f : Fin 2 → V × V) :=
  (raised D f).deleteEdges {g.layout.edge g.slot}

lemma drop_iff (g : Frame D I) (f : Fin 2 → V × V) (z : Sym2 V) :
    z ∈ (dropOne g f).edgeSet ↔ z ∈ (raised D f).edgeSet ∧ z ≠ g.layout.edge g.slot := by
  induction z using Sym2.ind with
  | _ x y => exact deleteEdges_adj

def liftIndex (g : Frame D I) : Others g.slot ⊕ Fin 2 → I ⊕ Fin 2 := Sum.map Subtype.val id

lemma lift_inj (g : Frame D I) : Injective (liftIndex g) := by
  rintro (i | i) (j | j) e <;> simp [liftIndex] at e
  · exact congrArg Sum.inl (Subtype.ext e)
  exact congrArg Sum.inr e

lemma lift_miss (g : Frame D I) (i : Others g.slot ⊕ Fin 2) :
    liftIndex g i ≠ Sum.inl g.slot := by
  cases i with
  | inl i => simpa [liftIndex] using i.property
  | inr i => simp [liftIndex]

def Extra.leftSlots (h : Extra D f) (g : Frame D I) :
    Slots (dropOne g f) (Others g.slot ⊕ Fin 2) where
  edge := (h.slots g.layout).edge ∘ liftIndex g
  inj := (h.slots g.layout).inj.comp (lift_inj g)
  full := by
    let b := h.slots g.layout
    ext e
    rw [SimpleGraph.mem_edgeFinset,drop_iff]
    constructor
    · rintro ⟨m,k⟩
      obtain ⟨i,rfl⟩ := b.pick (SimpleGraph.mem_edgeFinset.mpr m)
      cases i with
      | inl i =>
        have n : i ≠ g.slot := by intro l;subst i;exact k rfl
        exact Finset.mem_image.mpr ⟨.inl ⟨i,n⟩,Finset.mem_univ _,rfl⟩
      | inr i => exact Finset.mem_image.mpr ⟨.inr i,Finset.mem_univ _,rfl⟩
    intro t
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp t
    exact ⟨SimpleGraph.mem_edgeFinset.mp (b.mem (liftIndex g i)),
      b.inj.ne (lift_miss g i)⟩

end Paper

end
end CoulombR3.Section3.TwoChords
