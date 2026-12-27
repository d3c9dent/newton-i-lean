import CoulombR3.Section3.JoinedOmitted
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


def ends (w : Fin 2 → V × V) (i : Fin 2) := s((w i).1,(w i).2)

structure Extra (D : SimpleGraph V) (f : Fin 2 → V × V) : Prop where
  out : ∀ i, ends f i ∉ D.edgeSet
  ne : ∀ i, (f i).1 ≠ (f i).2
  inj : Injective (ends f)

lemma Channels.extra (h : Channels a w₂) : Extra (twig a.q a.J) w₂ := by
  refine ⟨fun i m => (h.good i).2 ((mem_edgeSet _).mp m).2,fun i => (h.good i).1.ne,?_⟩
  exact fun i j e => h.different (congrArg (Sym2.map (code a)) e)

def raised (D : SimpleGraph V) (f : Fin 2 → V × V) :=
  D ⊔ fromEdgeSet (Set.range (ends f))

lemma sub_raised (D : SimpleGraph V) (f : Fin 2 → V × V) : D ≤ raised D f := le_sup_left

lemma Extra.mem (h : Extra D f) (i : Fin 2) : ends f i ∈ (raised D f).edgeSet :=
  Or.inr ((fromEdgeSet_adj _).mpr ⟨⟨i,rfl⟩,h.ne i⟩)

lemma Channels.le (h : Channels a w₂) : raised (twig a.q a.J) w₂ ≤ a.J.coe := by
  intro x y adj
  rcases adj with z | z
  · exact z.1
  obtain ⟨i,e⟩ := ((fromEdgeSet_adj _).mp z).1
  exact (mem_edgeSet a.J.coe).mp (e ▸ (show ends w₂ i ∈ a.J.coe.edgeSet from (h.good i).1))

def limbs (u : Layout D I) : Slots D I where
  edge := u.edge
  inj := fun _ _ e => (u.index.trans
    (lane u.tree u.root u.root)).injective (Subtype.ext e)
  full := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    constructor
    · intro m
      obtain ⟨i,hi⟩ := (u.index.trans (lane u.tree u.root u.root)).surjective ⟨e,m⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
    rintro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact u.edge_mem i

lemma Slots.card (h : Slots G I) : G.edgeFinset.card = Fintype.card I := by
  rw [h.full,Finset.card_image_of_injective _ h.inj,Finset.card_univ]

end Paper

end
end CoulombR3.Section3.TwoChords
