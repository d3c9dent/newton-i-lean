import CoulombR3.Section3.JoinedExtra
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


namespace Extra
variable (h : Extra D f) (u : Layout D I)

def slots (h : Extra D f) (u : Layout D I) : Slots (raised D f) (I ⊕ Fin 2) where
  edge := Sum.elim u.edge (ends f)
  inj := by
    rintro (i | i) (j | j) m
    · exact congrArg Sum.inl ((limbs u).inj m)
    · change u.edge i = ends f j at m
      exact (h.out j (m ▸ u.edge_mem i)).elim
    · change ends f i = u.edge j at m
      exact (h.out i (m.symm ▸ u.edge_mem j)).elim
    exact congrArg Sum.inr (h.inj m)
  full := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    constructor
    · induction e using Sym2.ind with
      | _ x y =>
        intro a
        rcases a with s | s
        · obtain ⟨i,eq⟩ := (limbs u).pick (e:=s(x,y)) (SimpleGraph.mem_edgeFinset.mpr s)
          exact Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,eq⟩
        obtain ⟨i,eq⟩ := ((fromEdgeSet_adj _).mp s).1
        exact Finset.mem_image.mpr ⟨.inr i,Finset.mem_univ _,eq⟩
    intro m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    cases i with
    | inl i => exact edgeSet_mono (sub_raised _ _) (u.edge_mem i)
    | inr i => exact h.mem i

include h in
lemma twice (u : Layout D I) : Twice (raised D f) := by
  refine ⟨u.tree.connected.mono (sub_raised _ _),?_⟩
  rw [(h.slots u).card,Fintype.card_sum,Fintype.card_fin,
    ← u.tree.card_edgeFinset,(limbs u).card]

end Extra
end Paper

end
end CoulombR3.Section3.TwoChords
