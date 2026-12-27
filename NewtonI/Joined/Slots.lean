import NewtonI.Joined.Law
import NewtonI.Confirm.Site

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.TwoChords.Paper
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.TwoChords.Paper (Choices Channels ticks Slots marginal projection deposit excess deposit_ne two_prod)
open NewtonI.Spread (timeCharge timeCharge_m conditional Short)
variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : Physical.Edge A.n}
  {T : Set (Pins.Times A.n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}


open NewtonI.Anchor (Frame)
open NewtonI.Spread (Layout)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
open CoulombR3.Section3.TwoChords.Paper (Extra ends raised sub_raised clocks clocks_m)
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S₂ : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}
set_option maxHeartbeats 260000
def limbs (u : NewtonI.Spread.Layout D I) : Slots D I where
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


variable (h : CoulombR3.Section3.TwoChords.Paper.Extra D f) (u : NewtonI.Spread.Layout D I)

def slots (h : CoulombR3.Section3.TwoChords.Paper.Extra D f) (u : NewtonI.Spread.Layout D I) : Slots (raised D f) (I ⊕ Fin 2) where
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
lemma twice (u : NewtonI.Spread.Layout D I) : Twice (raised D f) := by
  refine ⟨u.tree.connected.mono (sub_raised _ _),?_⟩
  rw [(slots h u).card,Fintype.card_sum,Fintype.card_fin,
    ← u.tree.card_edgeFinset,(limbs u).card]

end
end NewtonI.TwoChords.Paper

