import NewtonI.Joined.Slots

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

def leftSlots (h : Extra D f) (g : Frame D I) :
    Slots (dropOne g f) (Others g.slot ⊕ Fin 2) where
  edge := (slots h g.layout).edge ∘ liftIndex g
  inj := (slots h g.layout).inj.comp (lift_inj g)
  full := by
    let b := slots h g.layout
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

end
end NewtonI.TwoChords.Paper
