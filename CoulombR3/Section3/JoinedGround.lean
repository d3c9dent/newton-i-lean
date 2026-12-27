import CoulombR3.Section3.JoinedDrop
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


lemma off (m : x₀ ∉ sites g) : x₀ = g.left ∨ x₀ = g.right := by
  by_contra! z
  exact m ((site_iff g _).mpr z)

lemma anchored (xx : x₀ ∉ sites g) (yy : y₀ ∉ sites g) (ne : x₀ ≠ y₀) :
    s(x₀,y₀) = g.layout.edge g.slot := by
  rw [g.names]
  rcases off xx with rfl|rfl <;> rcases off yy with rfl|rfl <;>
    first | rfl | exact Sym2.eq_swap (a:=g.right) (b:=g.left) | exact False.elim (ne rfl)

lemma fixed_two (g : Frame D I) (G : SimpleGraph V) : (live G (sites g)).card ≤ 2 := by
  have e : live G (sites g) ⊆ {g.left,g.right} := by
    intro x m
    simpa only [Finset.mem_insert,Finset.mem_singleton] using off (mem_live.mp m).1
  exact (Finset.card_le_card e).trans_eq (Finset.card_pair g.ne)

lemma sites_card (g : Frame D I) :
    (sites g).card = Fintype.card (Others g.slot) :=
  (Fintype.card_coe _).symm.trans (Fintype.card_congr (place g).symm)

theorem Extra.ground (h : Extra D f) (g : Frame D I) :
    Rooted (dropOne g f) (sites g) 2 := by
  refine ⟨?_,?_,?_⟩
  · intro T m n
    have k : g.left ∉ sites g := by simp [site_iff,Frame.free]
    obtain ⟨x,b,y,c,a⟩ := grounded g.layout.tree.connected k T m n
    refine ⟨x,b,y,c,deleteEdges_adj.mpr ⟨sub_raised _ _ a,?_⟩⟩
    have z := (site_iff g _).mp (m b)
    rw [g.names,Set.mem_singleton_iff]
    exact fun e => (Sym2.eq_iff.mp e).elim (fun u => z.1 u.1) (fun u => z.2 u.1)
  · intro x y adj
    by_contra! bad
    exact (deleteEdges_adj.mp adj).2 (anchored bad.1 bad.2 adj.ne)
  rw [(h.leftSlots g).card,Fintype.card_sum,Fintype.card_fin,sites_card]

end Paper

end
end CoulombR3.Section3.TwoChords
