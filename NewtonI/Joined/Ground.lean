import NewtonI.Joined.Drop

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
lemma off (m : x₀ ∉ sites g) : x₀ = g.left ∨ x₀ = g.right := by
  by_contra! z
  exact m ((site_iff g _).mpr z)

lemma anchored (xx : x₀ ∉ sites g) (yy : y₀ ∉ sites g) (ne : x₀ ≠ y₀) :
    s(x₀,y₀) = g.layout.edge g.slot := by
  rw [g.names]
  rcases off xx with rfl|rfl <;> rcases off yy with rfl|rfl <;>
    first | rfl | exact Sym2.eq_swap (a:=g.right) (b:=g.left) | exact False.elim (ne rfl)

lemma fixed_two (g : Frame D I) (G : SimpleGraph V) : (CoulombR3.Section3.TwoChords.CoreGraph.live G (sites g)).card ≤ 2 := by
  have e : CoulombR3.Section3.TwoChords.CoreGraph.live G (sites g) ⊆ {g.left,g.right} := by
    intro x m
    simpa only [Finset.mem_insert,Finset.mem_singleton] using off (mem_live.mp m).1
  exact (Finset.card_le_card e).trans_eq (Finset.card_pair g.ne)

lemma sites_card (g : Frame D I) :
    (sites g).card = Fintype.card (Others g.slot) :=
  (Fintype.card_coe _).symm.trans (Fintype.card_congr (place g).symm)

theorem ground (h : Extra D f) (g : Frame D I) :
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
  rw [(leftSlots h g).card,Fintype.card_sum,Fintype.card_fin,sites_card]

end
end NewtonI.TwoChords.Paper
