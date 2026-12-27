import CoulombR3.Section3.JoinedChoose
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


lemma Extra.loop (h : Extra D f) (tree : D.IsTree) (i : Fin 2) :
    loopSet (raised D f) (ringOf tree (ends f i)) := by
  let x := (f i).1
  let y := (f i).2
  let p := treePath D tree x y
  have e : s(y,x) ∉ p.edges := by
    rw [Sym2.eq_swap (a:=y) (b:=x)]
    exact fun m => h.out i (p.edges_subset_edgeSet m)
  have m : (raised D f).Adj x y := h.mem i
  let q := Walk.cons m.symm (p.mapLe (sub_raised D f))
  have c : q.IsCycle :=
    (Walk.cons_isCycle_iff ..).mpr ⟨(treePath_isPath _ _ _ _).mapLe (sub_raised _ _),
      by rw [Walk.edges_mapLe_eq_edges]; exact e⟩
  refine ⟨_,q,c,?_⟩
  change ringOf tree s(x,y) = _
  rw [ring_mk]
  simp only [q,Walk.edges_cons,Walk.edges_mapLe_eq_edges,List.toFinset_cons,Sym2.eq_swap (a:=y) (b:=x)]
  ext z; simp [p]

lemma ring_wide {tree : D.IsTree} {e₀ : Sym2 V} {τ τ' : Sym2 V → ℝ}
    (eq : ∀ e ∈ ringOf tree e₀, τ' e = τ e)
    (b : d ≤ Spread.width tree τ e₀) : Wide (ringOf tree e₀) τ' d := by
  have z : (ringOf tree e₀).Nonempty := ⟨_,self_mem ..⟩
  obtain ⟨i,m,v⟩ := Finset.exists_mem_eq_sup' z τ
  obtain ⟨j,n,u⟩ := Finset.exists_mem_eq_inf' z τ
  refine ⟨i,m,j,n,?_⟩
  rw [eq _ m,eq _ n]
  unfold Spread.width rightTime leftTime at b
  rw [v,u] at b
  exact b.trans (le_abs_self _)

lemma Slots.wide {tree : D.IsTree} {e₀ : Sym2 V} {τ : Sym2 V → ℝ}
    {t : I → ℝ} {z : Fin 2 → ℝ}
    (h : Slots G (I ⊕ Fin 2)) (c : loopSet G (ringOf tree e₀))
    (ft : ∀ i, t i = τ (h.edge (.inl i))) (fz : ∀ i, z i = τ (h.edge (.inr i)))
    (b : d ≤ Spread.width tree τ e₀) : Wide (ringOf tree e₀) (h.allTimes t z) d := by
  refine ring_wide ?_ b
  intro e m
  obtain ⟨_,p,_,eq⟩ := c
  rw [eq] at m
  obtain ⟨i,rfl⟩ := h.pick (SimpleGraph.mem_edgeFinset.mpr
    (p.edges_subset_edgeSet (by simpa using m)))
  cases i with
  | inl i => exact (h.at_tree ..).trans (ft _)
  | inr i => exact (h.at_chord ..).trans (fz _)

end Paper

end
end CoulombR3.Section3.TwoChords
