import NewtonI.Joined.Setting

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

open NewtonI.Timing
open NewtonI.Seed (Pass Guard subgraph Picture Badge Bid Timer)
open NewtonI.Anchor (Mount wallet mu₀ iota)
open NewtonI.Spread (Exposure edge_time Support_of_hit)
open NewtonI.Tree (PriceData priceData)
open scoped Sym2
variable {p₂ : I → RoughPin} {Y₂ : a.J.verts → ℝ → PhasePoint}
  {G₁ : SimpleGraph a.J.verts} {S₁ : Finset a.J.verts} {h : Mount a}
  {s₂ : Slots G₁ (I ⊕ Fin 2)} {F : PriceData}
  {L₁ : Level A.n (zoom F) μ C} {apex : Option (Physical.Edge A.n)}
  {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {a' b' : ℝ} [Short B]

variable (env : Setting a P ch C₀ F B μ C apex)
    (chan : Channels a w₂)

namespace Setting
include env

lemma endpoint : P.P.s ≤ B.T := P.P.duration.trans_eq env.stop

lemma receipt (v : loose a pair) {t : ℝ} {e : Physical.Edge A.n}
    (nz : timeCharge P a pair t ≠ 0) (nm : Timing.key e = side a pair)
    (not_h : some e ≠ apex) (m : Allowed a B P μ Y₂) :
    t ∈ Icc (-B.Tbar) P.P.s ∧ MarkedAt P (code a) (zoom F) Y₂ t
      (timeCharge P a pair t) (cost A F bg μ) s(pair.1,pair.2) := by
  have j : side a pair ∈ (a.J.map H.hom).edgeSet :=
    show (a.J.map H.hom).Adj (code a pair.1) (code a pair.2) from ⟨_,_,v.1,rfl,rfl⟩
  have z := env.field.edge e (.inl (Residence.touch nm (code_mem a _) (code_mem a _)).1) not_h
  have tt := (edge_time P env.back env.stop _ _ (Support_of_hit nz)).1
  exact ⟨tt,_,_,rfl,chord env.exp env.field.room v nz nm (env.floor _ j) z (m _) (m _) tt⟩

end Setting

lemma code_inj (a : Route r H) : Injective (code a) :=
  fun _ _ m => Subtype.ext (Subtype.ext m)

lemma basic_graph (env : Setting a P ch C₀ F B μ C none)
    (m : Allowed a B P μ Y₂) :
    RightGraph a L₁ B P G₁ S₁ none Y₂ := by
  refine ⟨Residence.l_pairkernel env.field env.fee env.band,code_inj a,code_mem a,?_,?_,?_,m⟩
  · intro _ _ _ u; cases u
  · intro x y e
    exact ⟨_,Timing.key_make ((code_inj a).ne e.ne),by simp⟩
  intro _ _ u; cases u

lemma marked_name (att : h.Attached e) :
    Sym2.map (code a) (h.layout.edge h.slot) = Timing.key e := by
  rw [h.names]
  change s(code a h.left,code a h.right) = _
  rw [att.1,att.2];rfl

lemma fixed_graph (env : Setting a P ch C₀ F B μ C (some e))
    (att : h.Attached e) (rule : L₁.direct = true → Residence.FirstRange P e)
    (m : Allowed a B P μ Y₂) :
    RightGraph a L₁ B P (dropOne h.toFrame w₂) (sites h.toFrame) (some e) Y₂ := by
  refine ⟨Residence.l_pairkernel env.field env.fee env.band,code_inj a,code_mem a,?_,?_,?_,m⟩
  · intro i a₀ g u
    obtain rfl := Option.some.inj u
    rw [←att.1,←att.2]
    have v := (site_iff _ _).mp a₀
    exact ⟨(code_inj _).ne v.1,(code_inj _).ne v.2⟩
  · intro x y adj
    have nm := Timing.key_make ((code_inj a).ne adj.ne)
    refine ⟨_,nm,?_⟩
    intro u
    rw [Option.some.inj u] at nm
    exact (deleteEdges_adj.mp adj).2
      (Sym2.map.injective (code_inj a) (nm.symm.trans (marked_name att).symm))
  intro d g u
  rw [←Option.some.inj u];exact rule d

lemma fixed_at (att : h.Attached e) (qp : 0 < Q)
    (up : P.G.Q e ≤ Q) (dw : Q ≤ 2*P.G.Q e) (c : C/Q ≤ L₁.fixed) :
    Fixed L₁ P (sites h.toFrame) (some e) (code a) := by
  refine ⟨fun x xx y yy ne => ⟨e,rfl,Q,qp,up,dw,c,?_⟩⟩
  have z := congrArg (Sym2.map (code a)) (anchored xx yy ne)
  exact ((marked_name att).symm.trans z.symm)

end
end NewtonI.TwoChords.Paper
