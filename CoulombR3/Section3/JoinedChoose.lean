import CoulombR3.Section3.JoinedGround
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


variable (rk : 2 ≤ graphNullity (a.J.map H.hom).coe)

include rk in
lemma another (z : Sym2 a.J.verts) :
    ∃ i, loose a i ∧ side a i ≠ Sym2.map (code a) z := by
  have u := rk
  rw [← rank_map _ a.conn,graphNullity,card_connectedComponent_eq_one_iff.mpr a.conn.coe,
    Nat.card_eq_fintype_card,←a.twigs.card_edgeFinset] at u
  have e : a.J.coe.edgeSet.ncard = a.J.coe.edgeFinset.card := by
    rw [← a.J.coe.card_edgeSet,Set.fintypeCard_eq_ncard]
  rw [e] at u
  have d : (insert z (twig a.q a.J).edgeFinset).card < a.J.coe.edgeFinset.card :=
    lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega)
  obtain ⟨e,m,p⟩ := Finset.exists_mem_notMem_of_card_lt_card d
  rw [SimpleGraph.mem_edgeFinset] at m
  simp only [Finset.mem_insert,not_or,SimpleGraph.mem_edgeFinset] at p
  induction e using Sym2.ind with
  | _ x y =>
    exact ⟨(x,y),⟨m,fun b => p.2 ⟨m,b⟩⟩, (injectE a.J).ne p.1⟩

include rk in
lemma choose_second (k : loose a pair) :
    ∃ w : Choices a, Channels a w ∧ w 0 = pair := by
  obtain ⟨u,m,b⟩ := another rk s(pair.1,pair.2)
  let w : Choices a := ![pair,u]
  refine ⟨w,⟨?_,?_⟩,rfl⟩
  · intro i
    fin_cases i
    · exact k
    exact m
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (b h.symm).elim
  · exact (b h).elim
  rfl

include rk in
lemma choose_two : ∃ w : Choices a, Channels a w := by
  obtain ⟨q,z,_⟩ := another rk s(a.entry,a.entry)
  obtain ⟨w,h,_⟩ := choose_second rk z
  exact ⟨w,h⟩

end Paper

end
end CoulombR3.Section3.TwoChords
