import NewtonI.Joined.Graphs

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
def TreeReport {a : Route r H} {G₁ : SimpleGraph a.J.verts} (s₂ : Slots G₁ (I ⊕ Fin 2))
    (P : Trial A) (F : PriceData) (B : Coarse.Kit)
    (Y₂ : a.J.verts → ℝ → PhasePoint) (ρ : I → RoughPin → ℝ≥0∞) (p : I → RoughPin) :=
  ∀ i, (p i).1 ∈ Icc (-B.Tbar) P.P.s ∧
    MarkedAt P (code a) (zoom F) Y₂ (p i).1 (ρ i (p i)) (trunk A F)
      (s₂.edge (.inl i))

include env chan in
lemma both
    (right : RightGraph a L₁ B P G₁ S₁ apex Y₂)
    (addr : ∀ j, s₂.edge (.inr j) = ends w₂ j)
    (q₁ : TreeReport s₂ P F B Y₂ ρ p₂)
    {u : Fin 2 → ℝ} (nj : joint P a w₂ u ≠ 0) :
    Sheet s₂ P (code a) B (zoom F) Y₂ (Sum.elim (clocks p₂) u)
      (Sum.elim (fun i => ρ i (p₂ i)) (fun j => timeCharge P a (w₂ j) (u j)))
      (Sum.elim (fun _ => trunk A F) (fun _ => cost A F bg μ)) := by
  have x (j : Fin 2) : u j ∈ Icc (-B.Tbar) P.P.s ∧ MarkedAt P (code a) (zoom F)
      Y₂ (u j) (timeCharge P a (w₂ j) (u j)) (cost A F bg μ)
      (s₂.edge (.inr j)) := by
    have y := s₂.mem (.inr j)
    rw [addr,SimpleGraph.mem_edgeFinset] at y
    obtain ⟨f,h,m⟩ := right.test (w₂ j).1 (w₂ j).2 y
    rw [addr]
    exact env.receipt (chan.good j) (joint_ne nj j) h m right.paths
  constructor
  · rintro (i|j)
    · exact (q₁ i).1
    exact (x j).1
  rintro (i|j)
  · exact (q₁ i).2
  exact (x j).2

end
end NewtonI.TwoChords.Paper
