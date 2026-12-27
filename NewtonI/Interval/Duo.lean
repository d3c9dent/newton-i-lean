import NewtonI.Interval.Collect

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Interval
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2

open NewtonI.Coarse (phaseAt)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open NewtonI.Speed (Sheet Clear)
open NewtonI.Chord (Stock)
variable {Q : Trial A} {k : ℕ} {E : Set (Tree.Sample A.n)}
 {h : Mount t₁} {j : Core t₁.q t₁.J} {ℓ : ℝ}

open NewtonI.Physical.PinLedger
variable {p : LocalTestParams} {s₁ s₂ : ℝ} {i : ℕ}
open NewtonI.Weights NewtonI.Physical.Prefix
variable (hit : Hit P bg p e s₁ s₂) (adj : e.Adj f)
  {E₀ : Set ℝ}

open CoulombR3.Section3.WindowTest (never_cross unlocked)
open CoulombR3.Section3.Coordinates.Tree
variable (rk : graphNullity (subgraph t₁).coe = 0)
  {j₀ k₀ : Core t₁.q t₁.J}
  {v₃ : TreeVolume.Times t₁.q}
  {t₃ : Pins.Times A.n}

open NewtonI.Physical.SyncPin NewtonI.Tree NewtonI.Plain
open CoulombR3.Section3.Pins (Accurate admissible variationCap Tracks restamp)
variable {pr : P.Prescribed Mp}

variable (root : t₁.turn.father j₀.val = t₁.ξ.val)
variable [Short B] (ctx : Near.Context X E ch Mp C₀ C a₀ B L)

open NewtonI.Anchor.Mount (breadth breadth_pos relative_bound size ordinaryCost)
open TreeVolume.Kick
open CoulombR3.Section3.WindowTest (mask joint joint_m mask_m)
open CoulombR3.Section3.Anchor.Model (smallVelocity)

open NewtonI.Coarse (fixedMass)
open NewtonI.Speed (bundle card_core)
open NewtonI.Tree.PriceData
variable (sheet : Sheet Q ch Mp C₀ a₀ t₁) (gp : Stock ch a₀ A.n A.b L)
    (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (un : k₀.val ∉ tags t₁) (ne : j₀ ≠ k₀)

open FirstEquality (power_plus)
variable {x₁ : ℝ}

variable (pay : Funds bg h₀ C₀ A.n A.b)
open NewtonI.Speed (exponent)

variable (el : TreeVolume.label t₁.q j₀.val = key e)
    (fl : TreeVolume.label t₁.q k₀.val = key f)
    (b : Stop.Known X (qChoice bg err h₀) σ)

structure Duo (P : Trial A) (bg : Background) (e f : Physical.Edge A.n) (I J : Full A.n) : Prop where
  init : InitialGraph P bg I
  gr : Grown P bg I J
  adj : e.Adj f
  start : Reduction.edges I = {key e,key f}

namespace Duo
variable (scene : Duo P bg e f I₀ J₀)
include scene
lemma distinct : key e ≠ key f := fun u => scene.adj.1 (key_injective u)
lemma sub : I₀ ≤ J₀ := (rising scene.init.1 scene.gr.ended.1).2.1
lemma first : key e ∈ J₀.edgeSet := by
  apply Subgraph.edgeSet_mono scene.sub
  have v : key e ∈ Reduction.edges I₀ := by simp [scene.start]
  exact (Set.Finite.mem_toFinset _).mp v
lemma next : key f ∈ J₀.edgeSet := by
  apply Subgraph.edgeSet_mono scene.sub
  have v : key f ∈ Reduction.edges I₀ := by simp [scene.start]
  exact (Set.Finite.mem_toFinset _).mp v

lemma fresh (x : PairId A.n) (m : x ∈ J₀.edgeSet) (e' : x ≠ key e) (f' : x ≠ key f) :
    P.N^(-(4*alpha bg)) ≤ P.eventW x ∧ (graphNullity J₀.coe = 0 → 1 ≤ P.eventW x) := by
  have no : x ∉ I₀.edgeSet := by
    intro h
    have z : x ∈ Reduction.edges I₀ := (Set.Finite.mem_toFinset _).mpr h
    simp [scene.start,e',f'] at z
  obtain ⟨a,b⟩ := WindowTest.fresh P.one (seedEta_pos bg) (alpha_pos bg) scene.init.1 scene.gr.ended.1 x m no
  rw [rank_formula scene.gr.connected]
  exact ⟨a,b⟩
end Duo

variable (pair₀ : Duo P bg e f I₀ (subgraph t₁))
include pair₀ rk in
lemma tree_price :
    coreInv P t₁ * P.G.w f ≤ (P.G.w e)⁻¹ := by
  let w := P.eventW
  let S := Reduction.edges (subgraph t₁)
  have em : key e ∈ S := (Set.Finite.mem_toFinset _).mpr pair₀.first
  have fm : key f ∈ S := (Set.Finite.mem_toFinset _).mpr pair₀.next
  have ne := pair₀.distinct
  have remain : (∏ j ∈ (S.erase (key e)).erase (key f), (w j)⁻¹) ≤ 1 := by
    have bound (j) (m : j ∈ (S.erase (key e)).erase (key f)) : 1 ≤ w j := by
      obtain ⟨l,h⟩ := Finset.mem_erase.mp m
      obtain ⟨q,x⟩ := Finset.mem_erase.mp h
      exact (pair₀.fresh j ((Set.Finite.mem_toFinset _).mp x) q l).2 rk
    exact Finset.prod_le_one₀ (fun j m => inv_nonneg.mpr (zero_le_one.trans (bound j m)))
      (fun j m => inv_le_one_of_one_le₀ (bound j m))
  have fp := P.event_pos (key f)
  have ep := P.event_pos (key e)
  rw [Near.price_key] at fp ep
  change (∏ j ∈ keptSet t₁, (w j)⁻¹)*_ ≤ _
  rw [WindowTest.all_kept rk,show Reduction.edges (subgraph t₁) = S from rfl,
    ←Finset.mul_prod_erase S (fun j => (w j)⁻¹) em,
    ←Finset.mul_prod_erase (S.erase (key e)) (fun j => (w j)⁻¹)
      (Finset.mem_erase.mpr ⟨ne.symm,fm⟩),
    show w (key e) = _ from Near.price_key P e,
    show w (key f) = _ from Near.price_key P f,
    mul_assoc,mul_assoc,mul_comm _ (P.G.w f),←mul_assoc (P.G.w f)⁻¹,inv_mul_cancel₀ fp.ne',one_mul]
  exact mul_le_of_le_one_right (inv_nonneg.mpr ep.le) remain


end
end NewtonI.Interval


