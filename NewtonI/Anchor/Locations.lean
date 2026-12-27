import NewtonI.Anchor.Centers

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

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

namespace Mount
variable {h : Mount t₁} {y : Input h.slot} [Short B]
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (g : Ready bg P)
  (w : Mild P e fixed) (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
  (nest : Nested t₁) (loc : Local tm)
  (cert : h.Witness B fixed L P mode (focus t₁.J z₀).1 y)

open TreeVolume.Kick (cast_sub)
lemma actual_now (P : Trial A) (i : Fin A.n) (ht : 0 ≤ t) :
    phaseAt P i t = P.P.z t i := by simp [phaseAt,max_eq_left ht,castPin,min_eq_right ht]

include nest loc cert in
lemma clock_read (i : H.verts) (m : i ∈ t₁.J.verts) :
    epoch tm (h.bundle y) i = (Seed.layout tm (observedTimes z₀.1)).anchor i :=
  (epoch_eq nest loc (fun j => cert.times _ j) _ m).trans
    (congrArg (fun T => T.anchor i) (table_eq tm (observedTimes z₀.1)))

include nest loc cert pic
lemma old_root :
    ‖z₀.2 - h.origin tm B fixed L mode y‖ ≤ price bg A.b P.N mode := by
  have u : dial tm z₀.1 ∈ P.P.J := ⟨le_max_right ..,
    (pic.seen.ready.fits pic.seen.ready t₁.origin).trans (min_le_left ..)⟩
  have a₁ := cert.close h t₁.entry (dial tm z₀.1) ⟨B.zero.1.trans u.1,u.2⟩
  rw [actual_now _ _ u.1] at a₁
  have r : z₀.2 = P.P.z (dial tm z₀.1) (code t₁ t₁.entry) := pic.seen.eq.root
  rw [origin,clock_read nest loc cert t₁.origin t₁.stay,norm_sub_rev,r]
  exact a₁

include att o fld back
lemma old_slot :
    h.stamp tm y ∈ Icc (-B.Tbar) P.P.s ∧
    (z₀.1 h.slot.val).2 = phaseAt P (code t₁ (h.old h.slot)) (h.stamp tm y) -
      phaseAt P (code t₁ (h.before (h.old h.slot))) (h.stamp tm y) := by
  have z := pic.seen.eq.kept _ (forest pic att o)
  have f : t₁.turn.child h.slot.val ∈ t₁.J.verts :=
    (h.old_child h.slot) ▸ (h.old h.slot).property
  unfold VelocityTest.code
  change _ ∧ (observedData z₀.1 z₀.2).1 h.slot.val = _
  rw [h.old_child,h.old_father,z,Tree.pinData,stamp]
  by_cases m : h.slot.val.val ∈ t₁.q.order.R.edgeSet
  · have c : h.slot.val ∉ (∅ : Set (Ed t₁.q)) := Set.notMem_empty _
    rw [ite_eq_left m,ite_eq_left (And.intro m c),clock_read nest loc cert _ f]
    have b : 0 ≤ (Seed.layout tm (observedTimes z₀.1)).anchor (t₁.turn.child h.slot.val) := le_max_right ..
    rw [actual_now _ _ b,actual_now _ _ b]
    exact ⟨⟨B.zero.1.trans b,(pic.seen.ready.fits pic.seen.ready _).trans (min_le_left ..)⟩,rfl⟩
  rw [ite_eq_right m,ite_eq_right (fun z => m z.1),cert.atSlot,Tree.actual,Restore.segment,cast_sub]
  exact ⟨clock pic fld back _,rfl⟩

lemma old_relative :
    ‖(z₀.1 h.slot.val).2 - h.relative tm B fixed L mode y‖ ≤ 2 * price bg A.b P.N mode := by
  obtain ⟨b,c⟩ := old_slot pic att o fld back nest loc cert
  rw [c,relative,norm_sub_rev,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (cert.close h _ _ b) (cert.close h _ _ b))
end Mount

end
end NewtonI.Anchor

