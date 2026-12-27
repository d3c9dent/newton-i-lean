import NewtonI.Anchor.Widths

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
open CoulombR3.Section3.Anchor.Model
variable {h : Mount t₁} {y₃ : Input h.slot} [Short B]
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (g : Ready bg P)
  (mild : Mild P e fixed) (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
  (nest : Nested t₁) (loc : Local tm)
  (cert : h.Witness B fixed L P mode (focus t₁.J z₀).1 y₃)

  (mtch : Physical.Matches bg A A.n) (tr : P.traceSize) (li : P.light)

variable {test : Input h.slot → ℝ≥0∞}
def mark (h : Mount t₁) := decide h.slow
def bill (h : Mount t₁) (tm : Timer t₁) (B : Coarse.Kit) [Short B] (fixed : Bool) (L : RoughSpatialField)
    (M : ℝ) (test : Input h.slot → ℝ≥0∞) (mt : Measurable test) :=
  if h.slow then
    (h.model tm B fixed L true test mt).slowBill (size A fixed) (widthSlow bg A.b A.n)
      (price bg A.b A.n true) (primary A.n)
  else fastBill h.geometry (h.model tm B fixed L false test mt) (size A fixed) (breadth bg A.b*M)
    (price bg A.b A.n false) (primary A.n)

lemma bill_m (mt : Measurable test) : Measurable (h.bill tm B fixed L M test mt) := by
  unfold bill; split;exact slowBill_m _;exact fastBill_m _ _

include pic att o g fld back mtch tr li in
lemma velocity (fast : ¬h.slow) (le : P.G.Q e ≤ M) :
    z₀.1 h.slot.val ∈ smallVelocity (breadth bg A.b * M) := by
  let i := h.slot.val
  let t := (z₀.1 i).1
  have ti : max t 0 ∈ P.P.J :=
    ⟨le_max_right ..,max_le (clock pic fld back i).2 P.P.origin⟩
  have f := forest pic att o
  have d : i.val ∉ t₁.q.order.R.edgeSet :=
    fun b => fast (pair_tagged pic.reg.script pic.us.toPrefixOK pic.reg.dist b).2.1
  have a : (z₀.1 i).2 = Tree.actual t₁.turn (observedTimes z₀.1) P i := by
    have m := pic.seen.eq.kept _ f
    rw [Tree.pinData,ite_eq_right (fun z => d z.1)] at m
    exact m
  change ‖(z₀.1 i).2.2‖ ≤ _
  have k : Tree.physicalEdge P t₁.q i = e := by
    rw [Tree.physicalEdge,show label t₁.q i = key e from h.label_at att,Trial.label,edge_key]
  rw [a,Tree.edge_speed,k]
  have j := relative_bound g mtch tr li (o.iso g.stop) ti
  rw [norm_sub_rev] at j
  exact (norm_snd_le _).trans (j.trans (mul_le_mul_of_nonneg_left le (breadth_pos ..).le))

include pic att o g mild pr fld back nest loc mtch tr li
theorem major (mt : Measurable test) (level : P.G.Q e ≤ M)
    (band : ¬h.slow → Booked P bg e (z₀.1 h.slot.val).1)
    (charge : ∀ y, h.Witness B fixed L P h.mark (focus t₁.J z₀).1 y → K ≤ test y) :
    K ≤ h.bill tm B fixed L M test mt (focus t₁.J z₀) := by
  have p : 0 < primary A.n := Real.rpow_pos_of_pos P.nn _
  have a₁ := l_anchoraccurate pic att o mild g pr fld back band
  have d : depth P = cutDepth A bg err := by unfold Predict.depth; rw [pic.us.choice];rfl
  let m := (focus t₁.J z₀).1
  let pins : PinsLeft h.slot := fun j => m j.val
  unfold bill
  split
  next z =>
    rw [show h.mark = true by simp [mark,z]] at charge
    refine below_major _ (x:=recorded P e 0) p ?_
    intro y₁ hy
    let j := second (m h.slot).1 pins y₁
    have v : h.Witness B fixed L P true m j := by
      refine ⟨rfl,fun _ => rfl,?_⟩
      rw [←d]
      exact a₁.2 z y₁ hy
    exact ⟨in_slow pic att o g mild mtch tr li z hy,old_root pic nest loc v,
      old_relative pic att o fld back nest loc v,charge j v⟩
  next z =>
    rw [show h.mark = false by simp [mark,z]] at charge
    have b := velocity pic att o g fld back mtch tr li z level
    change (focus t₁.J z₀).1 h.geometry.slot ∈ _ at b
    unfold fastBill
    rw [Set.indicator_of_mem b]
    let t := pin (m h.slot).1
    refine above_major _ _ (z':=P.P.z t e.l) p ?_
    intro y₁ hy
    let j := first h.geometry (m h.slot) pins y₁
    have v : h.Witness B fixed L P false m j := by
      refine ⟨rfl,fun _ => rfl,?_⟩
      rw [←d]
      exact a₁.1 z y₁ hy
    have m₁ : t ∈ P.P.J := ⟨le_max_right ..,max_le (clock pic fld back h.slot.val).2 P.P.origin⟩
    exact ⟨in_size pic o g mild m₁ hy,old_root pic nest loc v,charge j v⟩
end Mount

end
end NewtonI.Anchor

