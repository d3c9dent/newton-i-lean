import NewtonI.Near.Height

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Near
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

lemma onlyB (b : Stop.Known X (qChoice bg err h₀) σ) (J : Full A.n) (e : Physical.Edge A.n) :
    Known (fun x => Only (X x) J e) := by
  have c : Known fun x => key e ∈ J.edgeSet ∧ (X x).N^mu₀ ≤ (X x).G.w e ∧
      ∀ j ∈ J.edgeSet, j ≠ key e → (X x).eventW j ≤ (X x).N^mu₁ :=
    (Known.const _).both ((Known.le (measurable_const (a:=(A.n:ℝ)^mu₀)) (b.weight e)).both
      (Known.each fun j _ => (Known.const _).imp
        (Known.le (b.labelW j) (measurable_const (a:=(A.n:ℝ)^mu₁)))))
  exact c.congr (fun _ => ⟨fun x => ⟨x.1,x.2.1,x.2.2⟩,fun x => ⟨x.inside,x.heavy,x.other⟩⟩)

lemma bookedB (b : Stop.Known X (qChoice bg err h₀) σ) (e : Physical.Edge A.n) (i : Ed t₁.q) :
    Known fun p : Tree.Sample A.n × TreeVolume.Times t₁.q => Booked (X p.1) bg e (p.2 i) :=
  Known.le (((measurable_pi_apply i).comp measurable_snd).sub
    ((b.minimumTime e).comp measurable_fst)).abs (measurable_const.mul
      (((b.least e).div (b.scale e)).comp measurable_fst))

def ReadyAt (P : Trial A) (h : Mount t₁) (fixed : Bool) (M : ℝ) (v : TreeVolume.Times t₁.q) :=
  Nested t₁ ∧ ∃ e, h.Attached e ∧ Only P (subgraph t₁) e ∧ Mild P e fixed ∧
    P.G.Q e ≤ M ∧ (¬h.slow → Booked P bg e (v h.slot.val))

lemma readyB (b : Stop.Known X (qChoice bg err h₀) σ) (h : Mount t₁) (fixed : Bool) (M : ℝ) :
    Known fun p : Tree.Sample A.n × TreeVolume.Times t₁.q => ReadyAt (X p.1) h fixed M p.2 := by
  apply (Known.const _).both
  refine Known.some fun e => (Known.const _).both (((onlyB b _ e).comp measurable_fst).both ?_)
  have d : Known fun x => Mild (X x) e fixed :=
    (Known.const _).imp (Known.le (b.depth e) (measurable_const (a:=(A.n:ℝ)^(-2*iota))))
  exact (d.comp measurable_fst).both (((Known.le (b.scale e) measurable_const).comp measurable_fst).both
    ((Known.const _).imp (bookedB (t₁:=t₁) b _ _)))

def debit (bg : Physical.Background) (M : ℝ) := negativeAllowance bg - (M-seedTau bg)

def bid (b : Stop.Known X (qChoice bg err h₀) σ) (h : Mount t₁) (M : ℝ) :
    Bid A t₁.q where
  gate := {p | ReadyAt (X p.1) h false (topQ A.n M) p.2 ∧ Retry.litAll (X p.1) t₁ ∧
    ∃ w, loose t₁ w}
  value _ := power A.n (debit bg M)
  gateB := (readyB b _ _ _).both (((Retry.litB b t₁).comp measurable_fst).both (Known.const _))
  valueB := measurable_const

end
end NewtonI.Near
