import NewtonI.Near.Reserve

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

open NewtonI.Chord.Pivot (Tight)
open NewtonI.Chord (Stock indicator indicator_m)
variable [Short B]
variable (ctx : Context X E ch Mp C₀ C a₀ B L)

def sale (h : Mount t₁) (M : ℝ) (fld : Coarse.Field A B L) (tg : Tight B L A.n) :=
  fun y => power A.n (debit bg M) * h.bill (Seed.start t₁) B false L (topQ A.n M)
    (indicator h fld tg false) (indicator_m fld tg false) y

lemma read_gate (p : X P.P.x = P)
    (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ (bid b₀ h M) tm z₀) :
    ReadyAt P h false (topQ A.n M) (observedTimes z₀.1) ∧ Retry.litAll P t₁ ∧
      ∃ w, loose t₁ w := by
  have k := pic.gate
  change ReadyAt (X P.P.x) _ _ _ _ ∧ Retry.litAll (X P.P.x) t₁ ∧ _ at k
  rwa [p] at k

include ctx
lemma receipt :
    SourceMajor X ch Mp C₀ C a₀ t₁ m₀ (bid b₀ h M) (Seed.start t₁)
      (sale h M ctx.field ctx.equip.tight) := by
  intro P z eq pic
  obtain ⟨⟨nest,e,att,o,mild,level,band⟩,lit,w,miss⟩ := read_gate eq pic
  have r := pic.us.toPrefixOK
  have a := Chord.Actual.lit_major pic att o (ctx.stable r) mild ctx.field ctx.back
    nest (local_zero _) ctx.venue.matched (ctx.trace r) (ctx.light r) ctx.equip.tight
    band miss ctx.supply level lit.2
  exact le_mul_of_one_le_right' a

theorem one_ok (h : Mount t₁) (M : ℝ) (d : Badge A t₁) :
    Sourced X ch Mp C₀ C a₀ t₁ d (bid b₀ h M) := by
  refine ⟨Seed.start t₁,sale h M ctx.field ctx.equip.tight,
    measurable_const.mul (Mount.bill_m _),receipt ctx,?_⟩
  intro Q v _ _ r S _ live
  rcases S.eq_empty_or_nonempty with x|⟨y,m⟩
  · simp [x,Seed.localCost,integrate]
  obtain ⟨P,z,eq,pic,_⟩ := live _ m
  obtain ⟨⟨_,e,att,o,_,level,_⟩,lit,_⟩ := read_gate eq pic
  exact (Chord.afford_one (S:=S) (tm:=Seed.start t₁) (fee:=power A.n (debit bg M)) (ctx.sheet r) ctx.supply ctx.back ctx.field ctx.equip.tight false
    ctx.short pic.guard.2.2.2 (Mount.untagged pic att o)
    ((P.G.Q_lower e).trans level) (not_not.mpr (Mount.forest pic att o))).trans
      (bound_debit Q.one t₁ lit.1 M h.mark)


end
end NewtonI.Near

