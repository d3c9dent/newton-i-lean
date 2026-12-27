import NewtonI.Interval.Lit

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

variable (duo : Duo P bg e f I₀ J₀) (pair₀ : Duo P bg e f I₀ (subgraph t₁))

open NewtonI.Speed (Marker)
variable {menu : Menu A bg h₀ k} {own : Owners A.n bg h₀ k (Physical.Edge A.n)}

variable (vc : Agrees P t₁) (ap : PrefixOK P ch C₀)
    (high : P.N^(x₁ - seedTau bg) ≤ P.G.w e)
    (floor₁ : 3/10 ≤ x₁) (lp : Listed bg p)

variable {S₁ : Set (Inside t₁)}
open NewtonI.Speed (localLaw)

open CoulombR3.Section3.WindowTest (Ring)
open NewtonI.Chord.Pivot (Tight Triangle)
open NewtonI.Chord.Actual (ClearPin Visible)
variable {w₁ : t₁.J.verts × t₁.J.verts}
    (bridge : Ring t₁.J (key f) → P.N^(-alpha0) ≤ P.G.w f)
    (dark : ¬Two (subgraph t₁) P.eventW (P.N^mu₁))

open NewtonI.Near (ReadyAt readyB reserve reserve_ok reserve_stamp pick pick_pair Couple)
open NewtonI.Chord (indicator indicator_m)

include lp in
lemma bound_debit (pn : 1 ≤ (n:ℝ)) (t : Pass bg h₀ H) (M : ℝ) (mode : Bool) :
    power n (exponentDue bg p M 0) * Mount.allowance bg n mode (topQ p n M) (Chord.oneFee bg n) ≤
      power n (Seed.target t) := by
  have pos := zero_lt_one.trans_le pn
  have q : ENNReal.ofReal (topQ p n M)^2 = power n (M-1+4*p.chi) := by
    rw [←ENNReal.ofReal_pow (top_pos pos).le,top_sq pos];rfl
  unfold Mount.allowance Chord.oneFee
  rw [q]
  simp only [←power_plus pos]
  apply FirstEquality.power_le pn
  have h := room lp M t
  have u := Anchor.nu_gap bg
  norm_num [mu₁,alpha0,beta0,gamma0,exponentDue] at h u ⊢
  linarith only [h,u,Speed.tau_nu bg,Mount.loss_le bg mode]

def singleBid (b : Stop.Known X (qChoice bg err h₀) σ) (h : Mount t₁) (p : LocalTestParams)
    (M : ℝ) : Bid A t₁.q where
  gate := {z | ReadyAt (X z.1) h false (topQ p A.n M) z.2 ∧ lit (X z.1) t₁ ∧
    ∃ w, loose t₁ w}
  value _ := power A.n (exponentDue bg p M 0)
  gateB := (readyB b _ _ _).both (((litB b t₁).comp measurable_fst).both (Known.const _))
  valueB := measurable_const

def singleSale (h : Mount t₁) (p : LocalTestParams) (M : ℝ) (fld : Coarse.Field A B L) (tg : Tight B L A.n) :=
  fun y => power A.n (exponentDue bg p M 0) * h.bill (Seed.start t₁) B false L (topQ p A.n M)
    (indicator h fld tg false) (indicator_m fld tg false) y

lemma single_read (eq : X P.P.x = P)
    (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ (singleBid b₀ h p M) tm z₀) :
    ReadyAt P h false (topQ p A.n M) (observedTimes z₀.1) ∧ lit P t₁ ∧
      ∃ w, loose t₁ w := by
  have k := pic.gate
  change ReadyAt (X P.P.x) _ _ _ _ ∧ lit (X P.P.x) t₁ ∧ _ at k
  rwa [eq] at k

include ctx
lemma single_receipt :
    SourceMajor X ch Mp C₀ C a₀ t₁ m₀ (singleBid b₀ h p M) (Seed.start t₁)
      (singleSale h p M ctx.field ctx.equip.tight) := by
  intro P z eq pic
  obtain ⟨⟨nest,e,att,o,mild,level,band⟩,lit,w,miss⟩ := single_read eq pic
  have r := pic.us.toPrefixOK
  have a := Chord.Actual.indicator_major pic att o (ctx.stable r) mild ctx.field ctx.back
    nest (local_zero _) ctx.venue.matched (ctx.trace r) (ctx.light r) ctx.equip.tight
    band miss (visible lit miss h) ctx.supply level
  exact le_mul_of_one_le_right' a

include lp in
theorem one_ok (h : Mount t₁) (M : ℝ) (d : Badge A t₁) :
    Sourced X ch Mp C₀ C a₀ t₁ d (singleBid b₀ h p M) := by
  refine ⟨Seed.start t₁,singleSale h p M ctx.field ctx.equip.tight,
    measurable_const.mul (Mount.bill_m _),single_receipt ctx,?_⟩
  intro Q v _ _ r S _ live
  rcases S.eq_empty_or_nonempty with x|⟨y,m⟩
  · simp [x,Seed.localCost,integrate]
  obtain ⟨P,z,eq,pic,_⟩ := live _ m
  obtain ⟨⟨_,e,att,o,_,level,_⟩,lit,_⟩ := single_read eq pic
  exact (Chord.afford_one (S:=S) (tm:=Seed.start t₁) (fee:=power A.n (exponentDue bg p M 0)) (ctx.sheet r) ctx.supply ctx.back ctx.field ctx.equip.tight false
    ctx.short pic.guard.2.2.2 (Mount.untagged pic att o)
    ((P.G.Q_lower e).trans level) (not_not.mpr (Mount.forest pic att o))).trans
      (bound_debit lp Q.one t₁ M h.mark)

end
end NewtonI.Interval
