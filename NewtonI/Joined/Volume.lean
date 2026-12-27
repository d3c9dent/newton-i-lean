import NewtonI.Joined.Compare

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.TwoChords.Paper
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread hiding mu₀ mu₁
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 410000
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

open NewtonI.Tree (capD)
open NewtonI.Seed (fees tags)
open CoulombR3.Section3.TwoChords.Paper (excess_le excess_mul)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₃ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {P' : Trial A} {C₁ : ℝ}
  {j₁ : Core t₁.q t₁.J} {h₁ : Mount t₁} {y₁ : Input h₁.slot} {mode fixed : Bool}
  (pic : Picture P ch Mp C₀ C₁ a₀ t₁ m₀ r₁ tm z₃)

open NewtonI.Coordinates
open NewtonI.Seed (rate_band pair_tagged)
variable {w₃ : Choices t₁} (cx : Channels t₁ w₃)
    (env₁ : Setting t₁ P ch C₀ F B μ C apex)

variable (wt : h₁.Witness B fixed L P mode (focus t₁.J z₃).1 y₁)
    (att : h₁.Attached e) (only : Anchor.Only P (subgraph t₁) e)

attribute [local instance high] leftType
open NewtonI.Spread (roomR standby padFee price_one)
open NewtonI.Seed (mu₁)
open CoulombR3.Section3.TwoChords.Residence (thick)
variable (base₀ : Setting t₁ P ch C₀ F B mu₀ C none)
    (base₁ : Setting t₁ P ch C₀ F B mu₁ C (some e))
    {low : Level A.n (zoom F) mu₀ C} {high : Level A.n (zoom F) mu₁ C}
    (lf : C*(A.n:ℝ)^(1/3:ℝ) ≤ low.fixed)
    (hf : C/Q ≤ high.fixed) (qp : 0 < Q) (up : P.G.Q e ≤ Q) (dw : Q ≤ 2*P.G.Q e)
    (rule : high.direct = true → Residence.FirstRange P e)
    {gap : ℝ}
    (pic₀ : Picture P ch Mp C₀ C₁ a₀ t₁ m₀ r₁ (NewtonI.Seed.start t₁) z₃)
    (cl : Speed.Clear t₁) (small : Speed.Maximal P (subgraph t₁) mu₀)
    (fld : Coarse.Field A B L) (mtch : Physical.Matches bg A A.n) (bk : a₀ = B.Tbar)
    (g₀ : NewtonI.Spread.Fixed ch a₀ A.b B L)

open CoulombR3.Section3.TwoChords.Paper (LegalPair grids choices card_pairs card_grid)
variable (cap : Fintype.card t₁.J.verts ≤ k)
    (sp : NewtonI.Spread.Supply (priceData A bg ch a₀))
    (safe : ∀ j : Others h₁.slot, j.val.val ∉ tags t₁)

variable {low₁ : Level A.n (zoom (priceData A bg ch a₀)) mu₀ C}
  {high₁ : Level A.n (zoom (priceData A bg ch a₀)) mu₁ C}
  (pd : 0 < gap)
open NewtonI.Seed (Inside localCost)

def billLow (bg : Physical.Background) (low : Level A.n (zoom F) mu₀ C)
    (B : Coarse.Kit) (L : RoughSpatialField) (k : ℕ) (gap : ℝ) :=
  choices k * (factor A F bg mu₀ k *
    (grids A.n k * low.lowCap B L (roomR bg A.b) gap k))

def billHigh (bg : Physical.Background) (high : Level A.n (zoom F) mu₁ C)
    (B : Coarse.Kit) (k : ℕ) :=
  factor A F bg mu₁ k * (grids A.n k * high.highCap B k)

def sumLow (t : Pass bg h₀ H) (low : Level A.n (zoom F) mu₀ C)
    (B : Coarse.Kit) (L : RoughSpatialField) (gap : ℝ) (y : Inside t) :=
  ∑ w : LegalPair t, chargeLow w.property low B L gap y

lemma sumLow_m : Measurable (sumLow t₁ low B L gap) :=
  Finset.measurable_sum _ (fun w _ => m_low w.property)

include cap cx pd sp cl in
lemma single_lower (data : RoughFieldData B.Tbar B.T) (P' : Trial A) :
    localCost P' ch a₀ t₁ (chargeLow cx low₁ B data.field gap) ≤
      factor A (priceData A bg ch a₀) bg mu₀ k *
        (grids A.n k * low₁.lowCap B data.field (roomR bg A.b) gap k) := by
  have e := twice cx.extra (trunkLayout t₁)
  obtain ⟨x,c,cy,g⟩ := cx.extra.loop t₁.twigs 0
  have j : picked t₁ w₃ = c.edges.toFinset := by
    rw [picked,g]
    ext z; simp
  have rn : 0 ≤ roomR bg A.b := by
    unfold roomR; linarith only [price_one bg A.b,bg.hM]
  refine (lintegral_mono (μ:=(Measure.pi (pinLaw (paidTax t₁ ch a₀ P'))).prod volume)
    (free_anti (low₁:=low₁) (B:=B) (L:=data.field) (gap:=gap) cl sp cx P')).trans ?_
  rw [j]
  refine (lower_cost _ _ (paid_m _) (paid_fin _) e cy cap data rn pd).trans ?_
  exact mul_le_mul' (factor_le (trees cap) sp) (mul_le_mul' (card_grid A.n cap) le_rfl)

include cap pd sp cl in
theorem lower_total (data : RoughFieldData B.Tbar B.T) (P' : Trial A) :
    localCost P' ch a₀ t₁ (sumLow t₁ low₁ B data.field gap) ≤
      billLow (A:=A) bg low₁ B data.field k gap := by
  unfold NewtonI.Seed.localCost integrate sumLow
  rw [lintegral_finsetSum _ (fun w _ => m_low w.property)]
  refine (Finset.sum_le_sum (fun w _ =>
    single_lower (low₁:=low₁) w.property cl cap sp pd data P')).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul' (card_pairs cap) le_rfl

include cap cx sp safe in
lemma upper_total (data : RoughFieldData B.Tbar B.T) (P' : Trial A) :
    h₁.costed P' ch a₀ (billHigh (A:=A) bg high₁ B k)
      (chargeHigh cx h₁ high₁ B fixed data.field mode) := by
  intro j x
  have rgt := ground cx.extra h₁.toFrame
  have v : (sites h₁.toFrame).card ≤ k := (sites_card _).le.trans (stems cap h₁)
  refine (lintegral_mono (μ:=Measure.pi (pinLaw (debits h₁ ch a₀ P')))
    (fun p => fixed_anti (high₁:=high₁) (B:=B) (fixed:=fixed) (L:=data.field) (mode:=mode)
      sp safe cx P' (j,x,p))).trans ?_
  refine (upper_cost h₁.toFrame (markSlots cx h₁)
    (ρ₁:=debits h₁ ch a₀ P') (fun j => paid_m _ j.val) (fun j => paid_fin _ j.val)
    rgt (fixed_two _ _) v data j x).trans ?_
  exact mul_le_mul' (factor_le (stems cap h₁) sp) (mul_le_mul' (card_grid A.n cap) le_rfl)


end
end NewtonI.TwoChords.Paper

