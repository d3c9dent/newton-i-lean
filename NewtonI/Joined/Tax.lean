import NewtonI.Joined.Both
import NewtonI.Confirm.Upper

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

open NewtonI.Tree (capD)
open NewtonI.Seed (fees tags)
open CoulombR3.Section3.TwoChords.Paper (excess_le excess_mul)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₃ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {P' : Trial A} {C₁ : ℝ}
  {j₁ : Core t₁.q t₁.J} {h₁ : Mount t₁} {y₁ : Input h₁.slot} {mode fixed : Bool}
  (pic : Picture P ch Mp C₀ C₁ a₀ t₁ m₀ r₁ tm z₃)

/-- A common upper density, independent of the history disintegrated later. -/
def tax (t : Pass bg h₀ H) (F : PriceData) (j : Core t.q t.J) :=
  if lost t.q j.val then Tree.bridgeRate F (NewtonI.Seed.rate bg t.cut)
  else F.ordinary (fun _ => capD A)

abbrev paidTax (t : Pass bg h₀ H) (ch : FixedChoice bg err h₀) (a₀ : ℝ)
    (P : Trial A) (j : Core t.q t.J) := (fees P ch a₀ t ∅ j.val).bill

lemma tax_m (j : Core t₁.q t₁.J) : Measurable (tax t₁ F j) := by
  unfold tax
  split
  · exact bridge_meas ..
  exact F.ordinary_meas measurable_const

lemma tax_fin (j : Core t₁.q t₁.J) (x : RoughPin) : tax t₁ F j x ≠ ⊤ := by
  unfold tax
  split
  · exact bridge_fin _ _ _ _ _ _
  exact F.ordinary_fin _ _

lemma excess_anti (p : α ≤ β) (fin : α ≠ ⊤) : excess β γ ≤ excess α γ := by
  apply excess_le fin
  intro h
  exact (mul_le_mul' p le_rfl).trans (excess_mul β γ)

lemma monotone {x : Physical.Edge A.n} (h : F.Sound) (eq : F.T = A.T) (P' : Trial A) (z : RoughPin) :
    F.ordinary (Tree.bonus P' x) z ≤ F.ordinary (fun _ => capD A) z := by
  unfold Tree.PriceData.ordinary
  refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
  unfold Tree.PriceData.plus
  by_cases hz : z ∈ Set.ofPred F.inPos
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Tree.kernel_nonneg h _)
    have t : z.1 ∈ Ioc 0 F.T := (show F.inPos z from hz).2
    rw [eq] at t
    unfold Tree.PriceData.debit
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (Tree.bonus_upper P' x z.1 t)) ?_)
    have hn := Tree.SoundNp h
    unfold FreePin.W FreePin.q
    positivity
  rw [indicator_of_notMem hz,indicator_of_notMem hz]

lemma paid_le (h : (priceData A bg ch a₀).Sound) (j : Core t₁.q t₁.J)
    (c : j.val ∉ tags t₁) (z : RoughPin) :
    paidTax t₁ ch a₀ P' j z ≤ tax t₁ (priceData A bg ch a₀) j z := by
  have e : fees P' ch a₀ t₁ ∅ j.val = Tree.ordinaryPrice P' (priceData A bg ch a₀)
      t₁.q (NewtonI.Seed.rate bg t₁.cut) j.val := ite_eq_right c
  unfold paidTax
  rw [e]
  simp only [Tree.ordinaryPrice,tax]
  split
  · exact le_rfl
  exact monotone h rfl P' z


end
end NewtonI.TwoChords.Paper

