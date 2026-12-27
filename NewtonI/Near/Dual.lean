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

def dual (X : Tree.Sample A.n → Trial A) (t : Pass bg h₀ H) : Bid A t.q :=
  Speed.flatBid t.q (X:=X) (fun _ => t.cut = none ∧ ¬Clear t) (Known.const _) (dualPrice bg)

include ctx in
theorem dual_ok (t : Pass bg h₀ H) (d : Badge A t) :
    Sourced X ch Mp C₀ C a₀ t d (dual X t) := by
  have c := ctx.venue.cal
  have m := ctx.venue.matched
  apply PricedOn.sourced
  apply Speed.flat_priced (x:=dualPrice bg) c ctx.equip.fine m (Seed.start t) _ (fun _ => rfl)
  intro Q sheet S ne ms l
  obtain ⟨y,hy⟩ := ne
  obtain ⟨P,z,_,pic,_⟩ := l _ hy
  have g : t.cut = none ∧ ¬Clear t := pic.gate
  have a := g.2
  unfold Speed.Clear at a
  push Not at a
  obtain ⟨i,_⟩ := a
  have inside (y) (hy : y ∈ S) : y.2 ∈ Plain.box bg h₀ C₀ A.n := by
    obtain ⟨P,z,_,p,rfl⟩ := l _ hy
    exact p.root c m
  have p : 0 < (A.n:ℝ) := Q.nn
  have u := sheet.total (M:=1/3) (ρ:=0) (u:=t.entry) (v:=(place t i).val)
    (tm:=Seed.start t) (by norm_num) pic.guard.2.2.2 ms inside (by simp [Speed.height])
    (place t i).2.symm (fun b => (g.2 b).elim)
  refine (mul_le_mul_left (u.trans (mul_le_mul_left ctx.equip.fee _)) _).trans ?_
  rw [←power_plus p,←power_plus p]
  exact power_le Q.one (dual_budget t g.1)

lemma dual_covers {U : Set (Pins.Times A.n)} (vc : Agrees (X y₀) t₁) (a : PrefixOK (X y₀) ch C₀)
    (cut : t₁.cut = none) (z : Reduction.loss (X y₀).N (X y₀).eventW (subgraph t₁) ≤ negativeAllowance bg)
    (u : ¬Unmarked (X y₀) bg (subgraph t₁))
    (two : Two (subgraph t₁) (X y₀).eventW ((X y₀).N^mu₁)) :
    Seed.Covers (X y₀) t₁ (dual X t₁) y₀ U 1 :=
  Speed.flat_covers (test:=fun _ => t₁.cut = none ∧ ¬Clear t₁)
    (Known.const _) ⟨cut,fog t₁ vc u⟩ (price_of_dual vc a cut z u two)

end
end NewtonI.Near

