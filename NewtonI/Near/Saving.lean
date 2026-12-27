import NewtonI.Near.Gate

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

lemma bound_debit (p : 1 ≤ (n:ℝ)) (t : Pass bg h₀ H) (cut : t.cut = none)
    (M : ℝ) (mode : Bool) :
    power n (debit bg M) * Mount.allowance bg n mode (topQ n M) (Chord.oneFee bg n) ≤
      power n (Seed.target t) := by
  have pn := zero_lt_one.trans_le p
  have q : ENNReal.ofReal (topQ n M)^2 = power n (M-1+1/10000) := by
    rw [←ENNReal.ofReal_pow (top_pos pn).le,top_sq pn];rfl
  unfold Mount.allowance Chord.oneFee
  rw [q]
  simp only [←power_plus pn]
  apply power_le p
  have k := Anchor.nu_gap bg
  norm_num [mu₁] at k
  unfold Seed.target debit
  linarith only [k,Speed.neg_le bg,Speed.tau_nu bg,Speed.cost_gap t cut,
    Mount.loss_le bg mode,nu_pos bg]

def dualPrice (bg : Physical.Background) := negativeAllowance bg - (scaleMark bg + mu₁)

lemma dual_budget (t : Pass bg h₀ H) (cut : t.cut = none) :
    seedTau bg + (3*dg bg err/2 + Speed.margin bg (1/3) 0) + dualPrice bg ≤ Seed.target t := by
  have e := eps_seed bg h₀
  unfold seedEta at e
  have d := Anchor.nu_gap bg
  unfold Seed.target Speed.margin dualPrice scaleMark
  linarith only [e,d,Speed.cost_gap t cut,Speed.tau_nu bg,dg_small bg h₀,Speed.neg_le bg,nu_pos bg]

lemma ordinary_rate (bg : Physical.Background) :
    Restore.bPlus bg < mu₁ ∧ mu₁ < scaleMark bg ∧ Restore.bPlus bg < mu₀ - seedTau bg := by
  have d := Anchor.nu_gap bg
  norm_num [mu₁] at d
  unfold scaleMark
  norm_num [mu₀,mu₁]
  constructor
  · linarith only [d,Speed.small_b bg]
  constructor <;> linarith only [d,Speed.small_b bg,Speed.tau_nu bg]

lemma price_of_hit (vc : Agrees P t₁) (a : PrefixOK P ch C₀)
    (cut : t₁.cut = none) (z : Reduction.loss P.N P.eventW (subgraph t₁) ≤ negativeAllowance bg)
    (low : mu₀ ≤ M) (p : ∃ i ∈ (subgraph t₁).edgeSet, P.N^(M-seedTau bg) ≤ P.eventW i) :
    coreInv P t₁ ≤ P.N^debit bg M := by
  obtain ⟨i,m,v⟩ := p
  apply Speed.one_edge vc a _ m v z
  rw [cut]
  change Restore.bPlus bg < M - seedTau bg
  linarith only [low,(ordinary_rate bg).2.2]

lemma price_of_dual (vc : Agrees P t₁) (a : PrefixOK P ch C₀)
    (cut : t₁.cut = none) (z : Reduction.loss P.N P.eventW (subgraph t₁) ≤ negativeAllowance bg)
    (u : ¬Unmarked P bg (subgraph t₁)) (two : Two (subgraph t₁) P.eventW (P.N^mu₁)) :
    coreInv P t₁ ≤ P.N^dualPrice bg := by
  unfold Unmarked at u
  push Not at u
  obtain ⟨j,m,b⟩ := u
  obtain ⟨x,y,_⟩ := ordinary_rate bg
  exact Speed.two_edges vc a (by rw [cut];exact x) (by rw [cut];exact x.trans y)
    m (scale_marked a b) two z

end
end NewtonI.Near
