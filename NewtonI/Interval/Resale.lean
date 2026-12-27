import NewtonI.Interval.Duo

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

def resale (P : Trial A) (f : Physical.Edge A.n) (s₁ s₂ : ℝ) :=
  Icc s₁ s₂ ∩ (edgeSupport P f \ (P.speedBad f ∩ edgeSupport P f))

lemma resale_m (P : Trial A) (f : Physical.Edge A.n) (s₁ s₂ : ℝ) :
    MeasurableSet (resale P f s₁ s₂) :=
  measurableSet_Icc.inter (measurableSet_Icc.diff (speedBad_meas_support P f))

include hit in
lemma centred {t : ℝ} (ok : t ∉ edgeException P e (d2 bg)) :
    |t - P.G.τ e| ≤ P.G.H p := by
  have a := edgeException_centre P e hit.iso
    ((Real.rpow_le_rpow_of_exponent_le P.one (by norm_num : -(1:ℝ)/10 ≤ 3/10)).trans hit.big.le) ok
  have c : |t - P.G.τ e| ≤ P.N^d2 bg * P.G.h e := le_of_not_gt a
  refine c.trans ((mul_le_mul_of_nonneg_left hit.thin (Real.rpow_nonneg P.nn.le _)).trans ?_)
  rw [←Real.rpow_add P.nn]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  have a' : d2 bg ≤ seedB bg/200000 := d2_le_pin bg
  unfold LocalTestParams.chi
  linarith only [a',hit.listed.range.1,p.hnu_pos]

lemma D_meas {J : Set ℝ} (m : MeasurableSet J) :
    P.G.D f J ≤ Real.log P.N * (P.G.μ f).real J :=
  (D_subset (P:=P) (f:=f) inter_subset_left m).trans
    (mul_le_mul_of_nonneg_right (P.zLog _) measureReal_nonneg)

include ctx hit adj in
lemma net_cost (prf : PrefixOK P ch C₀) :
    P.G.D f (Icc s₁ s₂) ≤ Real.log P.N *
      ((P.G.μ f).real (resale P f s₁ s₂) + P.G.H p * P.G.w f) := by
  let Y := Icc s₁ s₂ ∩ edgeSupport P f
  have u : Icc s₁ s₂ ∩ Ioc (0:ℝ) P.P.s ⊆ Y :=
    fun _ m => ⟨m.1,(neg_nonpos.mpr (P.G.path f).dd.le).trans m.2.1.le,m.2.2⟩
  have a := D_subset (P:=P) (f:=f) u (measurableSet_Icc.inter measurableSet_Icc)
  refine a.trans (mul_le_mul (P.zLog _) ?_ measureReal_nonneg (Real.log_nonneg P.one))
  have v : Y ⊆ resale P f s₁ s₂ ∪ P.speedBad f := by
    intro t h
    by_cases ht : t ∈ P.speedBad f
    · exact .inr ht
    exact .inl ⟨h.1,h.2,fun a => ht a.1⟩
  have := (P.G.extra f).ω.finite
  exact (measureReal_mono v).trans ((measureReal_union_le ..).trans (add_le_add le_rfl
    (spike prf ctx.venue.matched (ctx.trace prf) (ctx.light prf) (hit.low f adj) p)))

def swapRate (P : Trial A) (t : Pass bg h₀ H) (p : LocalTestParams) :=
  ENNReal.ofReal (coreInv P t * (P.N^(10*p.chi) * Real.log P.N))

lemma fee_eq (P : Trial A) (t : Pass bg h₀ H) (p : LocalTestParams) :
    swapRate P t p =
      ENNReal.ofReal (coreInv P t) * power A.n (10*p.chi) * ENNReal.ofReal (Real.log P.N) := by
  rw [swapRate,←mul_assoc,ENNReal.ofReal_mul (mul_nonneg (core_pos ..).le (Real.rpow_nonneg P.nn.le _)),
    ENNReal.ofReal_mul (core_pos ..).le];rfl

lemma charge_for (t : Pass bg h₀ H) (p : LocalTestParams)
    (h : P.G.D f (Icc s₁ s₂) ≤ Real.log P.N * M) :
    ENNReal.ofReal (coreInv P t) * min (cost P p s₁ s₂ f) 1 ≤
      swapRate P t p * ENNReal.ofReal M := by
  refine (mul_le_mul_right (min_le_left ..) _).trans ?_
  rw [cost,swapRate,←ENNReal.ofReal_mul (core_pos ..).le,
    ←ENNReal.ofReal_mul (mul_nonneg (core_pos ..).le (mul_nonneg
      (Real.rpow_nonneg P.nn.le _) (Real.log_nonneg P.one))),mul_assoc,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg P.nn.le _)) (core_pos ..).le)


end
end NewtonI.Interval
