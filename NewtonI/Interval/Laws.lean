import NewtonI.Interval.Fibre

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

abbrev directLaw (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ)
    (j₀ : Core t₁.q t₁.J) (j : Core t₁.q t₁.J) :=
  Tree.laws (Seed.fees Q ch a t₁ {j₀.val}) j.val

include sheet
lemma directControl (j₀ : Core t₁.q t₁.J) :
    LawBounds A bg (priceData A bg ch a₀) t₁.q (tagsFor t₁ {j₀.val}) (Seed.fees Q ch a₀ t₁ {j₀.val}) :=
  price_control Q sheet.pre sheet.m sheet.price.back (rate_band bg t₁.cut)
    sheet.cal.room₀ t₁.q (tagsFor t₁ {j₀.val})

lemma direct_mass (j₀ : Core t₁.q t₁.J) (j : Core t₁.q t₁.J) :
    directLaw Q ch a₀ j₀ j univ ≤ ENNReal.ofReal (fixedMass ch a₀) := by
  have b := sheet.m
  have eq : (priceData A bg ch a₀).T = bg.T := b.2.1
  refine (directControl sheet j₀ j.val).mass.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold massLimit
  split_ifs
  · exact (Real.rpow_le_one_of_one_le_of_nonpos Q.one (by linarith only [nu_short bg])).trans
      (le_max_left ..)
  · rw [eq]
    exact (le_max_right ..).trans (le_max_right ..)
  · rw [eq,Physical.Prefix.profileConst,b.2.1,b.2.2.1]
    exact (le_max_left ..).trans (le_max_right ..)

lemma direct_fin (j₀ : Core t₁.q t₁.J) (j : Core t₁.q t₁.J) : IsFiniteMeasure (directLaw Q ch a₀ j₀ j) :=
  ⟨(direct_mass sheet j₀ _).trans_lt ENNReal.ofReal_lt_top⟩

include rk in
lemma ordinary (j₀ : Core t₁.q t₁.J) (m : j.val ∉ tagsFor t₁ {j₀.val}) :
    TreeVolume.Control a₀ A.T (ceilingR (priceData A bg ch a₀))
      (massLimit A (priceData A bg ch a₀) t₁.q (tagsFor t₁ {j₀.val}) (nu bg) j.val)
      (ordinaryCost A bg ch a₀) (directLaw Q ch a₀ j₀ j) := by
  have v := directControl sheet j₀ j.val
  rw [roughLimit,ite_eq_right m,ite_eq_right (free_change rk _ j.2).2.2] at v
  exact v

def speedPrice (A : Cover.Family) (ch : FixedChoice bg err h₀) (a : ℝ) :=
  ENNReal.ofReal (ordinaryCost A bg ch a) * ENNReal.ofReal (A.T - -a) *
    ENNReal.ofReal (257*unitBallVolumeR3*breadth bg A.b^2)

include rk in
lemma speedCost (mp : 0 < M) (j₀ : Core t₁.q t₁.J) :
    directLaw Q ch a₀ j₀ j₀ (smallVelocity (breadth bg A.b * M)) ≤
      speedPrice A ch a₀ * ENNReal.ofReal (M^2) := by
  unfold speedPrice
  rw [mul_assoc _ (ENNReal.ofReal (257*_*_)),← ENNReal.ofReal_mul' (sq_nonneg M),
    mul_assoc (257*unitBallVolumeR3),←mul_pow]
  exact Mount.velocity_cost (ordinary rk sheet j₀ (fun u => u.2.2 (mem_singleton _)))
    (zero_lt_one.trans_le (ceilingR_one sheet.sound)) (mul_pos (breadth_pos ..) mp)


end
end NewtonI.Interval

