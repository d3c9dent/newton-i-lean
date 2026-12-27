import NewtonI.Chord.Scales

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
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

open NewtonI.Tree (physicalEdge)
namespace Pivot
variable {k₀ : ℝ} (rates : Rates k₀ W C H₁ P.N)

lemma radius_hit {r q : ℝ} (pn : 1 ≤ N) (p : 0 ≤ r) (m : 0 ≤ q)
    (eq : r*min 1 (r+q) ≤ fanInner N) : r ≤ broad N := by
  have s : fanInner N ≤ broad N ^ 2 := by
    unfold fanInner broad
    rw [←Real.rpow_mul_natCast (zero_le_one.trans pn)]
    exact Real.rpow_le_rpow_of_exponent_le pn (by norm_num [gamma0])
  have a := eq.trans s
  have l : 0 ≤ broad N := Real.rpow_nonneg (zero_le_one.trans pn) _
  have k : broad N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pn (by norm_num)
  rcases min_choice (1:ℝ) (r+q) with d|d
  · rw [d,mul_one] at a
    exact a.trans (by nlinarith)
  rw [d] at a
  nlinarith only [a,mul_nonneg p m,l,p]

include rates in
lemma touched {i j : Fin A.n}
    (eq : ‖P.P.X i t-P.P.X j t‖ *
      min 1 (‖P.P.X i t-P.P.X j t‖ + ‖P.P.V i t-P.P.V j t‖ +
        (Real.sqrt (P.N * ‖P.P.X i t-P.P.X j t‖))⁻¹) ≤ fanInner P.N)
    (a : ‖z - P.P.z t i‖ ≤ secondary P.N) (b : ‖z' - P.P.z t j‖ ≤ secondary P.N) :
    Hit P.N z z' := by
  obtain ⟨u,v,w,_,_,_,p⟩ := small_scale rates.pn
  have l : ‖z.1-z'.1‖ ≤ secondary P.N + ‖P.P.X i t-P.P.X j t‖ + secondary P.N :=
    move_cost ((norm_fst_le _).trans a) ((norm_fst_le _).trans ((norm_sub_rev ..).le.trans b))
  constructor
  · rw [add_assoc] at eq
    have g := radius_hit rates.pn (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))) eq
    linarith only [g,l,rates.sec,u,v,w]
  intro m
  have k : ‖z.2-z'.2‖ ≤ secondary P.N + ‖P.P.V i t-P.P.V j t‖ + secondary P.N :=
    move_cost ((norm_snd_le _).trans a) ((norm_snd_le _).trans ((norm_sub_rev ..).le.trans b))
  let r := ‖P.P.X i t-P.P.X j t‖
  have g := low_q p (norm_nonneg (P.P.X i t-P.P.X j t)) (inv_nonneg.mpr (Real.sqrt_nonneg (P.N*r)))
    (show floorV P.N/4 ≤ ‖P.P.V i t-P.P.V j t‖ by
      linarith only [m,k,rates.sec,rates.high.2.2,rates.fast_enough,u])
  have y : r ≤ thin P.N/2 := by
    apply le_of_mul_le_mul_right _ rates.high.1
    have k₁ := (mul_le_mul_of_nonneg_left g (norm_nonneg _)).trans eq
    unfold r
    linarith only [k₁,rates.chord]
  unfold r at y
  linarith only [l,y,rates.sec,u]
end Pivot

end
end NewtonI.Chord
