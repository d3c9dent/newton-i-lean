import NewtonI.Interval.Charge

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

lemma coeff {b c z l d : ℝ} (hn : 1 ≤ N)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hl : 1 ≤ l)
    (ub : b ≤ N^(1/100:ℝ)) (uc : c ≤ N^(1/100:ℝ)) (ul : l ≤ N^(1/100:ℝ))
    (uz : Real.sqrt z ≤ Real.sqrt l) (ud : d < 1/10000)
    (h4 : 4 ≤ N^(1/100:ℝ)) (p : LocalTestParams) :
    2 * (2*b*N⁻¹ + 2*c*(1+l)^2*Real.sqrt z*N^(-(1:ℝ)/6)*N^(d/2)) ≤ N^(-p.nu) := by
  have pn := zero_lt_one.trans_le hn
  let Y := N^(1/100:ℝ)
  have y : 0 < Y := by unfold Y; positivity
  have a : (2:ℝ) ≤ Y := by exact le_trans (by norm_num) h4
  have x : 1+l ≤ Y^2 := by
    have g : 2*Y ≤ Y^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right a y.le
    exact le_trans (by change l ≤ Y at ul;linarith only [ul,hl]) g
  have j : Real.sqrt z ≤ Y := uz.trans (((Real.sqrt_le_left (zero_le_one.trans hl)).mpr
    (by nlinarith only [hl])).trans ul)
  have i : N⁻¹ ≤ N^(-(1:ℝ)/6) := by
    rw [←Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have q : N^(d/2) ≤ Y := Real.rpow_le_rpow_of_exponent_le hn (by linarith only [ud])
  have y₂ : 2*b*N⁻¹ ≤ Y^8*N^(-(1:ℝ)/6) := by
    have z : 2*b ≤ Y^8 := (mul_le_mul a ub hb y.le).trans
      ((sq Y).ge.trans (pow_le_pow_right₀ (one_le_two.trans a) (by decide)))
    exact mul_le_mul z i (by positivity) (by positivity)
  have y₃ : 2*c*(1+l)^2*Real.sqrt z*N^(-(1:ℝ)/6)*N^(d/2) ≤ Y^8*N^(-(1:ℝ)/6) := by
    calc
      _ ≤ Y*Y*(Y^2)^2*Y*N^(-(1:ℝ)/6)*Y := by
        have : 0 ≤ l := zero_le_one.trans hl
        gcongr
      _ = _ := by ring
  refine le_trans (b:=4*(Y^8*N^(-(1:ℝ)/6))) (by linarith only [y₂,y₃]) ?_
  refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ Y^8*N^(-(1:ℝ)/6))).trans ?_
  unfold Y
  rw [←Real.rpow_mul_natCast pn.le,←Real.rpow_add pn,←Real.rpow_add pn]
  apply Real.rpow_le_rpow_of_exponent_le hn
  push_cast; linarith only [(tiny p).1]

lemma spike (s : PrefixOK P ch C₀) (mt : Matches bg A A.n)
    (tr : P.traceSize) (li : P.light) (hf : P.G.w f ≤ P.N^lamStar bg) (p : LocalTestParams) :
    (P.G.μ f).real (P.speedBad f) ≤ P.G.H p * P.G.w f := by
  have hw : P.G.w f ≤ P.N^P.L.lamStar := by rw [L_spec s];exact hf
  have b := P.pow_budget h₀ mt.2.1 mt.2.2.1 s.scale
  have u : P.N^(d2 bg/4) ≤ P.N^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [d2_lt bg])
  have v : P.N^P.L.nu ≤ P.N^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [(tiny P.L).1])
  rw [P.speedBad_mass_eq]
  refine (P.speed_exception_mass s.stop tr li f hw).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff P.one (pow_nonneg A.bp.le _) (pow_nonneg A.bp.le _)
    (P.G.path f).LL.le (b.2.trans u) (b.1.trans u) ((P.sizes s.stop).log.trans v)
    (P.sqrtZ_le_log f) (tiny P.L).2.1 ((P.sizes s.stop).four.trans v) p) (P.G.ww f).le

end
end NewtonI.Interval

