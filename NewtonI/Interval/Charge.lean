import NewtonI.Interval.Hit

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

lemma tiny (l : LocalTestParams) : l.nu < 1/1000000 ∧ l.lamStar < 1/10000 ∧
    l.a < 1/10000 ∧ l.chi < 1/1000000 := by
  have w := l.hlamStar_lt
  have a := l.hlam_lt
  norm_num at w a
  rw [l.a_eq,LocalTestParams.chi]
  exact ⟨by linarith only [l.hnu_lt,a],by linarith only [w],
    by linarith only [a],by linarith only [l.hnu_lt,a]⟩

lemma D_nn (P : Trial A) (f : Physical.Edge A.n) (J : Set ℝ) : 0 ≤ P.G.D f J :=
  setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
    inter_subset_right (ae_restrict_of_forall_mem measurableSet_Icc fun _ ht =>
      (P.G.path f).D_nn ht))

lemma D_subset {J : Set ℝ} (sub : J ∩ Ioc 0 P.P.s ⊆ E₀) (me : MeasurableSet E₀) :
    P.G.D f J ≤ (P.G.path f).Z * (P.G.μ f).real E₀ := by
  let Y := P.G.path f
  have eq : J ∩ Ioc (0:ℝ) Y.s =ᵐ[volume] J ∩ Icc 0 Y.s :=
    by
      filter_upwards [show Ioc (0:ℝ) Y.s =ᵐ[volume] Icc 0 Y.s from Ioc_ae_eq_Icc] with t ht
      exact and_congr_right fun _ => ht
  unfold Local.Edges.D
  rw [show (P.G.path f).J = Icc 0 Y.s from rfl,←setIntegral_congr_set eq]
  have hq : ∀ t ∈ E₀ ∩ Icc (-Y.d) Y.s, Y.qHat t ≤ 1 := by
    intro t ht
    exact Y.scale_upper _ ⟨le_max_right ..,_root_.max_le ht.2.2 Y.origin⟩
  refine (P.setIntegral_D_le_dStar (e:=f) inter_subset_right sub me).trans ?_
  simpa only [mul_one] using (P.G.extra f).dStar_bound me zero_le_one hq

lemma D_bound (P : Trial A) (f : Physical.Edge A.n) (J : Set ℝ) :
    P.G.D f J ≤ Real.log P.N * P.G.w f := by
  refine (P.integral_D_le_star (e:=f) inter_subset_right).trans ((P.star_le_Z_weight (e:=f)).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (zero_le_one.trans (P.G.path f).LL.le) (P.G.path f).cost_one) (P.G.ww f).le

def cost (P : Trial A) (p : LocalTestParams) (s₁ s₂ : ℝ) (f : Physical.Edge A.n) :=
  ENNReal.ofReal (P.N^(10*p.chi)*P.G.D f (Icc s₁ s₂))

include hit in
lemma charged : 1 ≤ ∑ f ∈ P.G.neighbors e, min (cost P p s₁ s₂ f) 1 := by
  by_cases ha : ∃ f ∈ P.G.neighbors e, 1 ≤ cost P p s₁ s₂ f
  · obtain ⟨f,m,l⟩ := ha
    exact (min_eq_right l).symm.le.trans (Finset.single_le_sum
      (f:=fun f => min (cost P p s₁ s₂ f) 1) (fun _ _ => bot_le) m)
  push Not at ha
  rw [Finset.sum_congr rfl (fun f m => min_eq_left (ha f m).le)]
  have g := mul_le_mul_of_nonneg_left hit.sum (Real.rpow_nonneg P.nn.le (10*p.chi))
  rw [←Real.rpow_add P.nn,show 10*p.chi + -10*p.chi = 0 by ring,Real.rpow_zero] at g
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_le_ofReal g).trans_eq ?_
  unfold Local.Edges.totalD cost
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (Real.rpow_nonneg P.nn.le _) (D_nn ..))]

end
end NewtonI.Interval


