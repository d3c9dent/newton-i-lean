import NewtonI.Interval.Spike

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

variable (st : P.Stopped) (large : P.N^(-P.L.a/2) < P.G.star f)
 (iso : P.G.isolated P.L f) (low : P.G.w f ≤ P.N^P.L.lamStar)

include st large in
lemma large_w : P.N^(-(1:ℝ)/10000) ≤ P.G.w f := by
  have u := (tiny P.L)
  have l := P.star_le_Z_weight (e:=f)
  have b : (P.G.path f).Z ≤ P.N^P.L.nu := (P.zLog f).trans (P.sizes st).log
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos P.nn P.L.nu)).mp
  refine le_trans ?_ (large.le.trans (l.trans (mul_le_mul_of_nonneg_right b (P.G.ww _).le)))
  rw [←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [u.1,u.2.2.1])

include st large iso low in
lemma large_q : P.N^(-(1:ℝ)/100) ≤ P.G.Q f := by
  have pr := (P.sizes st).profiles f iso
  have k := (P.sizes st).small
  have kp := zero_lt_one.trans_le (P.sizes st).one
  have qp := P.G.QQ f
  have h := pr.D.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right k qp.le)
    (pr.base.trans (mul_le_mul k low (P.G.ww _).le (Real.rpow_nonneg P.nn.le _)))
    (by rw [P.G.height]; have := P.nn; change 0 ≤ P.N * _ * _; positivity)
    (mul_nonneg (Real.rpow_nonneg P.nn.le _) qp.le))
  have z := large.le.trans h
  rw [mul_right_comm _ (P.G.Q f),←Real.rpow_add P.nn,←Real.rpow_add P.nn] at z
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos P.nn (P.L.chi+(P.L.chi+P.L.lamStar)))).mp
  refine le_trans ?_ z
  rw [←Real.rpow_add P.nn]
  obtain ⟨_,b,c,d⟩ := tiny P.L
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [b,c,d])

include st large iso in
lemma large_pq : P.G.p f * P.G.Q f ≤ P.N^(-(2:ℝ)/5) := by
  have w := (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num :
    -(1:ℝ)/10 ≤ -(1:ℝ)/10000)).trans (large_w st large)
  have h := pQ_of_weight P st f iso w
  have b : Real.sqrt 41 * P.C ^ 3 ≤ P.K :=
    Local.Edges.common_le P.unit_C (show 3 ≤ 13 by decide)
      (by rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 288)]; norm_num)
  refine h.trans ((mul_le_mul_of_nonneg_right (b.trans (P.sizes st).small)
    (Real.rpow_nonneg P.nn.le _)).trans ?_)
  rw [←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [(tiny P.L).2.2.2])

include st large iso low in
lemma large_h : P.G.h f ≤ P.N^(-(1:ℝ)/5) := by
  have q := large_q st large iso low
  rw [Local.Edges.h,div_le_iff₀ (P.G.QQ f)]
  apply (mul_le_mul_iff_left₀ (P.G.QQ f)).mp
  rw [mul_assoc _ (P.G.Q f),←sq]
  refine (large_pq st large iso).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg P.nn.le _) q 2) (Real.rpow_nonneg P.nn.le _)))
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by norm_num)

end
end NewtonI.Interval
