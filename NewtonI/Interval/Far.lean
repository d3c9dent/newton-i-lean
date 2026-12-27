import NewtonI.Interval.Large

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

variable {r₁' r₂' : ℝ}
 (centre : |r₁' - P.G.τ e| ≤ P.G.H p)
 (far : ¬ |r₂' - r₁'| ≤ 5 * P.G.H p)
 (ok : r₂' ∉ edgeException P f (d2 bg))

lemma farther {x : ℝ} (a : |x-P.G.τ e| ≤ 2 * P.G.H p)
    (b : |r₁' - P.G.τ e| ≤ P.G.H p) (c : ¬ |r₂' - r₁'| ≤ 5 * P.G.H p) :
    2 * P.G.H p < |x-r₂'| := by
  rw [abs_sub_comm]
  linarith only [c,abs_sub_le r₂' x r₁',abs_sub_le x (P.G.τ e) r₁',
    a,b,abs_sub_comm r₁' (P.G.τ e)]

include st large iso in
lemma isolated_tail (p : LocalTestParams) :
    P.G.outer f (P.N^(1/100:ℝ) * P.G.h f) ≤ P.G.H p * P.G.w f := by
  have h := ((P.sizes st).profiles f iso).tail (P.N^(1/100:ℝ))
    (Real.one_le_rpow P.one (by norm_num))
  have q : ( (P.N^(1/100:ℝ)) ^ 2)⁻¹ = P.N^(-(1:ℝ)/50) := by
    rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_neg P.nn.le]
    norm_num
  have j := (large_pq st large iso).trans (Real.rpow_le_rpow_of_exponent_le P.one
    (by norm_num : -(2:ℝ)/5 ≤ -1/50))
  have r : (2:ℝ) ≤ P.N^P.L.nu := le_trans (by norm_num) (P.sizes st).four
  rw [q] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (P.G.ww _).le)
  refine le_trans (mul_le_mul (P.sizes st).small (show P.N^(-(1:ℝ)/50)+P.G.p f*P.G.Q f ≤
     P.N^P.L.nu * P.N^(-(1:ℝ)/50) from (show _ ≤ 2 * P.N^(-(1:ℝ)/50) by linarith only [j]).trans
        (mul_le_mul_of_nonneg_right r (Real.rpow_nonneg P.nn.le _)))
    (add_nonneg (Real.rpow_nonneg P.nn.le _) (mul_pos (P.G.pp f) (P.G.QQ f)).le)
    (Real.rpow_nonneg P.nn.le _)) ?_
  rw [←Real.rpow_add P.nn,←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [(tiny P.L).1,(tiny P.L).2.2.2,(tiny p).1])

include hit st large low centre far ok in
lemma away :
    (P.G.μ f).real (Icc s₁ s₂) ≤ P.G.H p * P.G.w f := by
  have := (P.G.extra f).ω.finite
  by_cases h : P.G.isolated P.L f
  · refine le_trans (measureReal_mono ?_) (isolated_tail st large h p)
    have a := edgeException_centre P f h
      ((Real.rpow_le_rpow_of_exponent_le P.one (by norm_num :
        -(1:ℝ)/10 ≤ -(1:ℝ)/10000)).trans (large_w st large)) ok
    have q : |r₂'-P.G.τ f| ≤ P.N^d2 bg * P.G.h f := le_of_not_gt a
    have b : P.N^(1/100:ℝ)*P.G.h f ≤ P.G.H p := by
      refine (mul_le_mul_of_nonneg_left (large_h st large h low) (Real.rpow_nonneg P.nn.le _)).trans ?_
      rw [←Real.rpow_add P.nn]
      exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [(tiny p).1])
    have d := q.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [d2_lt bg] : d2 bg ≤ 1/100)) (P.G.hh f).le)
    intro t ht
    change P.N^(1/100:ℝ)*P.G.h f < |t-P.G.τ f|
    linarith only [farther (hit.window _ ht) centre far,d,b,
      abs_sub_le t (P.G.τ f) r₂',abs_sub_comm (P.G.τ f) r₂']
  have recently := (((P.proposition_local st).classes f).resolve_left h).resolve_left large.not_ge
  have sub : Icc s₁ s₂ ⊆ recentBad P f := by
    intro t ht
    by_contra bad
    have le := recent_diam P f bad (edgeException_recent P f recently large ok)
    have c : P.G.Δ ≤ P.G.H p := Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [(tiny p).1])
    linarith only [le,c,farther (hit.window _ ht) centre far]
  have eq : (P.G.μ f).real (recentBad P f) = P.G.R f := (recentCentre_spec P f).2.symm
  refine (measureReal_mono sub).trans (eq.le.trans (recently.2.trans ?_))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (large_w st large) (Real.rpow_nonneg P.nn.le _))
  change P.N^(-(1/1000:ℝ)) ≤ P.N^(-p.nu) * _
  rw [←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [(tiny p).1])

end
end NewtonI.Interval

