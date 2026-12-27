import NewtonI.Near.Signal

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

/-- Lower half of pheight, with the angular threshold left variable for interval tests. -/
lemma height_floor (stop : P.Stopped) (iso : P.G.isolated P.L e)
    {r d : ℝ} (small : P.K ≤ P.N^r) (deep : P.N^(-d) ≤ P.G.θ e) :
    P.N^(1-r-2*d) * P.G.Q e^2 ≤ P.G.w e := by
  have p := P.nn
  have v : P.N * P.G.Q e^2 * (P.N^(-d))^2 ≤ P.N^r * P.G.w e := by
    refine le_trans ?_ (((P.sizes stop).profiles e iso).base.trans
      (mul_le_mul_of_nonneg_right small (P.G.ww e).le))
    rw [P.G.height]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg p.le _) deep 2)
      (mul_nonneg p.le (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p r)
  refine le_trans (le_of_eq ?_) v
  rw [←mul_assoc,←Real.rpow_add p,mul_right_comm P.N,←Real.rpow_mul_natCast p.le,
    mul_comm P.N,←Real.rpow_add_one p.ne']
  congr 2;push_cast;ring

lemma priced (m : Physical.Matches bg A A.n) (g : Ready bg P) (o : Only P J₀ e)
    (z : P.G.fuse P.L e ∨ P.N^(-2*iota) ≤ P.G.θ e) :
    P.N^((1:ℝ)-1/10000) * P.G.Q e^2 ≤ P.G.w e := by
  have d := Anchor.nu_gap bg
  norm_num [mu₁] at d
  rcases z with v|v
  · have a := P.G.fuse_weight P.L (P.sizes g.stop) v
    have f : P.G.Q e ≤ P.N^(-(1/3:ℝ)+nu bg) := by rw [←g.coeff];exact v
    rw [g.coeff] at a
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.G.QQ e).le f 2)
      (Real.rpow_nonneg P.nn.le _)).trans (le_trans ?_ a)
    rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn]
    exact Real.rpow_le_rpow_of_exponent_le P.one (by push_cast;linarith)
  have h := P.pin_K_bound (matches_profile m) A.large
  refine le_trans ?_ (height_floor g.stop (o.iso g.stop)
    (h.trans ((wallet_slack bg A).trans g.pay)) (d:=2*iota) (by rw [←neg_mul];exact v))
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le P.one ?_) (sq_nonneg _)
  norm_num [iota];linarith

def topQ (N M : ℝ) := N^((M-1+1/10000)/2)
lemma top_pos (p : 0 < N) : 0 < topQ N M := Real.rpow_pos_of_pos p _
lemma top_sq (p : 0 < N) : topQ N M ^ 2 = N^(M-1+1/10000) := by
  rw [topQ,←Real.rpow_mul_natCast p.le];congr 1;push_cast;ring

lemma ceiling (p : 0 < N) {x : ℝ} (h : N^((1:ℝ)-1/10000)*x^2 ≤ N^M) : x ≤ topQ N M := by
  have a : x^2 ≤ topQ N M^2 := by
    rw [top_sq p]
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p ((1:ℝ)-1/10000))
    rw [←Real.rpow_add p,show 1-1/(10000:ℝ)+(M-1+1/10000) = M by ring];exact h
  nlinarith only [a,top_pos (M:=M) p]


end
end NewtonI.Near

