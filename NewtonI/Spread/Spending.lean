import NewtonI.Spread.Tally

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


variable {b u₁ u₂ v₁ v₂ : ℝ} {i j l p : ℕ} {u' v' : ℝ≥0∞}

open NewtonI.Tree (PriceData priceData ceilingR floorCoeff boost capD rangeX)
open CoulombR3.Section3.Spread (count)
variable {F : PriceData}

open NewtonI.Seed NewtonI.Coordinates
open FirstEquality (power)
variable {a₁ b₁ : ℝ}

lemma tests_one (bg : Background) (h₀ : 0 < err) : 1 ≤ trials (Tree.scaleRange bg h₀) := by
  have h : 1 ≤ (Gcut bg:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp (Gcut_pos bg)))
  unfold trials CoulombR3.Section3.Coordinates.Range.g
  change 1 ≤ 3 * (Gcut bg:ℝ)
  linarith only [h]

structure Spending (ch : FixedChoice bg err h₀) (a₀ : ℝ) (B : Coarse.Kit)
    (L : RoughSpatialField) (n : ℕ) : Prop where
  big : 3 ≤ (n:ℝ)
  fixed : Fixed ch a₀ ((n:ℝ)^(kappa bg err)) B L
  logs : Real.log n ≤ (n:ℝ)^(kappa bg err)
  bins : (count n:ℝ) ≤ (n:ℝ)^(kappa bg err)
  tests : trials (Tree.scaleRange bg h₀) ≤ (n:ℝ)^(lam bg)
  thin : ∀ {A : Cover.Family}, Physical.Matches bg A n → ∀ P : Trial A,
    P.q = qChoice bg err h₀ → Narrow P bg

theorem spending (ch : FixedChoice bg err h₀) (a₀ : ℝ) (B : Coarse.Kit) (L : RoughSpatialField) :
    ∀ᶠ n : ℕ in atTop, Spending ch a₀ B L n := by
  have k := kappa_pos bg h₀
  have u := (tendsto_rpow_atTop k).comp tendsto_natCast_atTop_atTop
  have v := (tendsto_rpow_atTop (lam_pos bg)).comp tendsto_natCast_atTop_atTop
  have p : 0 ≤ 6/Real.log 2+1 := by have : 0 < Real.log 2 := Real.log_pos (by norm_num);positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3:ℝ),
    u.eventually (fixed ch a₀ B L),eventually_log_le_rpow _ k,
    eventually_const_mul_log_mul_rpow_le p k,
    v.eventually_ge_atTop (trials (Tree.scaleRange bg h₀)),narrow_eventual bg h₀]
    with n big f l m t j
  simp only [Real.rpow_zero,mul_one] at m
  exact ⟨big,f,l,(count_le big).trans m,t,j⟩

def capC (A : Cover.Family) (bg : Background) (B : Coarse.Kit) (L : RoughSpatialField)
    (F : PriceData) := roomC bg A.b (ceilingR F) B L

def overall (A : Cover.Family) (bg : Background) (h₀ : 0 < err)
    (B : Coarse.Kit) (L : RoughSpatialField) (F : PriceData) :=
  Layout.tally B L (capC A bg B L F) (roomR bg A.b)
    F.N (volumeFee F (capD A)) (ceilingR F) (2*trials (Tree.scaleRange bg h₀)) (heightCap bg)

lemma Spending.cap (f : Spending ch a₀ B L A.n) (m : Physical.Matches bg A A.n)
    (eq : A.b = (qChoice bg err h₀).b A.n) :
    overall A bg h₀ B L (priceData A bg ch a₀) ≤ power A.n (seedTau bg) ∧
    tall (ceilingR (priceData A bg ch a₀)) ≤ (A.n:ℝ)^(3:ℝ) := by
  have e : A.b = (A.n:ℝ)^(kappa bg err) := eq
  have g : Fixed ch a₀ A.b B L := e.symm ▸ f.fixed
  have o : 1 ≤ (A.n:ℝ) := by linarith only [f.big]
  have w : Bound A.b (ceilingR (priceData A bg ch a₀)) 3 :=
    g.base.add ((Bound.base g.base.large).pow 2)
  have a := g.rooms w
  have z := g.volume m (.fixed g.base.large (by rw [abs_of_nonneg (Real.log_nonneg o),e];exact f.logs))
  refine ⟨charge_paid (tally_bound g.lag a.1 a.2 w g.tests z (f.bins.trans_eq e.symm)) o e h₀,?_⟩
  have t := (tall_bound g.lag.scale w).weak (show 8 ≤ degree bg.p (heightCap bg) by
    unfold degree; rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one];omega)
  refine (le_abs_self _).trans (t.le.trans ?_)
  rw [e,← Real.rpow_mul_natCast (zero_le_one.trans o)]
  have l := lam_small bg
  norm_num at l
  exact Real.rpow_le_rpow_of_exponent_le o (by
    linarith only [degree_spent bg h₀,Speed.tau_nu bg,nu_small bg,l])


end
end NewtonI.Spread

