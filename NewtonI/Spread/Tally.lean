import NewtonI.Spread.Fees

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

def degree (p k : ℕ) := 1000*(p+1)*(k+1)

lemma tally_bound (g : LagFixed B L k b) (c : Bound b C 16) (r : Bound b R 8)
    (w : Bound b W 3) (f : Bound b u₁ 1) (y : Bound b u₂ (2*p+50))
    (m : (count N:ℝ) ≤ b) :
    Charge b (Layout.tally B L C R N u₂ W u₁ k) (degree p k) := by
  have h := g.scale
  have o := literal h (x:=1) (by norm_num)
  have d := literal h (x:=2) (by norm_num)
  have z := literal h (x:=3) (by norm_num)
  have e := literal h (x:=8) (by norm_num)
  have t := tall_bound h w
  have post := ((z.mul y).mul f).add (e.mul ((t.add o).pow 2))
  have q := Charge.number c.large m
  have num := Charge.number c.large (show (k:ℝ) ≤ b by linarith only [g.size])
  have pen := (y.pay.pow k).mul ((q.pow 2).pow k)
  have base := ((d.mul post).pay.mul pen).mul (allowance_bound g c r)
  refine ((num.pow 2).mul ((q.pow 3).mul base)).weak ?_
  unfold degree
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
  omega

lemma degree_paid (bg : Background) :
    (degree bg.p (heightCap bg):ℝ) ≤ seedPower bg := by
  unfold seedPower ledgerPower Settings.power degree heightCap
  push_cast
  have s : 1 ≤ (Gcut bg:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h : (seedLimit bg:ℝ)+1+1 ≤ 2*(((seedLimit bg:ℝ)+1)^2*((Gcut bg:ℝ)+1)^2) := by
    have k := one_le_pow₀ s (n:=2)
    nlinarith only [Nat.cast_nonneg (α:=ℝ) (seedLimit bg),sq_nonneg (seedLimit bg:ℝ),
      mul_le_mul_of_nonneg_left k (sq_nonneg ((seedLimit bg:ℝ)+1))]
  refine le_trans (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1000*((bg.p:ℝ)+1) by positivity)) ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) bg.pTube])
    (by positivity)

lemma degree_spent (bg : Background) (h : 0 < err) :
    kappa bg err * (degree bg.p (heightCap bg):ℝ) ≤ seedTau bg := by
  refine le_trans (mul_le_mul_of_nonneg_left (degree_paid bg) (kappa_pos bg h).le)
    ((Seed.seed_budget bg h).le.trans ?_)
  have e := eps_seed bg h
  unfold seedEta at e
  linarith only [e,seedTau_pos bg]

lemma charge_paid (h : Charge b u' (degree bg.p (heightCap bg)))
    (n : 1 ≤ N) (q : b = N^(kappa bg err)) (h₀ : 0 < err) :
    u' ≤ ENNReal.ofReal (N^(seedTau bg)) := by
  refine h.le.trans ?_
  rw [←ENNReal.ofReal_pow (zero_le_two.trans h.large),q,←Real.rpow_mul_natCast (zero_le_one.trans n)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le n (degree_spent bg h₀))


end
end NewtonI.Spread

