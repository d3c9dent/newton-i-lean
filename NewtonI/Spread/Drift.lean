import NewtonI.Spread.Narrow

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


open NewtonI.Seed NewtonI.Coordinates
open NewtonI.Speed (pins height prev)
open NewtonI.Coarse (vector errAt phaseAt)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {u₀ v₀ : t₁.J.verts}

open NewtonI.Speed (Maximal Drift)
lemma narrow_impulse (bg : Background) (P : Trial A) (M : ℝ) (l : A.b^100 ≤ (P.N^(seedTau bg/4)))
    (lg : Real.log P.N ≤ (P.N^(seedTau bg/4))) :
    Prefix.charge P.N A.b (P.N^M) ≤ ((P.N^(seedTau bg/4)))^2 * P.N^(-(1:ℝ)/2+M/2) := by
  have h : 1 ≤ (P.N^(seedTau bg/4)) := Real.one_le_rpow P.one (by have := seedTau_pos bg;positivity)
  have r : Real.sqrt (Real.log P.N) ≤ (P.N^(seedTau bg/4)) :=
    (Real.sqrt_le_sqrt lg).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h,
      le_self_pow₀ h (by decide)⟩)
  unfold Prefix.charge
  rw [mul_div_assoc,Real.sqrt_mul (Real.log_nonneg P.one),←mul_assoc,sq]
  have e : Real.sqrt (P.N^M / P.N) = P.N^(-(1:ℝ)/2+M/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_sub_one P.nn.ne',←Real.rpow_mul P.nn.le]
    congr 1;ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul l r (Real.sqrt_nonneg _) (zero_le_one.trans h))
    (Real.rpow_nonneg P.nn.le _)

lemma Narrow.row (h : Narrow P bg) (m : 0 ≤ M) :
    P.M + (P.q.K:ℝ)*Prefix.charge P.N A.b (P.N^M) ≤
      2*P.N^(-(1/2:ℝ)+(seedTau bg+M/2)) := by
  rw [two_mul]
  refine add_le_add (h.low.trans (Real.rpow_le_rpow_of_exponent_le P.one (by linarith))) ?_
  refine (mul_le_mul h.k (narrow_impulse bg P M h.small h.log)
    (Prefix.charge_nn _ _) (Real.rpow_nonneg P.nn.le _)).trans ?_
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn,←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by push_cast;linarith only [seedTau_pos bg])

lemma bounded_dev (s : P.Stopped) (r : P.traceSize) (l : P.light) (m : Physical.Matches bg A A.n)
    (i : Fin A.n) (ht : t ∈ P.P.J) : ‖Restore.dev P i t‖ ≤ padFee bg A.b := by
  have v := (norm_sub_le ..).trans
    (add_le_add ((norm_sub_le ..).trans (add_le_add (P.speed_b s l i ht)
      ((norm_snd_le _).trans (P.init.compact i)))) (P.field_integral i ht))
  rw [m.2.2.2.1,m.2.2.2.2.1] at v
  refine v.trans ?_
  unfold padFee
  linarith only [P.scale_cost r,sq_nonneg A.b]

lemma precise_drift (h : Narrow P bg) (m : Physical.Matches bg A A.n)
    (s : P.Stopped) (r : P.traceSize) (l : P.light)
    (stop : Halt P bg (subgraph t₁))
    (peak : Maximal P (subgraph t₁) M) (mm : seedEta bg ≤ M) :
    Drift P (subgraph t₁) (padFee bg A.b * tolerance P.N M (seedTau bg)) := by
  intro i hi t ht
  have u := pad_one bg A.b
  have x := (seedEta_pos bg).le.trans mm
  unfold tolerance
  rcases le_total 1 (P.N^(-(1/2:ℝ)+(seedTau bg+M/2))) with e|e
  · rw [min_eq_left e,mul_one]
    exact (bounded_dev s r l m i ht).trans (by linarith only [u])
  rw [min_eq_right e]
  exact ((Speed.bounded_row M s ht (peak.row stop mm hi)).trans (h.row x)).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_nonneg P.nn.le _) u) (by norm_num))

lemma lam_room (bg : Background) : 1000*lam bg ≤ mu₁ := by
  have b : 1 ≤ ((Gcut bg:ℝ)+1)^2 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have k := (lt_div_iff₀ (by positivity)).mp ((lam_seed bg).trans_le
    (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)))
  unfold mu₁
  nlinarith only [k,b,lam_pos bg,mul_le_mul_of_nonneg_left b (lam_pos bg).le]

lemma missing (P : Trial A) (t : Pass bg h₀ H)
    (hi : insideCost t.q t.J = 0 ∨ mu₁ ≤ M) :
    Missing t (padFee bg A.b * tolerance P.N M (seedTau bg)) := by
  intro i h
  have v := hi.resolve_left (positive_inside (t₁:=t) (j:=i) h).ne'
  have g := risk_large P.one v (seedTau_pos bg).le
  refine le_trans ?_ (le_mul_of_one_le_left
    ((Real.rpow_nonneg P.nn.le _).trans g) (pad_one ..))
  exact le_trans (Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [(rate_band bg t.cut).2,lam_room bg,mu₁_pos])) g

lemma accurate [Short B] (a : Aligned P tm B L z₀) (h : Narrow P bg)
    (s : P.Stopped) (r : P.traceSize) (l : P.light)
    (stop : Halt P bg (subgraph t₁))
    (peak : Maximal P (subgraph t₁) M) (mm : seedEta bg ≤ M)
    (hi : insideCost t₁.q t₁.J = 0 ∨ mu₁ ≤ M) :
    Tame P tm B L z₀ (standby bg A.b * tolerance P.N M (seedTau bg)) := by
  have p := (risk P.one ((seedEta_pos bg).le.trans mm) (seedTau_pos bg).le).pos P.nn
  have k := (zero_le_one.trans (pad_one bg A.b))
  have d := precise_drift h a.matchA s r l stop peak mm
  intro y t ht
  refine (a.separation (mul_nonneg k p.le) d (missing P t₁ hi) y ht).trans ?_
  rw [standby,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) k) p.le

end
end NewtonI.Spread
