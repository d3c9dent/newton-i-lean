import NewtonI.Plain.Slack

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

open Coarse

def capFee (ch : FixedChoice bg err h₀) (a : ℝ) :=
  |TreeVolume.bridgeFee bg.T a (radius₀ bg h₀) ch.A₀|

structure Allow (ch : FixedChoice bg err h₀) (a : ℝ) (n : ℕ) : Prop where
  ge : 3 ≤ (n:ℝ)
  t : Single.TubeBudget bg err
  keys : Cover.prefactor bg.M + 1 ≤ (n:ℝ)^(lam bg/2)
  cost : 66 * capFee ch a ≤ (n:ℝ)^(lam bg/4)
  logs : Real.log n ^ 2 ≤ (n:ℝ)^(lam bg/2)

lemma allow (ch : FixedChoice bg err h₀) (a : ℝ) (t : Single.TubeBudget bg err) :
    ∀ᶠ n : ℕ in atTop, Allow ch a n := by
  have h := lam_pos bg
  filter_upwards [eventually_ge_atTop 3,
    ((tendsto_rpow_atTop (by positivity : 0 < lam bg/2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (Cover.prefactor bg.M+1),
    ((tendsto_rpow_atTop (by positivity : 0 < lam bg/4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (66*capFee ch a),
    tendsto_natCast_atTop_atTop.eventually (log_absorb (by positivity : 0 < lam bg/2))]
    with n g k c l
  have m : 3 ≤ (n:ℝ) := by exact_mod_cast g
  refine ⟨m,t,k,c,le_trans ?_ l⟩
  have x := one_lt_log_of_three_le m
  exact (pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left zero_le_one) 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr x.le))

variable (al : Allow ch a A.n) (m : Physical.Matches bg A A.n) (b : A.b = (qChoice bg err h₀).b A.n)
include al m b

lemma Allow.labels : (A.keys.card:ℝ)+1 ≤ (A.n:ℝ)^lam bg := by
  have g : 1 ≤ (A.n:ℝ) := by linarith only [al.ge]
  have x := A.key_count
  rw [b,matches_tube m,m.2.2.2.1] at x
  have v : 0 ≤ Cover.prefactor bg.M := by unfold Cover.prefactor; positivity
  let N := (A.n:ℝ)
  have l := lam_pos bg
  have u : ((qChoice bg err h₀).b A.n)^(60*bg.pTube+6) ≤ N^(lam bg/2) := by
    change (N^kappa bg err)^(60*bg.pTube+6) ≤ _
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le g (by push_cast; exact cover_slack bg h₀ al.t)
  have he := x.trans (mul_le_mul_of_nonneg_left u v)
  calc
    _ ≤ (Cover.prefactor bg.M + 1)*N^(lam bg/2) := by
      have h : 1 ≤ N^(lam bg/2) := Real.one_le_rpow g (by positivity)
      linarith only [he,h]
    _ ≤ N^(lam bg/2)*N^(lam bg/2) :=
      mul_le_mul_of_nonneg_right al.keys (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity),add_halves]

lemma Allow.boost_cost :
    Tree.boost (priceData A bg ch a) (capD A) ≤ 66 * (A.n:ℝ)^(lam bg/4) := by
  have g : 1 ≤ (A.n:ℝ) := by linarith only [al.ge]
  have p : 1 ≤ A.b := by
    rw [b];exact Real.one_le_rpow g (kappa_pos bg h₀).le
  have e : Physical.Prefix.profilePower A = bg.p := by
    unfold Physical.Prefix.profilePower Background.p
    rw [m.2.1,m.2.2.1]
  change (1 + A.b)*(1+32*A.b^(2*Physical.Prefix.profilePower A)) ≤ _
  rw [e]
  calc
    _ ≤ (2*A.b)*(33*A.b^(2*bg.p)) := by
      have q := one_le_pow₀ p (n:=2*bg.p)
      gcongr <;> linarith
    _ = 66*A.b^(1+2*bg.p) := by rw [pow_add,pow_one];ring
    _ ≤ _ := by
      rw [b]
      change 66*((A.n:ℝ)^kappa bg err)^(1+2*bg.p) ≤ _
      rw [←Real.rpow_mul_natCast (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le g (by push_cast; exact boost_slack bg h₀)) (by norm_num)


lemma Allow.office_bound {δ : ℝ} (band : Restore.Band bg δ) :
    office A bg ch a δ ≤ FirstEquality.power A.n (25*lam bg) := by
  let N := (A.n:ℝ)
  have g : 1 ≤ N := by dsimp [N]; linarith only [al.ge]
  have p := zero_lt_one.trans_le g
  have t := al.boost_cost m b
  have h : 0 ≤ Tree.boost (priceData A bg ch a) (capD A) :=
    (mul_nonneg (add_nonneg zero_le_one A.bp.le) (add_nonneg zero_le_one (capD_pos A).le))
  rw [office,bridgePrice,←ENNReal.ofReal_mul h]
  apply ENNReal.ofReal_le_ofReal
  have z : TreeVolume.surcharge (priceData A bg ch a).N δ
      (priceData A bg ch a).T (priceData A bg ch a).a (priceData A bg ch a).R
      (priceData A bg ch a).A₀ ≤ capFee ch a * N^(lam bg/2) * N^(12*δ) := by
    change TreeVolume.bridgeFee A.T a (radius₀ bg h₀) ch.A₀ * Real.log N ^ 2 * N^(12*δ) ≤ _
    rw [m.2.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) al.logs (sq_nonneg _)
      (abs_nonneg _)) (Real.rpow_nonneg p.le _)
  have f : 0 ≤ capFee ch a := abs_nonneg _
  refine (mul_le_mul_of_nonneg_left z h).trans
    ((mul_le_mul_of_nonneg_right t (by positivity)).trans ?_)
  calc
    _ = (66*capFee ch a)*N^(lam bg/4)*N^(lam bg/2)*N^(12*δ) := by dsimp [N];ring
    _ ≤ N^(lam bg/4)*N^(lam bg/4)*N^(lam bg/2)*N^(12*δ) := by
      gcongr
      exact al.cost
    _ ≤ _ := by
      rw [←Real.rpow_add p,←Real.rpow_add p,←Real.rpow_add p]
      exact Real.rpow_le_rpow_of_exponent_le g (by linarith only [band.2])

end
end NewtonI.Plain
