import CoulombR3.Section3.RestoreEnvelope
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size
variable {N α β γ σ : ℝ}

def fraction (v N : ℝ) := N^(-(3*v))
def aim (η v Y N : ℝ) := fraction v N * (boxScaleP0 N η+Y)

lemma frac_id (_vp : 0 < v) (np : 0 < N) :
    amp v N * (amp v N * drag v N) = N^(-(4*v)) := by
  unfold drag amp
  rw [← Real.rpow_add np,← Real.rpow_add np]; congr 1; ring

lemma shrink (w : Coordinates.Range) (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℝ} (k : 0 ≤ K) (c : 0 ≤ C) (dp : 0 < D) (vp : 0 < v)
    (low : 10*v ≤ p.nu) :
    ∀ᶠ n : ℕ in atTop, ∀ η Y : ℝ, 100*v < η → 0 ≤ Y →
      combined w B p K C D η v Y n ≤ aim η v Y n := by
  have l := p.hlam_lt
  norm_num at l
  have sm : -(1/3:ℝ)+v ≤ -(10*v) := by linarith [p.hnu_lt]
  obtain ⟨n₀,o⟩ := bulk_exists_log_pow_le_rpow (by positivity : 0 < 3*v) 1 (100*D) (by positivity)
  have z : 0 ≤ F₂ w B K C := by
    have := B.hL0
    have j := F₁_pos w
    have t := coeffSlow_pos B c
    unfold F₂ gain
    positivity
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually
      (power' (by linarith : -(4*v) < -(3*v)) z)] with n hn n3 price η Y e a
  have n1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have np := zero_lt_one.trans n1
  have w₀ : width D n ≤ amp v n := by simpa [width,amp] using o n hn
  let N := (n:ℝ)
  have r : 1 ≤ amp v N := Real.one_le_rpow n1.le (by positivity)
  have b := boxScaleP0_pos (d:=η) np
  have p₀ := add_nonneg b.le a
  have q : 0 ≤ drag v n := by unfold drag; positivity
  have y : Y*drag v n ≤ drag v n*(boxScaleP0 n η+Y) :=
    (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left b.le) q)
  have cap : R η n ≤ drag v n*boxScaleP0 n η := by
    rw [boxScaleP0_eq_rpow np]
    unfold R drag
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n1.le (by linarith)
  have q₀ := cap.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right a) q)
  have s : scale v n * Y ≤ drag v n * (boxScaleP0 n η+Y) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1.le sm) a).trans y
  have hν : Y*hν p n ≤ drag v n*(boxScaleP0 n η+Y) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1.le (neg_le_neg low)) a).trans y
  apply (envelope w B k c a dp n1 r (mul_nonneg q p₀) w₀ q₀ y s hν).trans
  rw [← mul_assoc (amp v ↑n) (drag v ↑n),← mul_assoc (amp v ↑n) (amp v ↑n * drag v ↑n),
    frac_id vp np,← mul_assoc]
  exact mul_le_mul_of_nonneg_right price p₀

end
end CoulombR3.Section3.Restoration
