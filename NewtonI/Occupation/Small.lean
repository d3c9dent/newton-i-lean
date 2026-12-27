import NewtonI.Occupation.Cut

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix CoulombR3.Section2 NewtonI.Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n} {t u U : ℝ} {i j : Fin A.n}

abbrev Umin := Occupation.floor A.n R.L.lam
abbrev W (U : ℝ) := Occupation.window R.N U R.q.K
abbrev unitError (U : ℝ) := U/Occupation.D R.q.K
abbrev light := Light R.q A.n

lemma U_pos : 0 < R.Umin := floor_pos R.P.size _
lemma W_pos (hu : R.Umin ≤ U) : 0 < R.W U := window_pos R.nn (R.U_pos.trans_le hu) _

lemma smallness (h : R.light) (hu : R.Umin ≤ U) :
    A.S*A.b^40 ≤ R.unitError U := by
  rw [unitError,le_div_iff₀ (D_pos _),Cover.Family.S,A.scale,R.scale]
  unfold Umin Occupation.floor at hu
  apply le_trans _ hu
  linarith only [mul_le_mul_of_nonneg_left (show D R.q.K*(R.q.b A.n)^40 ≤
    (A.n:ℝ)^(10*R.L.lam) from h) (scale_pos R.P.size).le]

lemma S_small (h : R.light) (hu : R.Umin ≤ U) : Pair.scale A.n ≤ R.unitError U :=
  A.scale.ge.trans ((le_mul_of_one_le_right A.D.hs.le (one_le_pow₀ A.b1)).trans (R.smallness h hu))

lemma smooth_S : R.M ≤ Pair.scale A.n := by
  have he := R.cost.smooth
  have hu : R.N^(-(1/2:ℝ)+R.L.rho/12) ≤ R.N^(-(1:ℝ)/3) :=
    Real.rpow_le_rpow_of_exponent_le R.one (by linarith [Costs.rho_lt R.L])
  exact (show R.M ≤ R.N^(-(1/2:ℝ)+R.L.rho/12) by linarith [R.cost.nn]).trans hu

lemma light_impulse (s : R.Stopped) (hw : R.G.w e ≤ R.N^(2*R.L.lam)) :
    R.P.I e.l e.r ≤ R.N^(-(1/2:ℝ)+2*R.L.lam) := by
  have hl := log_pos_of_three_le R.P.sample
  have hL := R.L.hlam_pos
  have hq := R.cost.power (show 0 ≤ 2*R.L.lam by linarith)
  have hb := charge_nn A (R.N^(2*R.L.lam))
  have hu : 2*loss R.N A.b R.M R.q.K (R.N^(2*R.L.lam)) ≤ R.N^(-(1/2:ℝ)+2*R.L.lam) := by
    apply hq.trans
    apply Real.rpow_le_rpow_of_exponent_le R.one
    unfold LocalTestParams.rho LocalTestParams.sigma
    linarith
  have h₁ : (R.G.path e).Z ≤ Real.log R.N :=
    mul_le_of_le_one_left hl.le R.P.a.one
  apply (s.impulse e).trans
  apply le_trans (b:=charge R.N A.b (R.N^(2*R.L.lam)))
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul h₁ hw (R.G.ww e).le hl.le) R.nn.le)) (pow_pos A.bp _).le
  apply le_trans _ hu
  unfold loss
  have hp : 0 ≤ charge R.N A.b (R.N^(2*R.L.lam)) := hb
  linarith only [hp,R.cost.nn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) R.q.K) hp]

lemma weak_I (s : R.Stopped) (hi : ¬ R.G.isolated R.L e) :
    R.P.I e.l e.r ≤ Pair.scale A.n := by
  apply (R.light_impulse s (le_of_not_ge fun hw => hi ((R.proposition_local s).large _ hw))).trans
  have h := R.L.hlam_lt
  norm_num at h
  exact Real.rpow_le_rpow_of_exponent_le R.one (by linarith : -(1/2:ℝ)+2*R.L.lam ≤ -1/3)

def passing (e : Edge A.n) := R.G.isolated R.L e ∧ ¬ R.P.tiny e
lemma other_I (s : R.Stopped) (h : R.light) (hu : R.Umin ≤ U) (hp : ¬ R.passing e) :
    R.P.I e.l e.r ≤ R.unitError U := by
  by_cases hb : R.P.tiny e
  · exact (R.tracked s hb).2.1.trans (R.smallness h hu)
  · exact (R.weak_I s (fun hi => hp ⟨hi,hb⟩)).trans (R.S_small h hu)

end
end NewtonI.Physical.Trial
