import NewtonI.Pins.Matched
/-! Chord moments use each history's own median. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace Trial
variable {A : Cover.Family} {R S : Trial A} {e : Edge A.n} {i : ℕ}
  {bg : Background} {π t : ℝ}


abbrev middle (R : Trial A) (e : Edge A.n) := R.quant e (1/2)
abbrev medianPin (R : Trial A) (e : Edge A.n) := max (R.middle e) 0

lemma middle_tenth (R : Trial A) (e : Edge A.n) :
    R.middle e ∈ Icc (R.quant e (1/10)) (R.quant e (9/10)) :=
  ⟨(R.G.extra e).quantile_mono (by norm_num), (R.G.extra e).quantile_mono (by norm_num)⟩

lemma middle_recent (R : Trial A) {e : Edge A.n}
    (h : R.G.recent R.L e) (d : R.N ^ (-R.L.a/2) < R.G.star e) :
    R.middle e ∉ recentBad R e := by
  obtain ⟨l,u⟩ := recentCentre_span R e h d (R.middle_tenth e)
  change ¬ R.G.Δ < |R.middle e - recentCentre R e|
  exact not_lt.mpr (abs_le.mpr ⟨by linarith only [l], by linarith only [u]⟩)

lemma PinFacts.Ksmall (f : R.PinFacts bg i) : R.K ≤ R.N ^ d2 bg := by
  refine le_trans ?_ f.small
  rw [R.K_power, f.matched, centrePow, pow_add, mul_comm (288:ℝ)]
  have b : 1 ≤ A.b := by linarith only [f.base]
  exact mul_le_mul_of_nonneg_left (show (288:ℝ) ≤ A.b ^ 10 from
    (show (288:ℝ) ≤ A.b by linarith only [f.base]).trans
      (le_self_pow₀ b (by decide))) (by positivity)

lemma PinFacts.median_centre (f : R.PinFacts bg i) (s : R.Stopped)
    (hi : R.G.isolated R.L e) (hw : R.N ^ (-(1:ℝ)/10) ≤ R.G.w e) :
    |R.medianPin e - R.G.τ e| ≤ R.N ^ d2 bg * R.G.h e := by
  obtain ⟨l,u⟩ := (R.central_span s hi hw).1 (R.middle_tenth e)
  apply pos_part_center_le (R.G.nearest e).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f.Ksmall (R.G.hh e).le)
  exact abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩

lemma PinFacts.median (f : R.PinFacts bg i) (s : R.Stopped)
    (hq : R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q e)
    (ha : ¬ R.G.angle (pinParam bg i) e)
    {u : ℝ} (hu : u ≤ R.P.s) :
    (∫ x in Icc 0 u, |x - R.medianPin e| * (R.G.path e).D x) ≤
      R.N ^ (-(pinParam bg i).chi / 2) / 8 :=
  f.atPin s (f.nonbinary hq) ha
    ⟨le_max_right _ _, _root_.max_le ((R.G.extra e).quantile_bounds (1/2)).2 R.P.origin⟩
    (f.median_centre s) (fun hr hd => ⟨_, R.middle_recent hr hd, rfl⟩) hu

lemma positive_contract (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_left hx, max_eq_left hy]
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
    exact le_trans (by linarith only [hy] : x ≤ x-y) (le_abs_self _)
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
    exact le_trans (by linarith only [hx] : y ≤ -(x-y)) (neg_le_abs _)
  · rw [max_eq_right hx, max_eq_right hy]
    simp

lemma move_centre (R : Trial A) (e : Edge A.n) (x y : ℝ) {u : ℝ} (hu : u ≤ R.P.s) :
    (∫ t in Icc 0 u, |t-x| * (R.G.path e).D t) ≤
      (∫ t in Icc 0 u, |t-y| * (R.G.path e).D t) +
      |x-y| * (Real.log R.N * R.G.w e) := by
  let P := R.G.path e
  have sub : Icc 0 u ⊆ P.J := Icc_subset_Icc_right hu
  have int (z : ℝ) : IntegrableOn (fun t => |t-z| * P.D t) (Icc 0 u) :=
    P.interval sub ((continuous_id.sub continuous_const).abs.continuousOn.mul P.cD)
  have ii := P.interval sub P.cD
  have step := setIntegral_mono_on (int x) ((int y).add (ii.const_mul |x-y|))
    measurableSet_Icc (fun t ht => by
      change |t-x| * P.D t ≤ |t-y| * P.D t + |x-y| * P.D t
      rw [← add_mul, abs_sub_comm x y]
      exact mul_le_mul_of_nonneg_right (abs_sub_le t y x) (P.D_nn (sub ht)))
  simp only [Pi.add_apply] at step
  rw [integral_add (int y) (ii.const_mul _), integral_const_mul] at step
  exact step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((R.integral_D_le_star (e:=e) sub).trans (R.G.extra e).star_le) (abs_nonneg _)))

end Trial
end
end NewtonI.Physical
