import NewtonI.Secant.Reciprocal

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

def TraceSize (q : Settings) (H M E : ℝ) (n : ℕ) :=
  WeightSize q H M n ∧ speedLimit q.K M H E ≤ q.b n

lemma trace_eventual (q : Settings) (H M E : ℝ) {p p₁ : ℕ} (h : q.Fits p p₁) :
    ∀ᶠ n : ℕ in atTop, TraceSize q H M E n := by
  filter_upwards [weight_eventual q H M h,q.grows (speedLimit q.K M H E)] with n h₁ h₂
  exact ⟨h₁,h₂⟩

abbrev traceSize := TraceSize R.q A.H A.M A.D.B.Emax A.n
lemma vel_b (a : R.traceSize) : R.Cvel ≤ A.b := R.scale ▸ a.2
lemma b_nu : A.b ≤ R.N^R.L.nu := R.scale.le.trans R.ready.fuse
lemma b_lam {k : ℕ} (hk : k ≤ 1000000) : A.b^k ≤ R.N^R.L.lam := by
  apply (pow_le_pow_left₀ A.bp.le R.b_nu k).trans
  rw [← Real.rpow_mul_natCast R.nn.le]
  have he : (k:ℝ) ≤ 1000000 := by exact_mod_cast hk
  exact Real.rpow_le_rpow_of_exponent_le R.one (by
    linarith [mul_le_mul_of_nonneg_left he R.L.hnu_pos.le,R.L.hnu_lt,R.L.hlam_pos])

lemma scale_cost (a : R.traceSize) : 1+2*(R.Cvel+A.b) ≤ A.b^2 := by
  have h := R.vel_b a
  have hh := R.big_vel
  nlinarith only [h,hh]

lemma due_light (hw : R.G.w e ≤ R.N^(2*R.L.lam)) :
    (R.G.path e).due (R.G.w e) ≤ R.N^(1/2+2*R.L.lam) := by
  have hz : (R.G.path e).Z ≤ R.N^R.L.nu :=
    (mul_le_of_le_one_left (log_pos_of_three_le R.P.sample).le R.P.a.one).trans R.ready.sizes.2.1
  have hn := R.nn
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change R.N*(_*_) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hz hw (R.G.ww e).le (by positivity)) hn.le).trans
  rw [← Real.rpow_add hn,mul_comm R.N,← Real.rpow_add_one hn.ne',
    ← Real.rpow_mul_natCast hn.le]
  apply Real.rpow_le_rpow_of_exponent_le R.one
  push_cast
  linarith [R.L.hnu_lt,R.L.hlam_pos]

theorem weak_inverse (s : R.Stopped) (a : R.traceSize) (h : ¬R.G.isolated R.L e)
    (ht : t ∈ R.P.J) : R.invR e t ≤ R.N^(1/2+3*R.L.lam) := by
  have hw := le_of_not_ge fun hw => h ((R.proposition_local s).large _ hw)
  have hi : R.N*(R.G.path e).I ≤ R.N^(1/2+2*R.L.lam) := by
    apply (mul_le_mul_of_nonneg_left (R.light_impulse s hw) R.nn.le).trans_eq
    rw [mul_comm R.N,← Real.rpow_add_one R.nn.ne']
    congr 1
    ring
  have hc := R.vel_pos
  have hb := A.bp
  apply (R.rough_inv s a.1.1 e ht).trans
  apply (add_le_add (R.due_light hw) (mul_le_mul_of_nonneg_left hi (by positivity))).trans
  rw [← one_add_mul]
  apply (mul_le_mul_of_nonneg_right ((R.scale_cost a).trans (R.b_lam (by decide)))
    (Real.rpow_nonneg R.nn.le _)).trans_eq
  rw [← Real.rpow_add R.nn]
  congr 1
  ring

lemma absorb (s : R.Stopped) (a : R.traceSize) (h : ¬R.G.isolated R.L e)
    (ht : t ∈ R.P.J) : 48*R.invR e t ≤ R.N := by
  have hb : 48 ≤ R.N^R.L.nu := ((by norm_num : (48:ℝ) ≤ 200).trans R.ready.sizes.2.2.2).trans (Real.rpow_le_rpow_of_exponent_le R.one
      (show R.L.chi ≤ R.L.nu by unfold LocalTestParams.chi; linarith [R.L.hnu_pos]))
  have h₀ : 0 ≤ R.invR e t := (inv_pos.mpr (R.P.rr e.ne ht)).le
  apply (mul_le_mul hb (R.weak_inverse s a h ht) h₀ (Real.rpow_nonneg R.nn.le _)).trans
  rw [← Real.rpow_add R.nn]
  have h₁ := R.L.hlam_lt
  norm_num at h₁
  exact Real.rpow_le_self_of_one_le R.one (by linarith [R.L.hnu_lt])

lemma physical_impulse (s : R.Stopped) (e : Edge A.n) :
    R.N*(R.G.path e).I ≤ A.b^100*(R.G.path e).due (R.G.w e) := by
  have hn := R.nn
  have hz := (R.G.path e).ZZ
  have hw := R.G.ww e
  apply (mul_le_mul_of_nonneg_left (s.impulse e) hn.le).trans_eq
  change R.N * (A.b^100 * Real.sqrt (_/R.N)) =
    A.b^100 * Real.sqrt (R.N * ((R.G.path e).Z * R.G.w e))
  rw [mul_left_comm,← Real.sqrt_sq hn.le,← Real.sqrt_mul (sq_nonneg _)]
  congr 2
  rw [Real.sqrt_sq hn.le]
  field_simp

lemma polynomial_trace (s : R.Stopped) (a : R.traceSize) (e : Edge A.n)
    (ht : t ∈ R.P.J) : R.invR e t ≤ A.b^102*(R.G.path e).due (R.G.w e) := by
  have hb := A.bp
  have hc := R.vel_pos
  apply (R.rough_inv s a.1.1 e ht).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (R.physical_impulse s e)
    (by positivity))).trans
  rw [← mul_assoc,← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h := R.scale_cost a
  linarith only [mul_le_mul_of_nonneg_right h (pow_pos hb 100).le,
    one_le_pow₀ (n:=100) A.b1]

end
end NewtonI.Physical.Trial
