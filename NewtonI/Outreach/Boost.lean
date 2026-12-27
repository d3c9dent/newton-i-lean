import NewtonI.Outreach.Estimate
import NewtonI.Passage.Boosted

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

open Local

def incidenceC (A : Cover.Family) := (6+2*A.H)*(2*A.M)
lemma incidence_pos (A : Cover.Family) : 0 < incidenceC A :=
  mul_pos (by linarith [A.field.nn]) (by linarith [A.mass])
lemma incidence_bound : incidenceC A ≤ R.C := by
  have h : 2*incidenceC A*A.b ≤ R.C := by rw [R.scale]; exact R.ready.passage
  exact le_trans (by linarith [incidence_pos A,
    le_mul_of_one_le_right (incidence_pos A).le A.b1] : incidenceC A ≤ 2*incidenceC A*A.b) h

def boostC (A : Cover.Family) := 32*(incidenceC A)^2
lemma boost_pos (A : Cover.Family) : 0 < boostC A := mul_pos (by norm_num) (pow_pos (incidence_pos A) _)
lemma boost_bound : boostC A*R.Z ≤ R.N^R.L.chi := by
  have he : R.Z ≤ R.C := (mul_le_of_le_one_left (log_pos_of_three_le R.P.sample).le
    R.P.a.one).trans R.ready.log
  have hn : 0 < R.Z := mul_pos R.P.a.cost (log_pos_of_three_le R.P.sample)
  have h : boostC A ≤ 32*R.C^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (incidence_pos A).le R.incidence_bound 2) (by norm_num)
  have hc := R.pos_C
  apply (mul_le_mul h he hn.le (by positivity)).trans
  rw [mul_assoc,← pow_succ]
  exact (Edges.common_le R.unit_C (by decide) (by norm_num)).trans R.ready.common

theorem boosted (s : R.Stopped) (h : R.deep e) :
    R.N*R.G.Q e^2*R.G.θ e/boostC A ≤ R.Z*(R.G.path e).raw.pos := by
  have ht : 1 ≤ (R.arc s h.1).θ := h.2.trans (R.arc_theta s h.1).ge
  have he := (R.arc s h.1).boosted R.P.a ht
  rw [R.signal s h.1,R.arc_theta s h.1,R.arc_Q s h.1] at he
  exact he

theorem boosted_mass (s : R.Stopped) (h : R.deep e) :
    R.N * R.G.Q e^2 ≤ boostC A*R.Z*R.G.w e := by
  have hw := ((R.G.path e).raw.pos_le (R.G.path e).origin (R.G.path e).dd).trans
    (R.G.extra e).mass_bounds.1
  have hz : 0 < R.Z := (R.G.path e).ZZ
  have he := (div_le_iff₀ (boost_pos A)).mp ((R.boosted s h).trans
    (mul_le_mul_of_nonneg_left hw hz.le))
  apply (le_mul_of_one_le_right (mul_nonneg R.nn.le (sq_nonneg (R.G.Q e))) h.2).trans
  exact he.trans_eq (by ring)

lemma boosted_raw (s : R.Stopped) (h : R.deep e) : R.N^(0.08:ℝ) ≤ (R.G.path e).raw.pos := by
  have hz : 0 < R.Z := (R.G.path e).ZZ
  apply (mul_le_mul_iff_right₀ hz).mp
  apply le_trans _ (R.boosted s h)
  rw [le_div_iff₀ (boost_pos A)]
  apply le_trans _ (le_mul_of_one_le_right (mul_nonneg R.nn.le (sq_nonneg _)) h.2)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg R.nn.le _) (R.G.Q_lower e) 2) R.nn.le)
  rw [mul_comm R.Z,mul_assoc,mul_comm R.Z]
  apply (mul_le_mul_of_nonneg_left R.boost_bound (Real.rpow_nonneg R.nn.le _)).trans
  rw [← Real.rpow_add R.nn,← Real.rpow_mul_natCast R.nn.le,
    mul_comm R.N,← Real.rpow_add_one R.nn.ne']
  apply Real.rpow_le_rpow_of_exponent_le R.one
  unfold LocalTestParams.chi
  push_cast
  linarith [Edges.nu_small R.L]

theorem slow_boost (s : R.Stopped) (h : R.deep e) (hq : R.G.Q e < R.N^(-R.q.c)) :
    (R.G.extra e).Λ = 1+R.N^R.q.D := by
  have ha : A.S*A.b < R.G.Q e := lt_of_not_ge fun he => h.1.2 ((R.P.small e.ne).mpr he)
  exact (R.G.path e).mult_high (b:=A.b) (c:=R.q.c) (D:=R.q.D)
    ⟨by rw [Cover.Family.S,A.scale] at ha; exact ha,hq⟩ (R.boosted_raw s h)

end
end NewtonI.Physical.Trial
