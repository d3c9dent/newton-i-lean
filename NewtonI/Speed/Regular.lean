import NewtonI.Speed.Center
import NewtonI.Passage.Travel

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

def speedLimit (K : ℕ) (M H E : ℝ) := M+E+1 + 28802*K + (3+2*H)*(2*M) + 8
abbrev Cvel := speedLimit R.q.K A.M A.H A.D.B.Emax
def tidal (A : Cover.Family) := (3+2*A.H)*(2*A.M)
lemma tidal_nn (A : Cover.Family) : 0 ≤ tidal A :=
  mul_nonneg (by linarith [A.field.nn]) (by linarith [A.mass])
lemma vel_cost : core A + 28802*R.q.K + tidal A + 8 = R.Cvel := rfl
lemma big_vel : 8 ≤ R.Cvel := by
  rw [← R.vel_cost]
  unfold core
  linarith [A.mass,A.D.B.hEmax,tidal_nn A,Nat.cast_nonneg (α:=ℝ) R.q.K]
lemma vel_pos : 0 < R.Cvel := by linarith [R.big_vel]

lemma scale_one (A : Cover.Family) : Pair.scale A.n ≤ 1 :=
  A.scale.ge.trans ((le_mul_of_one_le_right A.D.hs.le A.b1).trans A.small.le)

lemma unit_one : R.unitError R.Umin ≤ 1 := by
  have he : R.Umin ≤ 1 := by
    change R.N^((-1:ℝ)/3) * R.N^(10*R.L.lam) ≤ 1
    rw [← Real.rpow_add R.nn]
    have h := R.L.hlam_lt
    norm_num at h
    exact Real.rpow_le_one_of_one_le_of_nonpos R.one (by linarith)
  rw [unitError,div_le_iff₀ (Occupation.D_pos _),one_mul]
  unfold Occupation.D
  linarith [Nat.cast_nonneg (α:=ℝ) R.q.K]

lemma shallow_I (s : R.Stopped) (l : R.light) (h : ¬R.deep e) :
    R.P.I e.l e.r ≤ 28802 := by
  by_cases hp : R.passing e
  · have ht : R.G.θ e ≤ 1 := le_of_not_ge fun he => h ⟨hp,he⟩
    have hq : R.G.Q e ≤ 1 := (R.G.path e).scale_upper _ (R.G.path e).zero
    apply (R.incident_I s hp).trans
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) (R.G.QQ e).le)
      ((min_le_left _ _).trans ht)).trans (mul_le_of_le_one_right (by norm_num) hq)
  · exact (R.other_I s l le_rfl hp).trans (R.unit_one.trans (by norm_num))

def calm (i : Fin A.n) := ∀ e : Edge A.n, e.touch i → ¬ R.deep e

lemma retained_bound (s : R.Stopped) (l : R.light) (h : R.calm i) (ht : t ∈ R.P.J) :
    ‖R.retainedForce i t‖ ≤ 28802*R.q.K := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ R.retained i, (28802:ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hh := ((Mask.mem_kept _).mp hk).1
      rw [norm_smul,Real.norm_of_nonneg (Mask.nn R.G.w R.F i k)]
      apply (mul_le_of_le_one_left (norm_nonneg _) (Mask.one R.G.w R.F i k)).trans
      apply (R.P.push_bound hh ht).trans
      rw [← R.P.in_order hh]
      exact R.shallow_I s l (h _ (Edge.first hh))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast R.degree s i) (by norm_num)

theorem calm_speed (s : R.Stopped) (l : R.light) (h : R.calm i) (ht : t ∈ R.P.J) :
    ‖R.P.V i t‖ ≤ R.Cvel := by
  have he := R.deviation_eq i ht
  unfold deviation at he
  rw [sub_eq_iff_eq_add.mp he,← R.vel_cost]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_snd_le (R.P.x i)).trans (R.init.compact i))
      (((R.mask s).smooth i _ ht).trans (R.smooth_S.trans (scale_one A)))))
    (R.retained_bound s l h ht))) (R.field_integral i ht)).trans
  unfold core
  linarith only [tidal_nn A]

end
end NewtonI.Physical.Trial
