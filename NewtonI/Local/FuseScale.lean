import NewtonI.Local.Fusion

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Local
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Weights
open scoped Classical

namespace Edges
variable {ι : Type*} (G : Edges ι) (P : LocalTestParams) {e f : ι}

variable {K : ℝ} (S : G.Sizes P K)
lemma fuse_cube (he : G.fuse P e) : G.N * G.Q e^3 ≤ G.N^(3*P.nu) := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.QQ e).le he 3) G.nn.le).trans_eq
  rw [← Real.rpow_mul_natCast G.nn.le,mul_comm G.N,← Real.rpow_add_one G.nn.ne']
  congr 1; push_cast; ring

include S

lemma fuse_cap (t : G.Tests P) (he : G.fuse P e) :
    G.w e ≤ G.N^(1/3+3*P.nu) := by
  apply (G.theta_upper P S (G.fuse_iso P S t he)).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.QQ e).le he 2)
    (Real.rpow_nonneg G.nn.le _)).trans
  rw [← Real.rpow_mul_natCast G.nn.le,← Real.rpow_add G.nn]
  apply Real.rpow_le_rpow_of_exponent_le G.N_one.le
  unfold LocalTestParams.chi
  push_cast
  linarith [P.hnu_pos]

lemma fuse_theta (he : G.fuse P e) : G.N^(-3*P.nu) ≤ G.θ e := by
  have hr := (G.minimal e 0 (G.path e).zero).trans (S.scale _ (G.fuse_Q P he))
  have h : G.N*G.p e*G.Q e^2 ≤ G.N^(3*P.nu) := by
    apply le_trans _ (G.fuse_cube P he)
    linarith [mul_le_mul_of_nonneg_right (show G.p e ≤ G.Q e from hr)
      (mul_nonneg G.nn.le (sq_nonneg (G.Q e)))]
  rw [neg_mul,Real.rpow_neg G.nn.le]
  exact inv_anti₀ (mul_pos (mul_pos G.nn (G.pp e)) (pow_pos (G.QQ e) _)) h

lemma fuse_width (t : G.Tests P) (he : G.fuse P e) : G.N^(-3*P.nu)/K ≤ G.h e := by
  have h := S.profiles e (G.fuse_iso P S t he)
  rw [G.width,neg_mul,Real.rpow_neg G.nn.le,div_eq_mul_inv,← mul_inv]
  exact inv_anti₀ (mul_pos (mul_pos G.nn (pow_pos (G.QQ e) _)) (G.θ_pos e))
    (mul_le_mul (G.fuse_cube P he) h.depth (G.θ_pos e).le (Real.rpow_nonneg G.nn.le _))

lemma fuse_D (t : G.Tests P) (he : G.fuse P e) :
    G.star e ≤ G.N^(3*P.nu)*K^3 := by
  have h := S.profiles e (G.fuse_iso P S t he)
  have hk := zero_le_one.trans S.one
  apply h.D.trans
  rw [G.height]
  calc
    _ = G.N*G.Q e^3 * (K*G.θ e^2) := by ring
    _ ≤ _ := mul_le_mul (G.fuse_cube P he)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.θ_pos e).le h.depth 2) hk).trans_eq
        (by ring)) (by positivity) (Real.rpow_nonneg G.nn.le _)

omit S in
lemma cube_of_listed {ν' : ℝ}
    (hQ : G.Q e ≤ G.N^(-(1/3:ℝ)+ν')) : G.N * G.Q e^3 ≤ G.N^(3*ν') := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.QQ e).le hQ 3) G.nn.le).trans_eq
  rw [← Real.rpow_mul_natCast G.nn.le,mul_comm G.N,← Real.rpow_add_one G.nn.ne']
  congr 1; push_cast; ring

lemma star_of_listed (t : G.Tests P) {ν' : ℝ} (he : G.fuse P e)
    (hQ : G.Q e ≤ G.N^(-(1/3:ℝ)+ν')) :
    G.star e ≤ G.N^(3*ν')*K^3 := by
  have h := S.profiles e (G.fuse_iso P S t he)
  have hk := zero_le_one.trans S.one
  apply h.D.trans
  rw [G.height]
  calc
    _ = G.N*G.Q e^3 * (K*G.θ e^2) := by ring
    _ ≤ _ := mul_le_mul (G.cube_of_listed hQ)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.θ_pos e).le h.depth 2) hk).trans_eq
        (by ring)) (by positivity) (Real.rpow_nonneg G.nn.le _)

theorem fusion (t : G.Tests P) (he : G.fuse P e) :
    G.isolated P e ∧
    G.N^(1/3-5*P.nu) ≤ G.w e ∧ G.w e ≤ G.N^(1/3+3*P.nu) ∧
    G.star e ≤ G.N^(3*P.nu)*K^3 ∧
    G.N^(-3*P.nu)/K ≤ G.h e ∧ G.N^(-3*P.nu) ≤ G.θ e ∧
    ∀ f, G.adj e f → G.w f ≤ G.N^(1/3-P.rho/2) :=
  ⟨G.fuse_iso P S t he,G.fuse_weight P S he,G.fuse_cap P S t he,G.fuse_D P S t he,
    G.fuse_width P S t he,G.fuse_theta P S he,fun _ hf => G.fuse_neighbor P S t he hf⟩

end Edges

end
end NewtonI.Local
