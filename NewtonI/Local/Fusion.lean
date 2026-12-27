import NewtonI.Local.Angular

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

lemma nu_gap (P : LocalTestParams) : 2*P.lam < 1/3-5*P.nu := by
  have h := P.hlam_lt
  norm_num at h
  linarith [P.hnu_lt]

lemma nu_small (P : LocalTestParams) : P.nu < 1/3 := by
  linarith [nu_gap P,P.hlam_pos]

lemma fuse_Q (he : G.fuse P e) : G.Q e < 1 :=
  lt_of_le_of_lt he (Real.rpow_lt_one_of_one_lt_of_neg G.N_one (by linarith [nu_small P]))

lemma fuse_start (hL : Real.log G.N ≤ G.N^P.nu)
    (hr₀ : (G.path e).r 0 ≤ G.Q e) (he : G.fuse P e) :
    G.N^(1/3-5*P.nu) ≤ (G.path e).start/(G.path e).Z := by
  let X := G.path e
  have hr := X.rad _ X.zero
  have hq := G.QQ e
  have hn := G.nn
  have hz : X.Z ≤ G.N^P.nu := by
    have he : X.L = Real.log G.N := by rw [Pulse.L,Pulse.N,show X.n = G.n from G.same _]
    exact (mul_le_of_le_one_left (log_pos_of_three_le X.sample).le X.cost_one).trans
      (he.le.trans hL)
  rw [le_div_iff₀ X.ZZ,Pulse.start,le_div_iff₀ (mul_pos (pow_pos hr _) (pow_pos hq _))]
  have hrq : X.r 0 ≤ G.Q e := hr₀
  have hi : X.r 0^2 * X.Q^2 ≤ G.Q e^4 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrq 2) (sq_nonneg (G.Q e))).trans_eq
    ring
  have h₁ := hi.trans (pow_le_pow_left₀ hq.le (show G.Q e ≤ _ from he) 4)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg G.nn.le (1/3-5*P.nu)))
    h₁ (by positivity) (by positivity)).trans_eq
  rw [Pulse.m,Pulse.N,G.same,← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,
    ← Real.rpow_add hn]
  change G.N^_ = G.N⁻¹
  rw [← Real.rpow_neg_one]
  congr 1; push_cast; ring

lemma fuse_deflect (he : G.fuse P e) :
    G.N^(1-P.rhoStar)*G.Q e^2 < G.N^(1/3-5*P.nu) := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.QQ e).le he 2)
    (Real.rpow_nonneg G.nn.le _)).trans_lt
  rw [← Real.rpow_mul_natCast G.nn.le,← Real.rpow_add G.nn]
  apply Real.rpow_lt_rpow_of_exponent_lt G.N_one
  unfold LocalTestParams.rhoStar
  push_cast
  linarith [P.hnu_lt,P.hlamStar_lo,P.hlam_pos]

include S

lemma fuse_init (he : G.fuse P e) :
    G.N^(1/3-5*P.nu) ≤ (G.path e).start/(G.path e).Z :=
  G.fuse_start P S.log (S.scale _ (G.fuse_Q P he)) he

lemma fuse_shell (he : G.fuse P e) :
    ∃ j, dyad j/2 < G.Q e ∧ G.Q e ≤ dyad j ∧ G.N^(1/3-5*P.nu) ≤ G.wQ e j := by
  let X := G.path e
  obtain ⟨j,_,hl,hu⟩ := X.exists_bin (X.scale_lower _ X.zero) (X.scale_upper _ X.zero)
  exact ⟨j,hl,hu,(G.fuse_init P S he).trans ((G.extra e).initial_shell hl hu)⟩

lemma fuse_weight (he : G.fuse P e) : G.N^(1/3-5*P.nu) ≤ G.w e :=
  (G.fuse_init P S he).trans (G.extra e).start_le

lemma fuse_iso (t : G.Tests P) (he : G.fuse P e) : G.isolated P e :=
  (G.classification P S.count t).1 e
    ((Real.rpow_le_rpow_of_exponent_le G.N_one.le (nu_gap P).le).trans (G.fuse_weight P S he))

theorem fuse_neighbor (t : G.Tests P) (he : G.fuse P e) (hf : G.adj e f) :
    G.w f ≤ G.N^(1/3-P.rho/2) := by
  obtain ⟨j,hj,_,hw⟩ := G.fuse_shell P S he
  have hg := Real.rpow_lt_rpow_of_exponent_lt G.N_one
    (show P.lam < 1/3-5*P.nu by linarith [nu_gap P,P.hlam_pos])
  apply (t.weight e f j hf (hg.trans_le hw)).trans
  have hd : dyad j ≤ 2*G.N^(-(1/3:ℝ)+P.nu) := by unfold fuse at he; linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dyad_pos j).le hd 2)
    (Real.rpow_nonneg G.nn.le _)).trans
  rw [mul_pow,← Real.rpow_mul_natCast G.nn.le]
  have heq : G.N^(1-P.rho)*(2^2*G.N^((-(1/3:ℝ)+P.nu)*↑(2:ℕ))) =
      4 * G.N^(1/3+2*P.nu-P.rho) := by
    rw [mul_left_comm,← Real.rpow_add G.nn]
    norm_num
    ring_nf
  rw [heq]
  apply (mul_le_mul_of_nonneg_right S.four (Real.rpow_nonneg G.nn.le _)).trans
  rw [← Real.rpow_add G.nn]
  exact Real.rpow_le_rpow_of_exponent_le G.N_one.le (by linarith [P.five_nu_lt_half_rho,P.hnu_pos])

theorem fuse_matching (t : G.Tests P) : IsMatching G.adj {e | G.fuse P e} := by
  intro e he f hf h
  have h₁ := (G.fuse_weight P S hf).trans (G.fuse_neighbor P S t he h)
  exact (Real.rpow_lt_rpow_of_exponent_lt G.N_one
    (show 1/3-P.rho/2 < 1/3-5*P.nu by linarith [P.five_nu_lt_half_rho])).not_ge h₁

end Edges

end
end NewtonI.Local
