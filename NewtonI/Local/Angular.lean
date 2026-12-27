import NewtonI.Local.Classification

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

/-! Uniform losses used to derive the angular conclusions. All
constants enter before the choice of ν and χ. -/

def outer (e : ι) (d : ℝ) :=
  (G.μ e).real {t | d < |t-G.τ e|}

structure Shape (e : ι) (K : ℝ) : Prop where
  base : G.A e ≤ K*G.w e
  cap : G.w e ≤ K*G.A e
  depth : G.θ e ≤ K
  D : G.star e ≤ K * G.Q e * G.A e
  tail : ∀ M : ℝ, 1 ≤ M →
    G.outer e (M*G.h e) ≤ K*((M^2)⁻¹+G.p e*G.Q e)*G.w e

structure Sizes (K : ℝ) : Prop where
  one : 1 ≤ K
  small : K ≤ G.N^P.chi
  count : Count P G.N
  log : Real.log G.N ≤ G.N^P.nu
  four : 4 ≤ G.N^P.nu
  margin : 200 ≤ G.N^P.chi
  scale : ∀ e, G.Q e < 1 → (G.path e).r 0 ≤ G.Q e
  profiles : ∀ e, G.isolated P e → G.Shape e K

variable {K : ℝ}

lemma sizes_eventual (P : LocalTestParams) :
    ∀ᶠ N : ℝ in atTop, Count P N ∧ Real.log N ≤ N^P.nu ∧ 4 ≤ N^P.nu ∧ 200 ≤ N^P.chi := by
  filter_upwards [count_limit P,eventually_log_lt_power P.hnu_pos (show (0:ℝ) < 1 by norm_num),
    (tendsto_rpow_atTop P.hnu_pos).eventually (eventually_ge_atTop 4),
    (tendsto_rpow_atTop P.chi_pos).eventually (eventually_ge_atTop 200)] with N ha hb hc hd
  exact ⟨ha,by linarith,hc,hd⟩

lemma shape_lower (S : G.Sizes P K) (he : G.isolated P e) :
    G.N^(-P.chi) * (G.N*G.Q e^2*G.θ e^2) ≤ G.w e := by
  rw [← G.height,Real.rpow_neg G.nn.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos G.nn _)]
  exact (S.profiles _ he).base.trans (mul_le_mul_of_nonneg_right S.small (G.ww e).le)

lemma angle_lower (S : G.Sizes P K) (he : G.angle P e) :
    G.N^(1-3*P.chi)*G.Q e^2 ≤ G.w e :=
  local_angle_weight G.nn (G.QQ e).le he.2 le_rfl (G.θ_pos e).le (G.shape_lower P S he.1)

/-- Angular matching, the bound on all neighbours, and the first
inequality of (angularwindow). -/
theorem angular (S : G.Sizes P K) (t : G.Tests P) :
    (∀ e, G.angle P e → ∀ f, G.adj e f → G.w f ≤ G.N^P.lamStar) ∧
    IsMatching G.adj {e | G.angle P e} ∧
    (∀ e, G.N^(-P.chi) ≤ G.θ e → G.N^(-(1/3:ℝ)+P.nu) ≤ G.Q e →
      G.h e ≤ G.N^(-3*P.nu+P.chi)) := by
  obtain ⟨hn,hm,hh⟩ := proposition_2_4_local_b G.adj P G.N_one le_rfl
    G.w G.Q G.θ (G.isolated P) G.Q_lower (fun _ he => G.shape_lower P S he) t.deflection
  exact ⟨fun e he => hn e he.1 he.2,hm,fun e he hq => (G.width e).le.trans (hh e he hq)⟩

lemma theta_upper (S : G.Sizes P K) (he : G.isolated P e) :
    G.w e ≤ G.N^(1+3*P.chi)*G.Q e^2 := by
  have h := S.profiles e he
  apply h.cap.trans
  rw [G.height]
  apply le_trans (mul_le_mul S.small (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (G.θ_pos e).le (h.depth.trans S.small) 2)
    (mul_nonneg G.nn.le (sq_nonneg _))) (by have := G.nn; positivity)
    (Real.rpow_nonneg G.nn.le _))
  have hx : G.N^(1+3*P.chi) = G.N*(G.N^P.chi)^3 := by
    rw [← Real.rpow_mul_natCast G.nn.le,mul_comm G.N,← Real.rpow_add_one G.nn.ne']
    congr 1; push_cast; ring
  rw [hx]
  exact le_of_eq (by ring)

end Edges

end
end NewtonI.Local
