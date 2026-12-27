import NewtonI.Net.Point

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

namespace Point
open Binary Tube
variable {A : Cover.Family} {n p : ℕ} {β u t b L E H M C : ℝ} {x y : Point A}

/-- Numerical bounds for the coarse cover. β = β₀ in the paper. -/
structure Size (β H M b : ℝ) (p n : ℕ) : Prop where
  sample : 3 ≤ (n:ℝ)
  block : ↑(bulkK0 β)+1 ≤ (n:ℝ)
  support : M ≤ (n:ℝ)
  bound : b ≤ (n:ℝ)
  curvature : 3+H ≤ (n:ℝ)^β
  tube : b^p ≤ (n:ℝ)^β

lemma size_eventual (q : Settings) (hp' : 0 < p) (hβ : 0 < β) (hp : q.κ*(p:ℝ) ≤ β)
    (hb : β ≤ 1) (H M : ℝ) :
    ∀ᶠ n : ℕ in atTop, Size β H M (q.b n) p n := by
  have hh : ∀ᶠ n : ℕ in atTop, 3+H ≤ (n:ℝ)^β :=
    ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 3,hh,eventually_gt_atTop (bulkK0 β),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with n hn he hk hm
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 1 ≤ (n:ℝ) := by linarith
  have hq : q.κ ≤ 1 := by
    have h₀ := q.hk
    have hl : 1 ≤ (p:ℝ) := by exact_mod_cast hp'
    exact (le_mul_of_one_le_right h₀.le hl).trans (hp.trans hb)
  refine ⟨hn',by exact_mod_cast hk,hm,Real.rpow_le_self_of_one_le h₁ hq,he,?_⟩
  rw [Settings.b,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact Real.rpow_le_rpow_of_exponent_le h₁ hp

abbrev Ready (A : Cover.Family) (β : ℝ) := Size β A.H A.M A.b A.p A.n
abbrev mesh (n : ℕ) := ((n:ℝ)^4)⁻¹
lemma Size.pos (a : Size β H M b p n) : 0 < (n:ℝ) := by linarith [a.sample]
lemma Size.one (a : Size β H M b p n) : 1 ≤ (n:ℝ) := by linarith [a.sample]
lemma Size.mesh_pos (a : Size β H M b p n) : 0 < mesh n := inv_pos.mpr (pow_pos a.pos _)
lemma Size.mesh_one (a : Size β H M b p n) : mesh n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ a.one)

lemma mesh_fit (a : Ready A β) (hb : β ≤ 1/10) : mesh A.n ≤ A.δ := by
  rw [mesh,Cover.Family.δ,thickness,pow_mul]
  apply inv_anti₀ (by have := A.bp; positivity)
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  apply (pow_le_pow_left₀ (pow_pos A.bp _).le a.tube 5).trans
  rw [← Real.rpow_mul_natCast a.pos.le,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le a.one
  push_cast; linarith

lemma mesh_budget (a : Ready A β) (hp : 0 < β) :
    A.b^A.p*mesh A.n ≤ tolerance A.n β := by
  apply (mul_le_mul_of_nonneg_right a.tube a.mesh_pos.le).trans
  rw [mesh,← Real.rpow_natCast,← Real.rpow_neg a.pos.le,← Real.rpow_add a.pos]
  apply Real.rpow_le_rpow_of_exponent_le a.one
  push_cast; linarith

lemma tracked_budget (a : Ready A β) (R : Trial A) (hb : R.L.lamStar ≤ β) :
    (3+A.H)*A.b^A.p*R.ε ≤ tolerance A.n β := by
  have hp := (R.q.bp.trans_le R.small_beta).trans_le hb
  have he : R.ε ≤ (A.n:ℝ)^(-(1/2:ℝ)+β) :=
    Real.rpow_le_rpow_of_exponent_le a.one (by linarith)
  apply (mul_le_mul (mul_le_mul a.curvature a.tube (pow_pos A.bp _).le
    (Real.rpow_nonneg a.pos.le _)) he R.eps.le (by have := a.pos; positivity)).trans
  rw [← Real.rpow_add a.pos,← Real.rpow_add a.pos]
  exact Real.rpow_le_rpow_of_exponent_le a.one (by linarith)

end Point

end
end NewtonI.Net
