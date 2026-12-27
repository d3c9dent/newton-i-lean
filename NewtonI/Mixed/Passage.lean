import NewtonI.Outreach.Active
import CoulombR3.Section2.MixedSubinterval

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
variable (S : Trial A) {J : Set ℝ}

abbrev rad (e : Edge A.n) := (R.G.path e).r
abbrev commonTime := min R.P.s S.P.s
abbrev commonSet := Icc 0 (R.commonTime S)
lemma common_zero : 0 ≤ R.commonTime S := le_min R.P.origin S.P.origin
lemma common_short : R.commonTime S ≤ 1 :=
  (min_le_left _ _).trans (R.P.duration.trans A.D.B.hT_le_one)
lemma common_left : R.commonSet S ⊆ R.P.J := Icc_subset_Icc_right (min_le_left _ _)
lemma common_right : R.commonSet S ⊆ S.P.J := Icc_subset_Icc_right (min_le_right _ _)

lemma regular (e : Edge A.n) : Repeat.Regular R.P.s (R.rad e) :=
  ⟨(R.G.path e).cr,(R.G.path e).rad⟩
lemma regular_sub (e : Edge A.n) (hu : u ≤ R.P.s) : Repeat.Regular u (R.rad e) :=
  ⟨(R.regular e).cont.mono (Icc_subset_Icc_right hu),
    fun _ h => (R.regular e).pos _ (Icc_subset_Icc_right hu h)⟩

lemma impulse_eq (e : Edge A.n) :
    Repeat.impulse R.N R.P.s (R.rad e) = (R.G.path e).I := by
  rw [(R.G.path e).I_eq]
  unfold Repeat.impulse
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by
    change (R.N*R.rad e t^2)⁻¹ = R.N⁻¹*(R.rad e t^2)⁻¹
    rw [mul_inv])

lemma mass_eq (e : Edge A.n) (J : Set ℝ) :
    Repeat.mass R.N (R.rad e) J = ∫ t in J, (R.G.path e).D t := by
  unfold Repeat.mass
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by
    change (R.N*R.rad e t^3)⁻¹ = R.N⁻¹*(R.rad e t^3)⁻¹
    rw [mul_inv])

lemma on_pass (s : R.Stopped) (h : R.passing e) (t) (ht : t ∈ R.P.J) :
    (1/121:ℝ) * (R.G.p e + R.G.Q e*|t-R.G.τ e|) ≤ R.rad e t := by
  have h₁ := ((R.arc s h).lower ht).1
  rw [R.arc_Q] at h₁
  change R.G.Q e * |t-R.G.τ e| ≤ 120*R.rad e t at h₁
  have h₂ : R.G.p e ≤ R.rad e t := R.G.minimal e _ ht
  linarith only [h₁,h₂]

lemma on_iso (s : R.Stopped) (h : R.G.isolated R.L e) (t) (ht : t ∈ R.P.J) :
    (1/(R.C+1)) * (R.G.p e + R.G.Q e*|t-R.G.τ e|) ≤ R.rad e t := by
  have h₁ : R.G.Q e*|t-R.G.τ e| ≤ R.C*R.rad e t := (R.uniform s h).linear _ ht
  have h₂ : R.G.p e ≤ R.rad e t := R.G.minimal e _ ht
  rw [one_div,inv_mul_le_iff₀ (by linarith [R.pos_C] : 0 < R.C+1)]
  linarith only [h₁,h₂]

/-- Eq. onetau on any measurable part of the common prefix. -/
theorem one_tau (s : R.Stopped) (h : R.passing e) (f : Edge A.n)
    (hm : MeasurableSet J) (hs : J ⊆ R.commonSet S) :
    (∫ t in J, |t-R.G.τ e| * R.kernel S e f t) ≤
      242 * (Real.sqrt ((R.G.path e).I * (S.G.path f).I) + (S.G.path f).I) / R.G.Q e := by
  have hh := Repeat.one_on R.nn (show (0:ℝ) ≤ 2 by norm_num) R.P.origin S.P.origin
    (R.regular e) (S.regular f) hm hs (R.G.pp e) (R.G.QQ e) (by norm_num : (0:ℝ) < 1/121)
    (R.on_pass s h)
  rw [R.impulse_eq e,show Repeat.impulse R.N S.P.s (S.rad f) = _ from S.impulse_eq f,
    show (2:ℝ)/(1/121) = 242 by norm_num] at hh
  exact hh

lemma swap_kernel (e f : Edge A.n) : R.kernel S e f = S.kernel R f e := by
  funext x
  rw [R.kernel_eq,S.kernel_eq,add_comm]

end
end NewtonI.Physical.Trial
