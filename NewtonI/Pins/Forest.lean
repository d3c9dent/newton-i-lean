import NewtonI.Pins.PinMoments
import NewtonI.Diagonal.Cross
import NewtonI.Pins.Restrict

/-! Physical bounds for the nonmatching forest and for the two nonsynchronous
removal rules of Newton-I, §6.2. Integrals include time zero. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3600
open Pair Weights Particles Prefix Passage CoulombR3.Section2 NewtonI.Occupation
open scoped Classical Sym2
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n}


lemma pin_in_prefix {d t : ℝ} (ht : t ∉ edgeException R e d) :
    max t 0 ∈ R.P.J := by
  have hs : t ∈ edgeSupport R e := by
    by_contra h
    exact ht (Or.inl (Or.inl (Or.inl (Or.inl h))))
  exact ⟨le_max_right _ _, _root_.max_le hs.2 R.P.origin⟩

lemma off_matching_one (hs : R.Stopped) (hbin : ¬ R.P.tiny e)
    (ha : ¬ R.G.angle R.L e) {t d u : ℝ} (ht : t ∉ edgeException R e d)
    (hu : u ≤ R.P.s) :
    (∫ x in Icc 0 u, |x - max t 0| * (R.G.path e).D x) ≤
      R.offAngleMomentBound e d := by
  rw [integral_Icc_eq_integral_Ioc]
  have hp := R.pin_in_prefix ht
  exact R.single_copy_moment_pin hs hbin ha ((R.proposition_local hs).classes e)
    measurableSet_Ioc (Ioc_subset_Ioc_right hu) hp.1 hp.2
    (fun hi hw => R.center_bound_pi_of_not_edgeException hi hw ht)
    (fun hr hd => ⟨t, edgeException_recent R e hr hd ht, rfl⟩)

/-- Both copies share just the sampled time. The exceptional sets and closest
approaches may differ. The large-N threshold precedes the histories. -/
theorem pin_off_matching (bg : Background) {err : ℝ} (herr : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ R S : Trial A, R.q = qChoice bg err herr → S.q = qChoice bg err herr →
      R.Stopped → S.Stopped → ∀ e : Edge A.n,
      ¬ R.P.tiny e → ¬ S.P.tiny e → ¬ R.G.angle R.L e → ¬ S.G.angle S.L e →
      ∀ t, t ∉ edgeException R e (d2 bg) → t ∉ edgeException S e (d2 bg) →
      (∫ x in R.commonSet S, |x - max t 0| * R.kernel S e e x) ≤
        R.N ^ (-chiMin bg / 2) := by
  filter_upwards [eventually_offAngle_eighth bg herr] with n hn
  intro A hA hm R S hR hS sr ss e br bs ar aS t tr ts
  have r := (R.off_matching_one sr br ar tr (min_le_left _ S.P.s)).trans (hn R hA hm hR)
  have s := (S.off_matching_one ss bs aS ts (min_le_right R.P.s _)).trans (hn S hA hm hS)
  refine (R.kernel_moment_le (e := e) S (max t 0) measurableSet_Icc isCompact_Icc
    (R.common_left S) (R.common_right S)).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add r s) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by rw [show S.N = R.N from rfl]; ring)

variable (S : Trial A)

lemma kernel_mass_star (e : Edge A.n) :
    (∫ x in R.commonSet S, R.kernel S e e x) ≤ 4 * (R.G.star e + S.G.star e) := by
  have hr := (R.G.path e).interval (R.common_left S) (R.G.path e).cD
  have hs := (S.G.path e).interval (R.common_right S) (S.G.path e).cD
  have h := setIntegral_mono_on (R.kernel_int S e e (R.common_left S) (R.common_right S))
    ((hr.add hs).const_mul 4) measurableSet_Icc
    (fun _ hx => R.kernel_le_self (e := e) S (R.common_left S hx) (R.common_right S hx))
  rw [integral_const_mul] at h
  simp only [Pi.add_apply, integral_add hr hs] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (R.integral_D_le_star (e := e) (R.common_left S))
      (S.integral_D_le_star (e := e) (R.common_right S))) (by norm_num))

lemma kernel_mass_weight {b : ℝ} (hr : R.G.w e ≤ R.N ^ b) (hs : S.G.w e ≤ S.N ^ b) :
    (∫ x in R.commonSet S, R.kernel S e e x) ≤ 8 * Real.log R.N * R.N ^ b := by
  have aux (X : Trial A) (h : X.G.w e ≤ X.N ^ b) :
      X.G.star e ≤ Real.log R.N * R.N ^ b := by
    have hl : (X.G.path e).Z ≤ Real.log X.N :=
      mul_le_of_le_one_left (Real.log_nonneg X.one) (X.G.path e).cost_one
    exact (X.star_le_Z_weight (e := e)).trans
      (mul_le_mul hl h (X.G.ww e).le (Real.log_nonneg X.one))
  exact (R.kernel_mass_star S e).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (aux R hr) (aux S hs))
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

theorem pin_removed_weak {a : ℝ} (hr : R.G.w e ≤ R.N ^ (-a)) (hs : S.G.w e ≤ S.N ^ (-a)) :
    (∫ x in R.commonSet S, R.kernel S e e x) ≤ 8 * Real.log R.N * R.N ^ (-a) :=
  R.kernel_mass_weight S hr hs

theorem pin_removed_extra {a : ℝ} (hr : R.G.star e ≤ R.N ^ (-a/2))
    (hs : S.G.star e ≤ S.N ^ (-a/2)) :
    (∫ x in R.commonSet S, R.kernel S e e x) ≤ 8 * R.N ^ (-a/2) := by
  exact (R.kernel_mass_star S e).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hr hs)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by rw [show S.N = R.N from rfl]; ring))

theorem pin_removed_ordinary {b k C d : ℝ} {l : Timing.PairId A.n}
    (wrd : R.WordData S k C d)
    (hr : R.eventW l ≤ R.N ^ b) (hs : S.eventW l ≤ S.N ^ b)
    (hbr : b < 1/3 - 5*R.L.nu) (hbs : b < 1/3 - 5*S.L.nu)
    (ha : b < 1/3 - 3*R.L.chi) :
    (∫ x in R.commonSet S, R.kernel S (R.label l) (R.label l) x) ≤
        8 * Real.log R.N * R.N ^ b ∧ R.m₀ S l ≤ R.N ^ (-R.L.chi / 5) := by
  have hr' : R.eventW l ≤ R.N ^ (2*(b/2)) := by rwa [show 2*(b/2) = b by ring]
  have hs' : S.eventW l ≤ S.N ^ (2*(b/2)) := by rwa [show 2*(b/2) = b by ring]
  have rb := R.not_tiny_of_small_weight hr' (by linarith)
  have sb := S.not_tiny_of_small_weight hs' (by linarith)
  exact ⟨R.kernel_mass_weight S hr hs, (R.regular_of_light S wrd rb sb hr' (by linarith)).1⟩

end
end NewtonI.Physical.Trial
