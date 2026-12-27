import CoulombR3.Section2.JetField
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Jet
open ContinuousLinearMap
variable {C M R L T : ℝ} [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem linear (A : X →L[ℝ] Y) : Good (max 1 ‖A‖) A := by
  apply good (d := fun _ => A) (b := fun _ => 0)
  refine ⟨le_max_left ..,fun _ => A.hasFDerivAt,fun x => hasFDerivAt_const _ _,
    fun _ => le_max_right ..,fun _ => ?_,fun x y => ?_⟩
  · exact (norm_zero (E := X →L[ℝ] X →L[ℝ] Y)).le.trans (zero_le_one.trans (le_max_left ..))
  · rw [sub_zero]
    exact (norm_zero (E := X →L[ℝ] X →L[ℝ] Y)).le.trans
      (mul_nonneg (zero_le_one.trans (le_max_left ..)) (norm_nonneg _))

theorem plus {f g : X → Y} (hf : Good C f) (hg : Good M g) : Good (C+M) (f+g) := by
  unfold Good at hf hg
  have hp := hf.pos
  have hq := hg.pos
  apply good
  refine ⟨by linarith,fun x => (hf.df x).add (hg.df x),fun x => (hf.dd x).add (hg.dd x),
    fun x => (norm_add_le ..).trans (add_le_add (hf.bd x) (hg.bd x)),
    fun x => (norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).trans (add_le_add (hf.bb x) (hg.bb x)),?_⟩
  intro x y
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)).trans (add_le_add (hf.lip x y) (hg.lip x y))

def vC (C R : ℝ) :=
  max 1 ‖(inl ℝ R3 R3).comp (snd ℝ R3 R3)‖ +
    cost (cost (max 1 ‖fst ℝ R3 R3‖) (fieldC C R)) (max 1 ‖inr ℝ R3 R3‖)

theorem velocity {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Good C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Good (vC C R) (Box.vector g t) := by
  have e : Box.vector g t = ⇑((inl ℝ R3 R3).comp (snd ℝ R3 R3)) +
      (⇑(inr ℝ R3 R3) ∘ selfField g t ∘ ⇑(fst ℝ R3 R3)) := by
    funext z
    simp [Box.vector]
  rw [e]
  exact plus (linear _) (good (compose (good (compose (linear _) (field h hl hj ht))) (linear _)))

theorem cb {g : X → Y} (hs : HasCompactSupport g) (hc : Continuous g) :
    ∃ D, ∀ x, ‖g x‖ ≤ D := by
  obtain ⟨D,d⟩ := (show IsCompact (tsupport g) from hs).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D 0,fun x => ?_⟩
  by_cases e : g x = 0
  · simp [e]
  exact (d x (subset_closure (show x ∈ support g from e))).trans (le_max_left ..)

theorem compact_lip {g : X → Y} (hs : HasCompactSupport g) (hc : ContDiff ℝ ∞ g) :
    ∃ D, ∀ x y, ‖g x-g y‖ ≤ D*‖x-y‖ := by
  obtain ⟨D,d⟩ := cb (hs.fderiv ℝ) (hc.continuous_fderiv (by simp))
  exact ⟨D,mean (fun x => (hc.differentiable (by simp) x).hasFDerivAt) d⟩

structure Smooth (p : X → Y) : Prop where
  hs : HasCompactSupport p
  hc : ContDiff ℝ ∞ p

theorem Smooth.next {p : X → Y} (h : Smooth p) : Smooth (fderiv ℝ p) :=
  ⟨h.hs.fderiv ℝ,h.hc.fderiv_right (m := ∞) (by simp)⟩
theorem Smooth.bd {p : X → Y} (h : Smooth p) : ∃ B, ∀ x, ‖p x‖ ≤ B :=
  cb h.hs h.hc.continuous
theorem Smooth.lip {p : X → Y} (h : Smooth p) : ∃ B, ∀ x y, ‖p x-p y‖ ≤ B*‖x-y‖ :=
  compact_lip h.hs h.hc
theorem Smooth.diff {p : X → Y} (h : Smooth p) (x : X) : HasFDerivAt p (fderiv ℝ p x) x :=
  (h.hc.differentiable (by simp) x).hasFDerivAt

set_option maxHeartbeats 450000 in
theorem initial {p : X → ℝ} (hs : HasCompactSupport p) (hc : ContDiff ℝ ∞ p) :
    ∃ C, Good C p := by
  have h : Smooth p := ⟨hs,hc⟩
  obtain ⟨A,a⟩ := h.next.bd
  obtain ⟨B,b⟩ := h.next.next.bd
  obtain ⟨D,d⟩ := h.next.next.lip
  unfold Good
  refine ⟨max 1 (max A (max B D)),le_max_left ..,
    h.diff,h.next.diff,
    fun x => (a x).trans (le_max_of_le_right (le_max_left ..)),
    fun x => (b x).trans (le_max_of_le_right (le_max_of_le_right (le_max_left ..))),?_⟩
  exact fun x y => (d x y).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) (norm_nonneg _))
end Jet
end
end CoulombR3.Section2.Background.Picard
