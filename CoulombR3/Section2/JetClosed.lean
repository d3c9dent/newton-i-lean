import CoulombR3.Section2.JetChain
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
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {C : ℝ} {f : X → Y} {d : X → X →L[ℝ] Y}
theorem rem (hd : ∀ x, HasFDerivAt f (d x) x)
    (hl : ∀ x y, ‖d x-d y‖ ≤ C*‖x-y‖) (hc : 1 ≤ C) (x z : X) :
    ‖f (x+z)-f x-d x z‖ ≤ C*‖z‖*‖z‖ := by
  have hh := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ => (hd y).hasFDerivWithinAt) (φ := d x) (C := C*‖z‖)
    (s := closedBall x ‖z‖) ?_ (convex_closedBall x ‖z‖) (mem_closedBall_self (norm_nonneg z))
    (show x+z ∈ closedBall x ‖z‖ by simp [mem_closedBall,dist_eq_norm])
  · simpa using hh
  · intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    exact (hl y x).trans (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hc))

theorem of_rem (hc : 1 ≤ C) {x : X} {A : X →L[ℝ] Y}
    (h : ∀ z, ‖f (x+z)-f x-A z‖ ≤ C*‖z‖*‖z‖) : HasFDerivAt f A x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have hp := zero_lt_one.trans_le hc
  filter_upwards [ball_mem_nhds (0:X) (show 0 < ε/C by positivity)] with z hz
  rw [mem_ball,dist_zero_right] at hz
  exact (h z).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀' hp).mp hz.le) (norm_nonneg _))

theorem limitD {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {u : ι → X → Y} {D : ι → X → X →L[ℝ] Y}
    (hc : 1 ≤ C) (hd : ∀ᶠ n in l, ∀ x, HasFDerivAt (u n) (D n x) x)
    (hb : ∀ᶠ n in l, ∀ x, ‖D n x‖ ≤ C)
    (hl : ∀ᶠ n in l, ∀ x y, ‖D n x-D n y‖ ≤ C*‖x-y‖)
    (ht : ∀ x, Tendsto (fun n => u n x) l (𝓝 (f x))) (x : X) :
    DifferentiableAt ℝ f x ∧ Tendsto (fun n => D n x) l (𝓝 (fderiv ℝ f x)) := by
  have sub (ns : ℕ → ι) (hs : Tendsto ns atTop l) :
      ∃ ms : ℕ → ℕ, DifferentiableAt ℝ f x ∧
        Tendsto (fun n => D (ns (ms n)) x) atTop (𝓝 (fderiv ℝ f x)) := by
    obtain ⟨A,_,ms,hm,ha⟩ := (isCompact_closedBall (0:X →L[ℝ] Y) C).tendsto_subseq'
      (x := fun n => D (ns n) x) (by
        apply Eventually.frequently
        filter_upwards [hs.eventually hb] with n hn using mem_closedBall_zero_iff.mpr (hn x))
    have hns := hs.comp hm.tendsto_atTop
    have he : HasFDerivAt f A x := by
      apply of_rem hc
      intro z
      apply le_of_tendsto ((((ht (x+z)).comp hns).sub ((ht x).comp hns)).sub
        ((show Continuous (fun a : X →L[ℝ] Y => a z) by fun_prop).continuousAt.tendsto.comp ha)).norm
      filter_upwards [hns.eventually hd,hns.eventually hl] with n h k using rem h k hc x z
    exact ⟨ms,he.differentiableAt,he.fderiv.symm ▸ ha⟩
  constructor
  · obtain ⟨ns,hs⟩ := exists_seq_tendsto l
    exact (sub ns hs).choose_spec.1
  · exact tendsto_of_subseq_tendsto fun ns hs => ⟨_,(sub ns hs).choose_spec.2⟩

def Good (C : ℝ) (f : X → Y) := Jet C f (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f))
theorem good {b : X → X →L[ℝ] X →L[ℝ] Y} (h : Jet C f d b) : Good C f := by
  unfold Good
  rw [show fderiv ℝ f = d from funext fun x => (h.df x).fderiv,
    show fderiv ℝ d = b from funext fun x => (h.dd x).fderiv]
  exact h

theorem closed {u : ℕ → X → Y} (h : ∀ n, Good C (u n))
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Good C f := by
  unfold Good at *
  have a := limitD (h 0).pos (Eventually.of_forall fun n => (h n).df)
    (Eventually.of_forall fun n => (h n).bd)
    (Eventually.of_forall fun n => mean (h n).dd (h n).bb) ht
  have b := limitD (h 0).pos (Eventually.of_forall fun n => (h n).dd)
    (Eventually.of_forall fun n => (h n).bb)
    (Eventually.of_forall fun n => (h n).lip) (fun x => (a x).2)
  exact ⟨(h 0).pos,fun x => (a x).1.hasFDerivAt,fun x => (b x).1.hasFDerivAt,
    fun x => le_of_tendsto (a x).2.norm (Eventually.of_forall fun n => (h n).bd x),
    fun x => le_of_tendsto (b x).2.norm (Eventually.of_forall fun n => (h n).bb x),
    fun x y => le_of_tendsto ((b x).2.sub (b y).2).norm (Eventually.of_forall fun n => (h n).lip x y)⟩
end Jet
end
end CoulombR3.Section2.Background.Picard
