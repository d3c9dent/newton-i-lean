import CoulombR3.Section2.ScaledFlow
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

variable {T R L : ℝ}
theorem raiseC {g : ℝ → PhasePoint → X} (h : CompactJet R C T g) (he : C ≤ M) :
    CompactJet R M T g :=
  ⟨h.pos.trans he,h.cont,fun t ht x => (h.bd t ht x).trans he,h.supp⟩

theorem cap_scale (A : R3 →L[ℝ] X →L[ℝ] Y) : cap A (C*D) R = cap A C R * D := by
  unfold cap; ring

theorem field {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Reg D C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Reg D (fieldC C R) (selfField g t) := by
  have H : ∀ r ∈ Icc 0 T, Good (C*D^2) (g r) := fun r hr => Bound.full (hj r hr)
  obtain ⟨c1,c2⟩ := joints H h.cont (ht.1.trans ht.2)
  unfold Reg at hj
  have a : CompactJet R C T g :=
    ⟨h.pos.trans hl,h.cont,fun s hs z => (h.bd s hs z).trans hl,h.supp⟩
  have hd := (hj t ht).scale
  have hn := zero_le_one.trans hd
  have hcd : C ≤ C*D := le_mul_of_one_le_right a.pos hd
  have hcd' : C*D ≤ C*D^2 := mul_le_mul_of_nonneg_left (by nlinarith) a.pos
  have b := a.next (fun r hr => (hj r hr).df) c1 (fun r hr => (hj r hr).bd)
  have b' := raiseC b hcd
  have c := b'.next (fun r hr => (hj r hr).dd) c2 (fun r hr => (hj r hr).bb)
  rw [selfField_eq]
  apply reg
  refine ⟨hd,le_max_left ..,a.deriv scalarK (fun r hr => (hj r hr).df) b ht,
    b'.deriv _ (fun r hr => (hj r hr).dd) c ht,?_,?_,?_⟩
  · exact fun x => (convolution_bound b _ ht x).trans (le_max_of_le_right (le_max_left ..))
  · intro x
    refine (convolution_bound c (liftK (liftK scalarK)) ht x).trans ?_
    rw [cap_scale]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_left ..))) hn
  · intro x y
    refine (convolution_lip (raiseC c hcd') (liftK (liftK scalarK)) ht (hj t ht).lip x y).trans ?_
    rw [cap_scale,← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) (sq_nonneg _)) (norm_nonneg _)

open ContinuousLinearMap
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
theorem plus {f g : X → Y} (hf : Reg D C f) (hg : Reg D M g) : Reg D (C+M) (f+g) := by
  unfold Reg at hf hg
  have hp := hf.pos
  have hq := hg.pos
  apply reg
  refine ⟨hf.scale,by linarith,fun x => (hf.df x).add (hg.df x),fun x => (hf.dd x).add (hg.dd x),
    fun x => (norm_add_le ..).trans (add_le_add (hf.bd x) (hg.bd x)),
    fun x => by rw [add_mul]; exact (norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).trans (add_le_add (hf.bb x) (hg.bb x)),?_⟩
  intro x y
  rw [add_sub_add_comm,add_mul C M,add_mul]
  exact (norm_add_le (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)).trans (add_le_add (hf.lip x y) (hg.lip x y))


theorem velocity {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Reg D C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Reg D (vC C R) (Box.vector g t) := by
  have e : Box.vector g t = ⇑((inl ℝ R3 R3).comp (snd ℝ R3 R3)) +
      (⇑(inr ℝ R3 R3) ∘ selfField g t ∘ ⇑(fst ℝ R3 R3)) := by
    funext z
    simp [Box.vector]
  rw [e]
  have hd := Bound.scale (hj t ht)
  exact plus (of_good hd (linear _)) (reg (Scaled.compose (reg (Scaled.compose (of_good hd (linear _))
    (field h hl hj ht))) (of_good hd (linear _))))


end Scaled
end
end CoulombR3.Section2.Background.Picard
