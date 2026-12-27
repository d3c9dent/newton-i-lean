import NewtonI.Dress.Exponential

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

variable (D : ι → Charge a b)
variable {w x : ℝ → ℝ} {H : ℝ}

/-- A normalized Volterra inequality. Only an upper bound on the
integrand is used. In particular the moving multiplier w need not be smooth. -/
def Driven (D : ι → Charge a b) (w x : ℝ → ℝ) (M : ℝ) :=
  ∀ t ∈ Icc a b, ∃ F : ℝ → ℝ, IntervalIntegrable F volume a t ∧
    x t ≤ M * w t + ∫ u in a..t, F u ∧
    ∀ u ∈ Icc a t, 2*w u*F u ≤ w t*(t-u)*total D u*x u

lemma improve (hr : 0 < r) (hw : ∀ u ∈ Icc a b, 1 ≤ w u) (hm : 0 ≤ M)
    (h : Driven D w x M) (hH : 0 ≤ H)
    (hx : ∀ u ∈ Icc a b, x u ≤ H * scale D r w u) (ht : t ∈ Icc a b) :
    x t ≤ (M + H/2) * scale D r w t := by
  obtain ⟨F,hi,he,hf⟩ := h t ht
  let L := H/2*(w t * Real.exp (r*(t-a)))
  have hh := (initial_int (slope_cont D (ht.1.trans ht.2) r t) ht).const_mul L
  have hs := intervalIntegral.integral_mono_on ht.1 hi hh
    (fun u hu => pointwise D hr hw ht hu hH (hx u (Icc_subset_Icc_right ht.2 hu)) (hf u hu))
  rw [intervalIntegral.integral_const_mul,accumulated D r ht] at hs
  rw [add_mul]
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left (scale_self D hr hw ht) hm) (hs.trans ?_))
  have wp := zero_le_one.trans (hw t ht)
  have hl : 0 ≤ L := by unfold L; positivity
  unfold scale L
  linarith only [show 0 ≤ H/2*(w t * Real.exp (r*(t-a))) from hl]

theorem estimate (hr : 0 < r) (hw : ∀ u ∈ Icc a b, 1 ≤ w u) (hm : 0 ≤ M)
    (h : Driven D w x M) (cx : ContinuousOn x (Icc a b))
    (nx : ∀ u ∈ Icc a b, 0 ≤ x u) (ht : t ∈ Icc a b) :
    x t ≤ 2*M * (w t * Real.exp (r*(t-a)) * price D r) := by
  let S := (fun u => x u / scale D r w u) '' Icc a b
  have hp (u) (hu : u ∈ Icc a b) := zero_lt_one.trans_le (scale_ge D hr hw hu)
  have bd : BddAbove S := by
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image cx
    refine ⟨C,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (div_le_self (nx u hu) (scale_ge D hr hw hu)).trans (hC (mem_image_of_mem _ hu))
  have bound (u) (hu : u ∈ Icc a b) : x u ≤ sSup S * scale D r w u :=
    (div_le_iff₀ (hp u hu)).mp (le_csSup bd ⟨u,hu,rfl⟩)
  have hn : 0 ≤ sSup S :=
    (div_nonneg (nx t ht) (hp t ht).le).trans (le_csSup bd ⟨t,ht,rfl⟩)
  have hh : sSup S ≤ M + sSup S/2 := by
    apply csSup_le (show S.Nonempty from ⟨_,t,ht,rfl⟩)
    rintro _ ⟨u,hu,rfl⟩
    exact (div_le_iff₀ (hp u hu)).mpr (improve D hr hw hm h hn bound hu)
  have wt := zero_le_one.trans (hw t ht)
  exact (bound t ht).trans (mul_le_mul (by linarith : sSup S ≤ 2*M)
    (mul_le_mul_of_nonneg_left (weight_le D hr ht) (by positivity)) (hp t ht).le (by positivity))

end
end NewtonI.Dress
