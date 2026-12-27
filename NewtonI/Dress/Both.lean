import NewtonI.Dress.Estimate
import NewtonI.Dress.Reverse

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
variable {s : ℝ} {w x : ℝ → ℝ}

def From (D : ι → Charge a b) (s : ℝ) (w x : ℝ → ℝ) (M : ℝ) :=
  ∀ t ∈ Icc a b, ∃ F : ℝ → ℝ, ContinuousOn F (uIcc s t) ∧
    x t ≤ M*w t + (∫ u in min s t..max s t, F u) ∧
    ∀ u ∈ uIcc s t, 2*w u*F u ≤ w t*|t-u| * total D u*x u

lemma reverse_at (h : From D s w x M) :
    From (fun i => (D i).reverse) (-s) (fun u => w (-u)) (fun u => x (-u)) M := by
  intro t ht
  obtain ⟨F,hc,hs,hf⟩ := h (-t) ⟨le_neg.mp ht.2,neg_le.mp ht.1⟩
  have eq : min s (-t) = -max (-s) t := by
    rcases le_total (-s) t with h|h
    · rw [max_eq_right h,min_eq_right (neg_le.mp h)]
    rw [max_eq_left h,min_eq_left (le_neg.mp h),neg_neg]
  have eq' : max s (-t) = -min (-s) t := by
    rcases le_total (-s) t with h|h
    · rw [min_eq_left h,max_eq_left (neg_le.mp h),neg_neg]
    rw [min_eq_right h,max_eq_right (le_neg.mp h)]
  have sub : MapsTo (fun u => -u) (uIcc (-s) t) (uIcc s (-t)) := by
    intro u hu
    change -u ∈ Icc (min s (-t)) (max s (-t))
    rw [eq,eq']
    exact ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩
  refine ⟨fun u => F (-u),hc.comp continuousOn_id.neg sub,?_,?_⟩
  · rw [intervalIntegral.integral_comp_neg,← eq,← eq']
    exact hs
  intro u hu
  have q := hf _ (sub hu)
  rw [show -t - -u = -(t-u) by ring,abs_neg] at q
  exact q

theorem forward (hr : 0 < r) (hw : ∀ u ∈ Icc a b, 1 ≤ w u) (hm : 0 ≤ M)
    (h : From D s w x M) (cx : ContinuousOn x (Icc a b)) (nx : ∀ u ∈ Icc a b, 0 ≤ x u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    x t ≤ 2*M * (w t * Real.exp (r*(t-s)) * price D r) := by
  let C := fun i => (D i).trim hs ht hst
  have sub := Icc_subset_Icc hs.1 ht.2
  have q : Driven C w x M := by
    intro u hu
    obtain ⟨F,hc,hx,hf⟩ := h u (sub hu)
    rw [uIcc_of_le hu.1] at hc hf
    rw [min_eq_left hu.1,max_eq_right hu.1] at hx
    refine ⟨F,hc.intervalIntegrable_of_Icc hu.1,hx,?_⟩
    intro v hv
    have hh := hf v hv
    rw [abs_of_nonneg (sub_nonneg.mpr hv.2)] at hh
    exact hh
  exact estimate C hr (fun _ hu => hw _ (sub hu)) hm q (cx.mono sub)
    (fun _ hu => nx _ (sub hu)) (right_mem_Icc.mpr hst)

theorem both (hr : 0 < r) (hw : ∀ u ∈ Icc a b, 1 ≤ w u) (hm : 0 ≤ M)
    (h : From D s w x M) (cx : ContinuousOn x (Icc a b)) (nx : ∀ u ∈ Icc a b, 0 ≤ x u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    x t ≤ 2*M * (w t * Real.exp (r*|t-s|) * price D r) := by
  rcases le_total s t with hst|hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact forward D hr hw hm h cx nx hs ht hst
  have rev {u : ℝ} (hu : u ∈ Icc a b) : -u ∈ Icc (-b) (-a) :=
    ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩
  have sub : MapsTo (fun u => -u) (Icc (-b) (-a)) (Icc a b) :=
    fun _ hu => ⟨le_neg.mp hu.2,neg_le.mp hu.1⟩
  have hh := forward (fun i => (D i).reverse) hr (fun u hu => hw _ (sub hu)) hm
    (reverse_at D h) (cx.comp continuousOn_id.neg sub) (fun _ hu => nx _ (sub hu))
    (rev hs) (rev ht) (neg_le_neg hst)
  simp only [neg_neg,show -t - -s = |t-s| by rw [abs_of_nonpos (sub_nonpos.mpr hst)]; ring] at hh
  exact hh

end
end NewtonI.Dress
