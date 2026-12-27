import CoulombR3.Section2.JetFlow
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
variable {C T R L : ℝ} [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

def cap (A : R3 →L[ℝ] X →L[ℝ] Y) (C R : ℝ) := ‖A‖*C*mass R

theorem convolution_bound {g : ℝ → PhasePoint → X} (h : CompactJet R C T g)
    (A : R3 →L[ℝ] X →L[ℝ] Y) {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) :
    ‖convK A g t x‖ ≤ cap A C R :=
  (h.bound A ht x).trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (mul_nonneg (norm_nonneg A) h.pos))

theorem convolution_lip {g : ℝ → PhasePoint → X} (h : CompactJet R C T g)
    (A : R3 →L[ℝ] X →L[ℝ] Y) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hl : ∀ x y, ‖g t x-g t y‖ ≤ C*‖x-y‖) (x y : R3) :
    ‖convK A g t x - convK A g t y‖ ≤ (2*cap A C R)*‖x-y‖ := by
  have hc := h.pos
  let b := ‖A‖*C*‖x-y‖
  have hb : 0 ≤ b := by unfold b; positivity
  have hn (w : R3) (z : PhasePoint) : 0 ≤ major R b w z :=
    major_dom hb (by simp : dist w w ≤ 1) z (by positivity) (fun he => (he rfl).elim)
  unfold convK
  rw [← integral_sub (h.int A ht x) (h.int A ht y)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((h.int A ht x).sub (h.int A ht y)).norm
    ((major_int R b x).add (major_int R b y)) ?_).trans ?_)
  · intro z
    simp only [Pi.sub_apply,Pi.add_apply,term,← map_sub]
    have he : ‖A (coulombK z.1) (g t (flipAt x z) - g t (flipAt y z))‖ ≤ b*‖coulombK z.1‖ := by
      refine (act (A.le_opNorm _) (hl _ _)).trans_eq ?_
      have heq : ‖flipAt x z - flipAt y z‖ = ‖x-y‖ := by
        change ‖((x-z.1,z.2) : PhasePoint) - (y-z.1,z.2)‖ = _
        simp [Prod.norm_def,sub_sub_sub_cancel_right]
      rw [heq]; unfold b; ring
    by_cases hx : g t (flipAt x z) = 0
    · refine le_add_of_nonneg_of_le (hn x z) (major_dom hb (by simp : dist y y ≤ 1) z he ?_)
      intro hh
      exact h.supp t ht _ (fun hy => by simp [hx,hy] at hh)
    exact le_add_of_le_of_nonneg (major_dom hb (by simp : dist x x ≤ 1) z he
      (fun _ => h.supp _ ht _ hx)) (hn y z)
  · simp only [Pi.add_apply]
    rw [integral_add (major_int R b x) (major_int R b y),major_eq,major_eq]
    have h' := mul_le_mul_of_nonneg_left ((le_abs_self ((∫ z, nearK R z) + ∫ z, farK R z)).trans
      (le_add_of_nonneg_right zero_le_one)) hb
    refine (add_le_add h' h').trans_eq ?_
    unfold cap mass b; ring

def fieldC (C R : ℝ) := max 1 (max (cap (liftK scalarK) C R)
  (max (cap (liftK (liftK scalarK)) C R) (2*cap (liftK (liftK scalarK)) C R)))

theorem field {g : ℝ → PhasePoint → ℝ} (h : Box R L T g)
    (hl : L ≤ C) (hj : ∀ r ∈ Icc 0 T, Good C (g r)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Good (fieldC C R) (selfField g t) := by
  obtain ⟨c1,c2⟩ := joints hj h.cont (ht.1.trans ht.2)
  unfold Good at hj
  have a : CompactJet R C T g :=
    ⟨h.pos.trans hl,h.cont,fun s hs z => (h.bd s hs z).trans hl,h.supp⟩
  have b := a.next (fun r hr => (hj r hr).df) c1 (fun r hr => (hj r hr).bd)
  have c := b.next (fun r hr => (hj r hr).dd) c2 (fun r hr => (hj r hr).bb)
  rw [selfField_eq]
  apply good
  refine ⟨le_max_left ..,a.deriv scalarK (fun r hr => (hj r hr).df) b ht,
    b.deriv _ (fun r hr => (hj r hr).dd) c ht,?_,?_,?_⟩
  · exact fun x => (convolution_bound b _ ht x).trans (le_max_of_le_right (le_max_left ..))
  · exact fun x => (convolution_bound c _ ht x).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
  · intro x y
    exact (convolution_lip c _ ht (hj t ht).lip x y).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) (norm_nonneg _))
end Jet
end
end CoulombR3.Section2.Background.Picard
