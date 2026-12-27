import NewtonI.Dress.Charge

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

namespace Charge
variable (D : Charge a b)
variable {s : ℝ}

lemma cost_sub (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : s ≤ t) :
    (∫ u in s..t, D.f u) ≤ D.m :=
  (intervalIntegral.integral_mono_interval hs.1 h ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono (fun u hu => D.pos u (Ioc_subset_Icc_self hu)))
    (D.cont.intervalIntegrable_of_Icc (hs.1.trans hs.2))).trans D.cost

def trim (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : s ≤ t) : Charge s t where
  f := D.f
  m := D.m
  τ := D.τ
  cont := D.cont.mono (Icc_subset_Icc hs.1 ht.2)
  pos u hu := D.pos u (Icc_subset_Icc hs.1 ht.2 hu)
  mn := D.mn
  cost := D.cost_sub hs ht h
  moment := (intervalIntegral.integral_mono_interval hs.1 h ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono (fun u hu =>
      mul_nonneg (abs_nonneg _) (D.pos u (Ioc_subset_Icc_self hu))))
    (D.cm.intervalIntegrable_of_Icc (hs.1.trans hs.2))).trans D.moment

def reverse : Charge (-b) (-a) where
  f u := D.f (-u)
  m := D.m
  τ := -D.τ
  mn := D.mn
  cont := D.cont.comp continuousOn_id.neg
    (fun u hu => ⟨le_neg.mp hu.2,neg_le.mp hu.1⟩)
  pos u hu := D.pos (-u) ⟨le_neg.mp hu.2,neg_le.mp hu.1⟩
  cost := by
    rw [intervalIntegral.integral_comp_neg,neg_neg,neg_neg]
    exact D.cost
  moment := by
    have hh := intervalIntegral.integral_comp_neg (a:=-b) (b:=-a) (fun u => |u-D.τ| * D.f u)
    rw [neg_neg,neg_neg] at hh
    apply le_trans _ (hh.le.trans D.moment)
    apply le_of_eq
    exact intervalIntegral.integral_congr (fun u _ => by
      rw [show u - -D.τ = -(-u-D.τ) by ring,abs_neg])
end Charge

end
end NewtonI.Dress
