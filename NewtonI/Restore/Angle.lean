import NewtonI.Restore.Local

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}


variable {e : Edge A.n} {C v : ℝ}

def angleCost (H r Y v C : ℝ) := 2*Y*v+C*nearCost H r Y v*C

lemma angle (hs : s ∈ P.commonSet Q) (h : Bounded P Q e Y)
    (z : Slow.phase P Q e s = 0) (a : Partial P Q e.l e.r r)
    (b : Partial P Q e.r e.l r) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (ctrl : Coordinates.TwoLoads (P.kernel Q e e) (P.commonTime Q) s C)
    (mass : (∫ t in P.commonSet Q, |t-s| * P.kernel Q e e t) ≤ C)
    (tail : (∫ t in P.commonSet Q \ P.pinWindow Q v s, |t-s| * P.kernel Q e e t) ≤ P.N^(-v)) :
    Small P Q e.l e.r (angleCost A.H r Y (P.N^(-v)) C) := by
  let U := P.pinWindow Q v s
  have w : U ⊆ P.commonSet Q := inter_subset_left
  have m : MeasurableSet U := P.pinWindow_meas Q v s
  have hi := (kick_cont P Q e).norm.integrableOn_Icc (μ:=volume)
  have y := h.nn
  have hn := P.nn
  have nn := A.field.nn
  apply cost_from_integral
  rw [← eq_sub_iff_add_eq.mp (setIntegral_sdiff m hi w)]
  unfold angleCost
  apply add_le_add
  · exact (integrate_impact (measurableSet_Icc.diff m) sdiff_subset
      (fun _ ht => h.pull hs ht.1 (rel_zero z).1)).trans
        (mul_le_mul_of_nonneg_left tail (by positivity))
  have j : (∫ t in U, |t-s| * P.kernel Q e e t) ≤ C :=
    (setIntegral_mono_set (P.pin_kernel_integrable Q e s)
      (Eventually.of_forall fun t => mul_nonneg (abs_nonneg _) (P.kernel_nonneg Q e e t))
      w.eventuallySubset).trans mass
  have k (t) (ht : t ∈ U) : |t-s| ≤ P.N^(-v) :=
    ht.2.trans (div_le_self (by positivity) (by norm_num))
  exact (integrate_impact m w (fun t ht => near_pos hs (w ht) h z a b hr ctrl (k t ht))).trans
    (mul_le_mul_of_nonneg_left j (by unfold nearCost; positivity))

end
end NewtonI.Restore

