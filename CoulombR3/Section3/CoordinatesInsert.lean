import CoulombR3.Section3.CoordinatesCost
import CoulombR3.Section3.Jacobian
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

namespace Layout
variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V}
    {P η X Y r : ℝ}

theorem resformula (fit : L.Fits a) (old : L.Bound ha A X) (h : (L.matrix ha A).det ≠ 0)
    (hr : r ∈ Icc (0:ℝ) 1) (hr' : (L.matrix ha (stage A (boost g) r)).det ≠ 0)
    (hc : L.Cost ha (stage A (boost g) r) g P η Y) (p : 0 ≤ P) (e : 0 ≤ η) (y : 0 ≤ Y) :
    L.peak ha (stage A (boost g) r) ≤ X*(1+P+η*Y) := by
  let C := stage A (boost g) r
  have ex := old.1
  apply Bound.peak_le
  refine ⟨by positivity,?_⟩
  intro u hu i x hx t ht j
  let z := L.column ha C u i x
  have iz : IntegrableOn z (Icc 0 a) := L.green_int_time ha C u (fire i x)
  have eq := congrFun (L.resolvent_formula ha A (boost g) fit h r hr' (fire i x) ht
    (Ioo_subset_Icc_self hu.1)) j.val
  have l := old.superposition g iz ht j (show |r| ≤ 1 from by rw [abs_of_nonneg hr.1]; exact hr.2)
  have prior := old.2 u hu i x hx t ht j
  change z t j - L.column ha A u i x t j = _ at eq
  have est : ‖z t j - L.column ha A u i x t j‖ ≤ X*(P+η*Y) := by
    rw [eq]
    exact l.trans (mul_le_mul_of_nonneg_left (hc.column u hu i x hx) ex)
  exact (norm_le_norm_sub_add _ (L.column ha A u i x t j)).trans
    ((add_le_add est prior).trans_eq (by ring))

/-- Perturb a group of rows together, including all moments where the
determinant might conceivably vanish. Only regular parameters are used
in estimating the response and the trace. -/
theorem insert (fit : L.Fits a) (old : L.Bound ha A X) (h : (L.matrix ha A).det ≠ 0)
    (acc : Accelerations g) (p : 0 ≤ P) (e : 0 ≤ η) (small : X*η ≤ 1/2)
    (bill : ∀ r ∈ Icc (0:ℝ) 1, (L.matrix ha (stage A (boost g) r)).det ≠ 0 →
      ∀ Y : ℝ, L.Bound ha (stage A (boost g) r) Y → L.Cost ha (stage A (boost g) r) g P η Y) :
    ∀ r ∈ Icc (0:ℝ) 1,
      (L.matrix ha (stage A (boost g) r)).det ≠ 0 ∧
      L.Bound ha (stage A (boost g) r) (2*X*(1+P)) ∧
      Real.exp (-(6*X*(1+P)*η))*|(L.matrix ha A).det| ≤ |(L.matrix ha (stage A (boost g) r)).det| := by
  let C := stage A (boost g)
  let d := fun r => |(L.matrix ha (C r)).det|
  have x := old.1
  have cont : Continuous d :=
    (ContinuousLinearMap.continuous_det.comp (L.matrix_cont ha A (boost g))).abs
  have z : d 0 = |(L.matrix ha A).det| := by
    have zero : C 0 = A := by
      unfold C stage
      apply ContinuousMap.ext
      intro t
      apply ContinuousLinearMap.ext
      intro v
      change A t v + (0:ℝ) • boost g t v = A t v
      rw [zero_smul,add_zero]
    unfold d; rw [zero]
  have zp : 0 < d 0 := z.symm ▸ abs_pos.mpr h
  have response (r) (hr : r ∈ Icc (0:ℝ) 1) (q : (L.matrix ha (C r)).det ≠ 0) :
      L.Bound ha (C r) (2*X*(1+P)) := by
    have b := L.peak_bound ha (C r) fit
    have step := resformula fit old h hr q (bill r hr q _ b) p e b.1
    exact b.mono (one_perturbation_response_bound b.1 step small)
  intro r hr
  have l : Real.exp (-(6*X*(1+P)*η)) * d 0 ≤ d r := by
    refine no_zero (by positivity) cont zp ?_ r hr
    intro s hs ds
    have q := abs_pos.mp ds
    obtain ⟨i,der⟩ := L.detformula ha fit A (boost g) (boost_trace acc) s q
    have tr := (bill s hs q _ (response s hs q)).trace_le i
    exact ⟨_,by linarith [le_abs_self (∫ u in Icc 0 a, L.diagonal ha (C s) (boost g) u)],der⟩
  have q := abs_pos.mp ((mul_pos (Real.exp_pos _) zp).trans_le l)
  rw [z] at l
  exact ⟨q,response r hr q,l⟩
end Layout

end
end CoulombR3.Section3.Coordinates
