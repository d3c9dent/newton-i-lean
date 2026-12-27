import CoulombR3.Section3.CoordinatesLocal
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

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

open Reduction.Blocks
variable {M : SimpleGraph V} {i j : V} {t u : ℝ}

namespace Layout

variable {d : V → ℕ} {p q : V}

theorem Rooted.det {D : Path a (Op (State n))} (o : L.Rooted M d) (fit : L.Fits a)
    (ha : 0 ≤ a) (f : Free V A) (m : Internal M g) (eq : D = A + boost g) :
    |(L.matrix ha D).det| = 1 := by
  let v := fun r => |(L.matrix ha (stage A (boost g) r)).det|
  have c : Continuous v :=
    (ContinuousLinearMap.continuous_det.comp (L.matrix_cont ha A (boost g))).abs
  have z : v 0 = 1 := by
    have q : stage A (boost g) 0 = A := by
      apply ContinuousMap.ext; intro t; apply ContinuousLinearMap.ext; intro x
      change A t x + (0:ℝ) • boost g t x = A t x
      rw [zero_smul,add_zero]
    unfold v
    rw [q,f.det ha o.ord fit,abs_one]
  have p : 0 < v 0 := by rw [z]; norm_num
  have nz : ∀ r ∈ Icc (0:ℝ) 1, Real.exp (-0)*v 0 ≤ v r :=
    no_zero (δ:=0) le_rfl c p (fun r _ h =>
      ⟨0,by simp,o.stationary fit f m r (abs_pos.mp h)⟩)
  have pos (r) (hr : r ∈ Icc (0:ℝ) 1) : 0 < v r :=
    (mul_pos (Real.exp_pos _) p).trans_le (nz r hr)
  have dz : ∀ r ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x => Real.log (v x)) 0 r :=
    fun r hr => o.stationary fit f m r (abs_pos.mp (pos _ (by simpa using hr)))
  have l : Real.log (v 1) = 0 := by
    have r := intervalIntegral.integral_eq_sub_of_hasDerivAt dz (intervalIntegrable_const (μ:=volume))
    simpa [z] using r.symm
  have e := (Real.exp_log (pos 1 ⟨zero_le_one,le_rfl⟩)).symm
  rw [l,Real.exp_zero] at e
  simpa [eq,v,stage] using e

end Layout

end
end CoulombR3.Section3.Coordinates
