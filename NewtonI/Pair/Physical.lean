import NewtonI.Pair.Work

/-! Newton-I §1.2. All other labels are collected in the external force.
The central force cancels in the centre equation, with twice the mass
in the relative equation. -/
open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 900000
variable {n : ℕ}

namespace Pair
def scale (n : ℕ) : ℝ := (n:ℝ)^(-(1:ℝ)/3)
lemma scale_pos (hn : 0 < n) : 0 < scale n := by unfold scale; positivity
lemma scale_cube (n : ℕ) : scale n ^ 3 = (n:ℝ)⁻¹ := by
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num [Real.rpow_neg_one]

def q (n : ℕ) (y v : R3) :=
  min 1 (‖y‖ + ‖v‖ + Real.sqrt (((n:ℝ) * ‖y‖)⁻¹))
lemma q_measurable (n : ℕ) : Measurable (uncurry (q n)) := by
  unfold q uncurry; fun_prop
lemma q_nonneg (n : ℕ) (y v : R3) : 0 ≤ q n y v := by
  unfold q; positivity
lemma q_le_one (n : ℕ) (y v : R3) : q n y v ≤ 1 := min_le_left _ _
lemma q_eq {y v : R3} {b : ℝ} (hb : b < 1) (h : q n y v ≤ b) :
    q n y v = ‖y‖ + ‖v‖ + Real.sqrt (((n:ℝ) * ‖y‖)⁻¹) := by
  unfold q at *
  apply min_eq_right
  by_contra! he
  rw [min_eq_left he.le] at h
  exact (not_lt_of_ge h) hb

end Pair

namespace Particles
def relV (x : State n) (i j : Fin n) := (x i).2 - (x j).2
def radius (x : State n) (i j : Fin n) := ‖diff x i j‖
def speedScale (x : State n) (i j : Fin n) := Pair.q n (diff x i j) (relV x i j)
def binary (b : ℝ) (x : State n) (i j : Fin n) := speedScale x i j ≤ Pair.scale n * b
def pairForce (x : State n) (i j : Fin n) := (-(n:ℝ)⁻¹) • coulombK (diff x i j)
def others (i j : Fin n) := (Finset.univ.erase i).erase j
def external (x : State n) (i j : Fin n) :=
  ∑ k ∈ others i j, (pairForce x i k - pairForce x j k)
def centreForce (x : State n) (i j : Fin n) :=
  (1/2:ℝ) • ∑ k ∈ others i j, (pairForce x i k + pairForce x j k)

lemma pairForce_self (x : State n) (i : Fin n) : pairForce x i i = 0 := by
  simp [pairForce,diff,CoulombR3.Section2.Particles.diff,coulombK]
lemma pairForce_antisymmetric (x : State n) (i j : Fin n) : pairForce x j i = -pairForce x i j := by
  have h : diff x j i = -diff x i j := (neg_sub _ _).symm
  rw [pairForce,pairForce,h,coulombK_neg,smul_neg]

lemma acc_eq_sum (x : State n) (i : Fin n) : acc x i = ∑ j, pairForce x i j := by
  unfold acc pairForce
  rw [← Finset.smul_sum, neg_smul]

lemma others_sum (x : State n) {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    ∑ l ∈ others i j, pairForce x k l = acc x k - pairForce x k i - pairForce x k j := by
  rw [others,Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩),
    Finset.sum_erase_eq_sub (Finset.mem_univ _),acc_eq_sum]

lemma relative_force (x : State n) {i j : Fin n} (h : i ≠ j) :
    acc x i - acc x j = Pair.acceleration (n:ℝ)⁻¹ (diff x i j) (external x i j) := by
  rw [external,Finset.sum_sub_distrib,others_sum x h,others_sum x h,pairForce_self,
    pairForce_self,pairForce_antisymmetric x i j,Pair.acceleration,pairForce]
  module

lemma centre_cancellation (x : State n) {i j : Fin n} (h : i ≠ j) :
    (1/2:ℝ) • (acc x i + acc x j) = centreForce x i j := by
  rw [centreForce,Finset.sum_add_distrib,others_sum x h,others_sum x h,pairForce_self,
    pairForce_self,pairForce_antisymmetric x i j]
  abel_nf

variable {T t : ℝ} {x : State n} {z : ℝ → State n} {i j : Fin n}
lemma Regular.dx (hz : Regular x T z) (ht : t ∈ Icc 0 T) (i : Fin n) :
    HasDerivAt (fun t => (z t i).1) (z t i).2 t :=
  (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hz.deriv t ht) i)
lemma Regular.dv (hz : Regular x T z) (ht : t ∈ Icc 0 T) (i : Fin n) :
    HasDerivAt (fun t => (z t i).2) (acc (z t) i) t :=
  (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hz.deriv t ht) i)
theorem Regular.dcentre (hz : Regular x T z) (ht : t ∈ Icc 0 T) (h : i ≠ j) :
    HasDerivAt (fun s => (1/2:ℝ) • ((z s i).2 + (z s j).2)) (centreForce (z t) i j) t :=
  (show HasDerivAt _ ((1/2:ℝ) • (acc (z t) i + acc (z t) j)) t from
    ((hz.dv ht i).add (hz.dv ht j)).const_smul _).congr_deriv (centre_cancellation _ h)
theorem Regular.relative (hz : Regular x T z) (ht : t ∈ Icc 0 T) (h : i ≠ j) :
    HasDerivAt (fun s => diff (z s) i j) (relV (z t) i j) t ∧
    HasDerivAt (fun s => relV (z s) i j)
      (Pair.acceleration (n:ℝ)⁻¹ (diff (z t) i j) (external (z t) i j)) t :=
  ⟨(hz.dx ht i).sub (hz.dx ht j),((hz.dv ht i).sub (hz.dv ht j)).congr_deriv
    (relative_force _ h)⟩

/-- The work and torque formulas (torque) for the unmodified system. -/
theorem Regular.work_torque (hz : Regular x T z) (ht : t ∈ Icc 0 T) (h : i ≠ j) :
    HasDerivAt (fun s => Pair.energy (n:ℝ)⁻¹ (diff (z s) i j) (relV (z s) i j))
      ⟪relV (z t) i j,external (z t) i j⟫ t ∧
    HasDerivAt (fun s => Pair.angular (diff (z s) i j) (relV (z s) i j))
      (Pair.angular (diff (z t) i j) (external (z t) i j)) t := by
  obtain ⟨hy,hu⟩ := hz.relative ht h
  exact ⟨hasDerivWithinAt_univ.mp (Pair.energy_deriv hy.hasDerivWithinAt
    hu.hasDerivWithinAt (hz.apart t ht i j h)),
    hasDerivWithinAt_univ.mp (Pair.angular_deriv_external hy.hasDerivWithinAt hu.hasDerivWithinAt)⟩

end Particles
end
end NewtonI
