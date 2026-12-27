import NewtonI.Background
import CoulombR3.Section2.FiniteParticles

/-!
# Unregularized attractive dynamics, (A) and §9.2

The vector field and energy on a collision-free chart. Only the local
Lipschitz estimate and the reciprocal derivative are shared with
CoulombR3.Section2.FiniteParticles. The attractive energy is K - U.
It cannot be used as a positive separation barrier.
-/

open MeasureTheory Set Filter
open scoped Topology NNReal
namespace NewtonI.Particles
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}
abbrev State := CoulombR3.Section2.Particles.State
abbrev diff := @CoulombR3.Section2.Particles.diff n
abbrev safe := @CoulombR3.Section2.Particles.safe n
theorem open_safe (d : ℝ) : IsOpen (safe (n:=n) d) := CoulombR3.Section2.Particles.open_safe d

def acc (z : State n) (i : Fin n) : R3 :=
  -((n:ℝ)⁻¹ • ∑ j, coulombK (diff z i j))
def rhs (z : State n) : State n := fun i => ((z i).2, acc z i)
def kinetic (z : State n) : ℝ := (∑ i, (1/2:ℝ)*‖(z i).2‖^2) / n
def potential (z : State n) : ℝ := (((n:ℝ)⁻¹ / 2) * ∑ i, ∑ j, ‖diff z i j‖⁻¹) / n
def energy (z : State n) : ℝ := kinetic z - potential z

theorem rhs_lip {d : ℝ} (hd : 0 < d) (hn : 0 < (n:ℝ)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (rhs (n:=n)) (safe d) := by
  obtain ⟨K,hK⟩ := CoulombR3.Section2.Particles.rhs_lip hd hn
  refine ⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro z hz w hw
  have e : dist (rhs z) (rhs w) =
      dist (CoulombR3.Section2.Particles.rhs z) (CoulombR3.Section2.Particles.rhs w) := by
    have he (i : Fin n) : nnDist (rhs z i) (rhs w i) =
        nnDist (CoulombR3.Section2.Particles.rhs z i) (CoulombR3.Section2.Particles.rhs w i) := by
      apply NNReal.eq
      simp only [coe_nnDist,rhs,acc,Prod.dist_eq,dist_neg_neg,CoulombR3.Section2.Particles.rhs,diff]
    simp only [dist_pi_def, he]
  rw [e]
  exact hK.dist_le_mul _ hz _ hw

theorem reciprocal {d : ℝ → R3} {t : ℝ} (v : ℝ → R3)
    (hdt : HasDerivAt d (v t) t) (hnorm_pos : 0 < ‖d t‖) :
    HasDerivAt (fun s => ‖d s‖⁻¹) (-inner ℝ (v t) (coulombK (d t))) t := by
    have hnorm_sq : HasDerivAt (fun s => ‖d s‖ ^ 2) (2 * inner ℝ (d t) (v t)) t := by
      have h1 := hdt.inner ℝ hdt
      simp only [real_inner_self_eq_norm_sq] at h1
      convert h1 using 1
      rw [real_inner_comm (v t) (d t)]
      ring
    have hnorm : HasDerivAt (fun s => ‖d s‖) (‖d t‖⁻¹ * inner ℝ (d t) (v t)) t := by
      have hsqrt := Real.hasDerivAt_sqrt (ne_of_gt (pow_pos hnorm_pos 2))
      have hcomp := hsqrt.comp t hnorm_sq
      have heq : (Real.sqrt ∘ fun s => ‖d s‖ ^ 2) = fun s => ‖d s‖ := by
        funext s; exact Real.sqrt_sq (norm_nonneg (d s))
      rw [heq] at hcomp
      refine hcomp.congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg (d t))]
      field_simp [ne_of_gt hnorm_pos]
    have hinv := hnorm.inv (ne_of_gt hnorm_pos)
    refine hinv.congr_deriv ?_
    unfold coulombK
    rw [real_inner_smul_right, real_inner_comm (v t)]
    field_simp [ne_of_gt hnorm_pos]


theorem energy_deriv {z : ℝ → State n} {t : ℝ}
    (h : HasDerivAt z (rhs (z t)) t)
    (hs : ∀ i j, i ≠ j → 0 < ‖diff (z t) i j‖) :
    HasDerivAt (fun r => energy (z r)) 0 t := by
  let P := z t
  let w (i j : Fin n) := inner ℝ (P i).2 (coulombK (diff P i j))
  have hk (i : Fin n) : HasDerivAt (fun r => (1/2:ℝ)*‖(z r i).2‖^2)
      (-((n:ℝ)⁻¹ * ∑ j, w i j)) t := by
    have hv : HasDerivAt (fun r => (z r i).2) (rhs (z t) i).2 t :=
      (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h i)
    have H := (hv.inner ℝ hv).const_mul (1/2:ℝ)
    simp only [real_inner_self_eq_norm_sq] at H
    refine H.congr_deriv ?_
    unfold rhs acc
    simp only [inner_neg_left, inner_neg_right,real_inner_comm _ ((n:ℝ)⁻¹ • _), real_inner_smul_right,inner_sum]
    unfold w P
    ring
  have hp (i j : Fin n) : HasDerivAt (fun r => ‖diff (z r) i j‖⁻¹)
      (-(w i j + w j i)) t := by
    by_cases e : i = j
    · subst j
      simp [diff,CoulombR3.Section2.Particles.diff,w,coulombK]
      exact hasDerivAt_const _ _
    have hx : HasDerivAt (fun r => diff (z r) i j) ((P i).2 - (P j).2) t :=
      (((ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h i)).sub
        ((ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h j)))
    refine (reciprocal (fun r => (z r i).2 - (z r j).2) hx (hs i j e)).congr_deriv ?_
    have he : diff P j i = -diff P i j := by unfold diff CoulombR3.Section2.Particles.diff; abel
    unfold w
    rw [he,coulombK_neg,inner_neg_right,inner_sub_left,sub_eq_add_neg]
  have h1 := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hk i)
  have h2 := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hp i j))
  refine ((h1.div_const (n:ℝ)).sub ((h2.const_mul ((n:ℝ)⁻¹ / 2)).div_const (n:ℝ))).congr_deriv ?_
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j => w j i)]
  ring


structure Regular (x : State n) (T : ℝ) (z : ℝ → State n) : Prop where
  initial : z 0 = x
  deriv : ∀ t ∈ Icc 0 T, HasDerivAt z (rhs (z t)) t
  apart : ∀ t ∈ Icc 0 T, z t ∈ safe 0

variable {T U : ℝ} {x : State n} {z y : ℝ → State n}

theorem Regular.cont (h : Regular x T z) : ContinuousOn z (Icc 0 T) :=
  fun t ht => (h.deriv t ht).continuousAt.continuousWithinAt

theorem Regular.mono (h : Regular x T z) (hu : U ≤ T) : Regular x U z :=
  ⟨h.initial,fun t ht => h.deriv t (Icc_subset_Icc_right hu ht),
    fun t ht => h.apart t (Icc_subset_Icc_right hu ht)⟩

theorem Regular.conservation (h : Regular x T z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy (z t) = energy x := by
  have H (s) (hs : s ∈ uIcc 0 t) :=
    energy_deriv (h.deriv s (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht hs))
      (h.apart s (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht hs))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt H
    (intervalIntegrable_const (μ := volume) (a := 0) (b := t))
  simp only [intervalIntegral.integral_zero, h.initial] at he
  exact sub_eq_zero.mp he.symm
end
end NewtonI.Particles
