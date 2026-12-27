import NewtonI.Binary.Comparison
import NewtonI.Pair.Initial

/-! Rescaling of the binary hypothesis and uniform control of the mean
position and mean velocity. -/
open MeasureTheory Set Function Filter
open scoped RealInnerProductSpace Topology
open CoulombR3.Section1
namespace NewtonI.Binary
open Particles
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
variable {n : ℕ} {b S R M : ℝ}

def threshold (b : ℝ) := 2 / b^20
lemma threshold_pos (hb : 0 < b) : 0 < threshold b := by unfold threshold; positivity
lemma threshold_small (hb : 2 ≤ b) : threshold b * b^2 < 1 := by
  have h : 0 < b := by linarith
  have he : 2 < b^18 := lt_of_lt_of_le (by norm_num : (2:ℝ) < 2^18)
    (pow_le_pow_left₀ (by norm_num) hb _)
  unfold threshold
  field_simp
  exact he
lemma threshold_le_one (hb : 2 ≤ b) : threshold b ≤ 1 :=
  (le_mul_of_one_le_right (threshold_pos (by linarith : 0 < b)).le
    (one_le_pow₀ (by linarith : 1 ≤ b))).trans (threshold_small hb).le

lemma initial_radius {y u : R3} (hb : 2 ≤ b) (hr : 0 < ‖y‖)
    (h0 : Pair.InitialBound b y u) : threshold b < ‖y‖ := by
  have hi := (Pair.initial_parts h0).2.2
  have h := mul_le_mul_of_nonneg_left hi (threshold_pos (by linarith : 0 < b)).le
  have hl := h.trans_lt (threshold_small hb)
  rwa [← div_eq_mul_inv,div_lt_one hr] at hl

def select {n : ℕ} (i j : Fin n) (x : State n) : Two := ![x i,x j]
lemma select_zero (i j : Fin n) (x : State n) : select i j x 0 = x i := rfl
lemma select_one (i j : Fin n) (x : State n) : select i j x 1 = x j := rfl

lemma norm_scale (hs : 0 < S) (p : R3) : ‖S⁻¹ • p‖ = ‖p‖ / S := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ S⁻¹),inv_mul_eq_div]

theorem initial_bound (hn : 0 < n) (hb : Pair.scale n * b < 1)
    {i j : Fin n} {x : State n} (h : binary b x i j) :
    Pair.InitialBound b (relX (Pair.scale n) (select i j x)) (relU (Pair.scale n) (select i j x)) := by
  have hs := Pair.scale_pos hn
  have he := Pair.q_eq hb (show Pair.q n (diff x i j) (relV x i j) ≤ Pair.scale n*b from h)
  have hi := he.ge.trans (show Pair.q n (diff x i j) (relV x i j) ≤ Pair.scale n*b from h)
  have hrad (r : ℝ) : Real.sqrt (((n:ℝ)*r)⁻¹) =
      Pair.scale n * Real.sqrt ((r / Pair.scale n)⁻¹) := by
    rw [← Real.sqrt_sq hs.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
    congr 1
    rw [mul_inv_rev,← Pair.scale_cube n,inv_div]
    ring
  unfold Pair.InitialBound relX relU
  rw [norm_scale hs,norm_scale hs,select_zero,select_one]
  rw [hrad] at hi
  change ‖diff x i j‖/Pair.scale n + ‖relV x i j‖/Pair.scale n +
    Real.sqrt ((‖diff x i j‖/Pair.scale n)⁻¹) ≤ b
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [mul_add,mul_add,mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne']
  exact hi

lemma centre_initial {z : Two} (h0 : ‖z 0‖ ≤ M) (h1 : ‖z 1‖ ≤ M) : ‖centre z‖ ≤ M := by
  rw [centre_eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith [norm_add_le (z 0) (z 1)]

def centreBound (B : NewtonBackground) (M : ℝ) := 2*M + B.Emax
lemma centreBound_pos (B : NewtonBackground) (h : 0 < M) : 0 < centreBound B M :=
  add_pos_of_pos_of_nonneg (by positivity) B.hEmax

namespace Setup
variable (D : Setup) {x : Two} {t : ℝ}

lemma centre_speed (hm : ‖centre x‖ ≤ M) (ht : t ∈ Icc 0 D.B.T) :
    ‖D.a x t‖ ≤ M + D.B.Emax := by
  have ha : ‖D.a x 0‖ ≤ M := by rw [a,D.initial]; exact (norm_snd_le (centre x)).trans hm
  have h := Pair.displacement (v:=D.J x) (fun t => D.da x (t:=t)) le_rfl ht.2 ht.1
    (fun _ hv => D.mean_bound x (Icc_subset_Icc_right ht.2 hv))
  rw [sub_zero,norm_sub_rev] at h
  exact (norm_le_norm_add_norm_sub (D.a x 0) (D.a x t)).trans
    (add_le_add ha (h.trans (mul_le_of_le_one_right D.B.hEmax (ht.2.trans D.B.hT_le_one))))

theorem centre_bound (hm : ‖centre x‖ ≤ M) (ht : t ∈ Icc 0 D.B.T) :
    ‖centre (D.trace x t)‖ ≤ centreBound D.B M := by
  have hc : ‖D.c x 0‖ ≤ M := by rw [c,D.initial]; exact (norm_fst_le (centre x)).trans hm
  have hd := Pair.displacement (v:=D.a x) (fun t => D.dc x (t:=t)) le_rfl ht.2 ht.1
    (fun _ hv => D.centre_speed hm (Icc_subset_Icc_right ht.2 hv))
  have hM := (norm_nonneg _).trans hm
  rw [sub_zero,norm_sub_rev] at hd
  have h := hd.trans (mul_le_of_le_one_right (add_nonneg hM D.B.hEmax)
    (ht.2.trans D.B.hT_le_one))
  change max ‖D.c x t‖ ‖D.a x t‖ ≤ 2*M + D.B.Emax
  exact max_le (by linarith [norm_le_norm_add_norm_sub (D.c x 0) (D.c x t)])
    (by linarith [D.centre_speed hm ht])

def input (b M : ℝ) (x : Two) : Prop := ‖centre x‖ ≤ M ∧ 0 < ‖D.y x 0‖ ∧
  Pair.InitialBound b (D.y x 0) (D.u x 0)

theorem input_of_sample (hn : 0 < n) (hs : D.S = Pair.scale n) (hb : Pair.scale n * b < 1)
    {i j : Fin n} {z : State n} (h : binary b z i j) (hij : (z i).1 ≠ (z j).1)
    (hi : ‖z i‖ ≤ M) (hj : ‖z j‖ ≤ M) :
    D.input b M (select i j z) := by
  refine ⟨centre_initial (z:=select i j z) hi hj,?_,?_⟩
  · rw [y,D.initial,relX,norm_scale D.hs,select_zero,select_one]
    exact div_pos (norm_sub_pos_iff.mpr hij) D.hs
  · rw [y,u,D.initial,hs]
    exact initial_bound hn hb h

end Setup
end
end NewtonI.Binary
