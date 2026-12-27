import NewtonI.Binary.Initial

/-! First-traverse counting in l:binaryvolume. Instead of averaging the
occupation over all times, take the last grid point before the first hit.
The number of probes has order b^30, exactly the reciprocal traversal
time R^(-3/2). No count of repeated orbits is involved. -/
open MeasureTheory Set Function Filter
open scoped Topology ENNReal
open CoulombR3.Section1
namespace NewtonI.Binary
noncomputable section
set_option maxHeartbeats 900000

def W (H : ℝ) := Real.sqrt (2*Pair.energyC H+2)
def vel (H b : ℝ) := W H * b^10
def mesh (H b : ℝ) := W H * b^30
def probes (B : NewtonBackground) (b : ℝ) := ⌊B.T * mesh B.L0 b⌋₊ + 1
def grid (B : NewtonBackground) (b : ℝ) (j : Fin (probes B b)) : ℝ :=
  (j.val:ℝ) / mesh B.L0 b

variable {b H t : ℝ}
lemma W_pos (H : ℝ) : 0 < W H := by have := Pair.energyC_pos H; unfold W; positivity
lemma vel_pos (H : ℝ) (hb : 0 < b) : 0 < vel H b := by have := W_pos H; unfold vel; positivity
lemma mesh_pos (H : ℝ) (hb : 0 < b) : 0 < mesh H b := by have := W_pos H; unfold mesh; positivity

lemma vel_sq (H : ℝ) (hb : 1 ≤ b) :
    4*(threshold b)⁻¹ + 2*(Pair.energyC H*b^2) ≤ (vel H b)^2 := by
  have hp := Pair.energyC_pos H
  have hb' : 0 < b := by linarith
  rw [threshold,inv_div,vel,W,mul_pow,Real.sq_sqrt (by positivity)]
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hb (show 2 ≤ 20 by decide)) hp.le
  linarith

lemma grid_step (H : ℝ) (hb : 0 < b) : vel H b * (1/mesh H b) ≤ threshold b := by
  have hp := W_pos H
  unfold vel mesh threshold
  field_simp
  norm_num

theorem grid_mem (B : NewtonBackground) (hb : 0 < b) (j : Fin (probes B b)) :
    grid B b j ∈ Icc 0 B.T := by
  have hm := mesh_pos B.L0 hb
  have ht := B.hT
  have hj : (j.val:ℝ) ≤ (⌊B.T*mesh B.L0 b⌋₊:ℕ) := by
    exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le,
    (div_le_iff₀ hm).mpr (hj.trans (Nat.floor_le (by positivity)))⟩

theorem probes_bound (B : NewtonBackground) (hb : 1 ≤ b) :
    (probes B b:ℝ) ≤ (W B.L0 + 1)*b^30 := by
  have hb' : 0 < b := by linarith
  have hm := mesh_pos B.L0 hb'
  have ht := B.hT
  have h := (Nat.floor_le (mul_pos ht hm).le).trans (mul_le_of_le_one_left hm.le B.hT_le_one)
  unfold probes
  push_cast
  unfold mesh at *
  linarith [one_le_pow₀ (n:=30) hb]

theorem grid_before (B : NewtonBackground) (hb : 0 < b) (ht : t ∈ Icc 0 B.T) :
    ∃ j : Fin (probes B b), grid B b j ≤ t ∧ t - grid B b j ≤ 1/mesh B.L0 b := by
  have hm := mesh_pos B.L0 hb
  let j : Fin (probes B b) := ⟨⌊t*mesh B.L0 b⌋₊,Nat.lt_succ_of_le
    (Nat.floor_mono (mul_le_mul_of_nonneg_right ht.2 hm.le))⟩
  refine ⟨j,(div_le_iff₀ hm).mpr (Nat.floor_le (mul_nonneg ht.1 hm.le)),?_⟩
  rw [sub_le_iff_le_add,grid,← add_div,le_div_iff₀ hm]
  rw [add_comm]
  exact (Nat.lt_floor_add_one _).le

namespace Setup
variable (D : Setup) {x : Two} {s M : ℝ}

theorem energy_before (hb : 2 ≤ b) (hi : D.input b M x) (hs : s ∈ Icc 0 D.B.T)
    (h : ∀ v ∈ Icc 0 s, D.R ≤ ‖D.y x v‖) (ht : t ∈ Icc 0 s) :
    |hamiltonian D.S (D.trace x t)| ≤ Pair.energyC D.B.L0 * b^2 :=
  (Pair.monitor_le.mp ((D.orbit x hs h).monitor_bound (hs.2.trans D.B.hT_le_one)
    (by linarith : 1 ≤ b) hi.2.2 ht)).2.1

theorem speed_before (hb : 2 ≤ b) (hR : D.R = threshold b) (hi : D.input b M x)
    (hs : s ∈ Icc 0 D.B.T) (h : ∀ v ∈ Icc 0 s, D.R ≤ ‖D.y x v‖)
    (ht : t ∈ Icc 0 s) : ‖D.u x t‖ ≤ vel D.B.L0 b := by
  have he : |Pair.en 1 (D.y x) (D.u x) t| ≤ Pair.energyC D.B.L0 * b^2 :=
    D.energy_before hb hi hs h ht
  apply le_of_sq_le_sq _ (vel_pos _ (by linarith : 0 < b)).le
  rw [Pair.Orbit.energy_exact 1 (D.y x) (D.u x) t]
  have hl := inv_anti₀ D.hr (h t ht)
  rw [hR] at hl
  linarith [(abs_le.mp he).2,vel_sq D.B.L0 (show 1 ≤ b by linarith)]

def hits (x : Two) : Prop := ∃ t ∈ Icc 0 D.B.T, ‖D.y x t‖ ≤ D.R

theorem detection (hb : 2 ≤ b) (hR : D.R = threshold b) (hi : D.input b M x)
    (hh : D.hits x) :
    ∃ j : Fin (probes D.B b),
      D.R ≤ ‖D.y x (grid D.B b j)‖ ∧ ‖D.y x (grid D.B b j)‖ ≤ 2*D.R ∧
      |hamiltonian D.S (D.atTime (grid D.B b j) x)| ≤ Pair.energyC D.B.L0*b^2 := by
  have hb' : 0 < b := by linarith
  obtain ⟨t,ht,hit⟩ := hh
  have h0 : D.R ≤ ‖D.y x 0‖ := hR.le.trans (initial_radius hb hi.2.1 hi.2.2).le
  obtain ⟨s,hs,he,h⟩ := Pair.first_lower ht.1
    ((D.cy x).norm.mono (Icc_subset_Icc_right ht.2)) h0 hit
  have hs' : s ∈ Icc 0 D.B.T := Icc_subset_Icc_right ht.2 hs
  obtain ⟨j,hj,hstep⟩ := grid_before D.B hb' hs'
  have ha : grid D.B b j ∈ Icc 0 s := ⟨(grid_mem D.B hb' j).1,hj⟩
  refine ⟨j,h _ ha,?_,D.energy_before hb hi hs' h ha⟩
  have hd := Pair.displacement (v:=D.u x) (fun t => D.dy x (t:=t)) ha.1 hs'.2 hj
    (fun v hv => D.speed_before hb hR hi hs' h (Icc_subset_Icc_left ha.1 hv))
  have ht' := hd.trans ((mul_le_mul_of_nonneg_left hstep (vel_pos D.B.L0 hb').le).trans
    (grid_step D.B.L0 hb' |>.trans_eq hR.symm))
  linarith [norm_le_norm_add_norm_sub (D.y x s) (D.y x (grid D.B b j))]

end Setup
end
end NewtonI.Binary
