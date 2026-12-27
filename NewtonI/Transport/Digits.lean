import NewtonI.Concentration.Histogram

/-! Dyadic codes of a phase point in the six-dimensional support cube.
The endpoints of the cube are included. -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 700000

abbrev Coord := Bool × Fin 3
abbrev Code (k : ℕ) := Fin k → Coord → Bool

def w (k : ℕ) := ((4:ℝ)^k)⁻¹
lemma w_pos (k) : 0 < w k := by unfold w; positivity
lemma w_step (k) : w (k+1) = w k / 4 := by unfold w; rw [pow_succ,mul_inv,div_eq_mul_inv]
lemma w_mono : Antitone w := antitone_nat_of_succ_le (by
  intro k; rw [w_step]; linarith [w_pos k])
lemma w_le (k : ℕ) : w k ≤ 1 := by simpa [w] using w_mono (Nat.zero_le k)
lemma w_scale (k : ℕ) : w k * ((2:ℝ)^k)^2 = 1 := by
  rw [w,← pow_mul,mul_comm k 2,pow_mul]
  norm_num

lemma size (k : ℕ) : Fintype.card (Code k) = 64^k := by
  simp only [Code,Coord,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  norm_num

variable {R x y : ℝ} {z t : PhasePoint} {k : ℕ}
def spin (x : ℝ) : Bool := if x < 0 then false else true
def residual (R : ℝ) : ℕ → ℝ → ℝ
  | 0,x => x
  | k+1,x => 2 * residual R k x - (if spin (residual R k x) then R else -R)
def digit (R : ℝ) (k : ℕ) (x : ℝ) := spin (residual R k x)

lemma spin_meas : Measurable spin :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
lemma residual_meas (R : ℝ) (k : ℕ) : Measurable (residual R k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    have hs : MeasurableSet {x | spin (residual R k x) = true} :=
      (spin_meas.comp ih) (measurableSet_singleton true)
    exact (measurable_const.mul ih).sub (Measurable.ite hs measurable_const measurable_const)

lemma residual_le (hx : |x| ≤ R) (k : ℕ) : |residual R k x| ≤ R := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    have h := abs_le.mp ih
    rw [residual,spin]
    split <;> simp <;> apply abs_le.mpr <;> constructor <;> linarith

lemma same_bits (he : ∀ j < k, digit R j x = digit R j y) :
    residual R k x - residual R k y = (2:ℝ)^k * (x-y) := by
  induction k with
  | zero => simp [residual]
  | succ k ih =>
    have hh := ih (fun j hj => he j (by omega))
    have hs : spin (residual R k x) = spin (residual R k y) := he k (by omega)
    rw [residual,residual,hs,sub_sub_sub_cancel_right,← mul_sub,hh,pow_succ]; ring

lemma digit_gap (hx : |x| ≤ R) (hy : |y| ≤ R) (he : ∀ j < k, digit R j x = digit R j y) :
    |x-y|^2 ≤ (2*R)^2*w k := by
  have h := (abs_sub (residual R k x) (residual R k y)).trans
    (add_le_add (residual_le hx k) (residual_le hy k))
  rw [same_bits he,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k),← two_mul] at h
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^k)^2)
  rw [mul_assoc ((2*R)^2),w_scale,mul_one,mul_comm]
  exact hh

def coord (z : PhasePoint) (i : Coord) : ℝ := if i.1 then z.1 i.2 else z.2 i.2
def bits (R : ℝ) (z : PhasePoint) (j : ℕ) (i : Coord) := digit R j (coord z i)
def code (R : ℝ) (k : ℕ) (z : PhasePoint) : Code k := fun j => bits R z j

lemma coord_cont (i : Coord) : Continuous (fun z => coord z i) := by
  unfold coord
  split
  · exact (PiLp.continuous_apply _ _ _).comp continuous_fst
  · exact (PiLp.continuous_apply _ _ _).comp continuous_snd
lemma bits_meas (R : ℝ) (j : ℕ) (i : Coord) : Measurable (fun z => bits R z j i) :=
  (spin_meas.comp (residual_meas R j)).comp (coord_cont i).measurable
lemma code_meas (R : ℝ) (k : ℕ) : Measurable (code R k) :=
  Measurable.of_eval fun j => Measurable.of_eval (bits_meas R j)

lemma cube_gap (hx : ‖z‖ ≤ R) (hy : ‖t‖ ≤ R)
    (he : ∀ j < k, bits R z j = bits R t j) : ‖z-t‖^2 ≤ 12*R^2*w k := by
  have h₁ {X Y : R3} (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R)
      (h : ∀ i : Fin 3, ∀ j < k, digit R j (X i) = digit R j (Y i)) :
      ‖X-Y‖^2 ≤ 12*R^2*w k := by
    rw [EuclideanSpace.norm_sq_eq]
    have hh (i : Fin 3) : ‖(X-Y) i‖^2 ≤ (2*R)^2*w k :=
      digit_gap ((PiLp.norm_apply_le X i).trans hX) ((PiLp.norm_apply_le Y i).trans hY) (h i)
    apply (Finset.sum_le_sum (fun i _ => hh i)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have h₂ := h₁ ((norm_fst_le z).trans hx) ((norm_fst_le t).trans hy)
    (fun i j hj => congrFun (he j hj) (true,i))
  have h₃ := h₁ ((norm_snd_le z).trans hx) ((norm_snd_le t).trans hy)
    (fun i j hj => congrFun (he j hj) (false,i))
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  rcases max_choice ‖z.1-t.1‖ ‖z.2-t.2‖ with h|h
  · rw [h]; exact h₂
  · rw [h]; exact h₃

end
end NewtonI.Transport
