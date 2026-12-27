import NewtonI.Transport.Digits

/-! The max metric of the weighted digit array controls squared
distance on the support. Two auxiliary slots retain a label and the
original phase. Their cost is of the order of the finest weight. -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 750000
abbrev Space (J : ℕ) := (Fin J → Coord → ℝ) × ℝ × PhasePoint
variable {J k : ℕ} {R a b : ℝ} {x y : PhasePoint}

def draw (J : ℕ) (c : Code k) : Space J :=
  (fun j i => if h : j.val < k then if c ⟨j,h⟩ i then w j else 0 else 0,0,0)
def front (R : ℝ) (J k : ℕ) (x : PhasePoint) := draw J (code R k x)
def inject (R : ℝ) (J : ℕ) (a : ℝ) (x : PhasePoint) : Space J :=
  ((front R J J x).1,a,w J • x)
def read (u : Space J) := (w J)⁻¹ • u.2.2

lemma front_meas (R : ℝ) (J k : ℕ) : Measurable (front R J k) :=
  (measurable_of_countable (draw J (k:=k))).comp (code_meas R k)
lemma inject_meas (R : ℝ) (J : ℕ) (a : ℝ) : Measurable (inject R J a) :=
  (front_meas R J J).fst.prodMk (measurable_const.prodMk (show Continuous (fun x : PhasePoint => w J • x) by fun_prop).measurable)
lemma read_meas (J : ℕ) : Measurable (read (J:=J)) :=
  (show Continuous (read (J:=J)) by unfold read; fun_prop).measurable
lemma read_inject : read (inject R J a x) = x := inv_smul_smul₀ (w_pos J).ne' _

lemma digit_at (j : Fin J) (i : Coord) : (front R J k x).1 j i =
    if (j:ℕ) < k then if bits R x j i then w j else 0 else 0 := by
  unfold front draw
  by_cases h : j.val < k
  · simp only [h, dite_true,ite_true]; rfl
  · simp only [h,dite_false,ite_false]

lemma front_zero (R : ℝ) (J : ℕ) (x : PhasePoint) : front R J 0 x = 0 := by
  ext j i <;> simp [front,draw]

lemma draw_bound (c : Code k) : ‖draw J c‖ ≤ 1 := by
  rw [Prod.norm_def]
  apply max_le _ (by simp [draw])
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simp only [draw]
  split_ifs <;> simp [Real.norm_eq_abs,abs_of_pos (w_pos _),w_le]

def restrictCode (c : Code (k+1)) : Code k := fun j => c j.castSucc

lemma draw_step (c : Code (k+1)) : dist (draw J c) (draw J (restrictCode c)) ≤ w k := by
  rw [Prod.dist_eq]
  refine max_le ?_ (by simpa [draw] using (w_pos k).le)
  apply (dist_pi_le_iff (w_pos k).le).mpr
  intro j
  apply (dist_pi_le_iff (w_pos k).le).mpr
  intro i
  simp only [draw,restrictCode]
  by_cases hj : j.val < k
  · simp [hj,show j.val < k+1 by omega,Fin.castSucc_mk]
    exact (dist_self _).le.trans (w_pos k).le
  by_cases he : j.val = k
  · simp only [he,lt_self_iff_false,dite_false,Nat.lt_succ_self,dite_true]
    split_ifs <;> simp [abs_of_pos (w_pos k),(w_pos k).le]
  simp [hj,show ¬ j.val < k+1 by omega,(w_pos k).le]

lemma residue (hR : 1 ≤ R) (ha : |a| ≤ w J) (hx : ‖x‖ ≤ R) :
    dist (inject R J a x) (front R J J x) ≤ w J*R := by
  have hw := w_pos J
  have hr : 0 ≤ R := by linarith
  change dist ((front R J J x).1,a,w J • x) ((front R J J x).1,(0:ℝ),(0:PhasePoint)) ≤ _
  rw [Prod.dist_eq,dist_self,Prod.dist_eq,dist_zero_right,dist_zero_right,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hw]
  exact max_le (by positivity) (max_le (ha.trans (le_mul_of_one_le_right hw.le hR))
    (mul_le_mul_of_nonneg_left hx hw.le))

lemma digit_dist {j : ℕ} (hj : j < J) (hne : bits R x j ≠ bits R y j) :
    w j ≤ dist (inject R J a x) (inject R J b y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rw [Prod.dist_eq]
  refine le_trans ?_ (le_max_left _ _)
  let l : Fin J := ⟨j,hj⟩
  change w j ≤ dist (front R J J x).1 (front R J J y).1
  apply le_trans _ (dist_le_pi_dist _ _ l)
  apply le_trans _ (dist_le_pi_dist _ _ i)
  rw [digit_at,digit_at,ite_eq_left hj,ite_eq_left hj]
  change w j ≤ dist (if bits R x j i then w j else 0) (if bits R y j i then w j else 0)
  cases hx : bits R x j i <;> cases hy : bits R y j i <;>
    simp_all [Real.dist_eq,abs_of_pos (w_pos j)]

theorem lift_gap (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (J : ℕ) (a b : ℝ) :
    ‖x-y‖^2 ≤ 12*R^2*(dist (inject R J a x) (inject R J b y)+w J) := by
  by_cases h : ∃ j, j < J ∧ bits R x j ≠ bits R y j
  · have hh (j) (hj : j < Nat.find h) : bits R x j = bits R y j :=
      Classical.byContradiction fun he => Nat.find_min h hj ⟨hj.trans (Nat.find_spec h).1,he⟩
    apply (cube_gap hx hy hh).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (digit_dist (Nat.find_spec h).1 (Nat.find_spec h).2).trans
      (le_add_of_nonneg_right (w_pos J).le)
  push Not at h
  exact (cube_gap hx hy h).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left dist_nonneg) (by positivity))

end
end NewtonI.Transport
