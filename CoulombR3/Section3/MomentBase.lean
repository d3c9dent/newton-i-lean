import CoulombR3.Section3.PinsInstalled
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


def cubic (e : LocalEdge P) (t : ℝ) := (P.N * radius e t ^ 3)⁻¹
def first (e : LocalEdge P) (E : Set ℝ) (x : ℝ) :=
  ∫ t in E, |t-x| * cubic e t
def amount (e : LocalEdge P) (E : Set ℝ) := ∫ t in E, cubic e t
def sec (e : LocalEdge P) (f : LocalEdge Q) (t : ℝ) :=
  secantKernel 2 n (radius e t) (radius f t)
def both (e : LocalEdge P) (f : LocalEdge Q) (E : Set ℝ) (x : ℝ) :=
  ∫ t in E, |t-x| * sec e f t
def charge (e : LocalEdge P) (f : LocalEdge Q) (E : Set ℝ) :=
  ∫ t in E, sec e f t

variable {D E : Set ℝ} {x y : ℝ}

lemma cubic_nonneg (h : P.t₀ = 0) {t : ℝ} (ht : t ∈ Icc 0 P.t₁) :
    0 ≤ cubic e t :=
  inv_nonneg.mpr (mul_nonneg P.hN.le (pow_nonneg ((regular e h le_rfl).pos _ ht).le _))

lemma cubic_cont (e : LocalEdge P) (h : P.t₀ = 0) :
    ContinuousOn (cubic e) (Icc 0 P.t₁) := by
  have r := regular e h le_rfl
  exact (continuousOn_const.mul (r.cont.pow 3)).inv₀ fun t ht =>
    (mul_pos P.hN (pow_pos (r.pos t ht) 3)).ne'

lemma cubic_int (e : LocalEdge P) (h : P.t₀ = 0) (sub : E ⊆ Icc 0 P.t₁) :
    IntegrableOn (cubic e) E :=
  ((cubic_cont e h).integrableOn_compact isCompact_Icc).mono_set sub

lemma first_int (e : LocalEdge P) (h : P.t₀ = 0) (sub : E ⊆ Icc 0 P.t₁) (x : ℝ) :
    IntegrableOn (fun t => |t-x| * cubic e t) E :=
  ((((continuousOn_id.sub continuousOn_const).abs).mul
    (cubic_cont e h)).integrableOn_compact isCompact_Icc).mono_set sub

lemma first_mono (h : P.t₀ = 0) (sub : D ⊆ E) (sup : E ⊆ Icc 0 P.t₁) :
    first e D x ≤ first e E x := by
  apply setIntegral_mono_set (first_int e h sup _) _ (Eventually.of_forall sub)
  exact ae_restrict_of_ae_restrict_of_subset sup ((ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall (fun _ ht => mul_nonneg (abs_nonneg _) (cubic_nonneg h ht))))

lemma amount_mono (h : P.t₀ = 0) (sub : D ⊆ E) (sup : E ⊆ Icc 0 P.t₁) :
    amount e D ≤ amount e E := by
  apply setIntegral_mono_set (cubic_int e h sup) _ (Eventually.of_forall sub)
  exact ae_restrict_of_ae_restrict_of_subset sup ((ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall (fun _ ht => cubic_nonneg h ht)))

lemma first_shift (e : LocalEdge P) (h : P.t₀ = 0) (me : MeasurableSet E) (s : E ⊆ Icc 0 P.t₁)
    (x y : ℝ) :
    first e E x ≤ first e E y + |x-y| *amount e E := by
  unfold first amount
  rw [← integral_const_mul,← integral_add (first_int e h s y) ((cubic_int e h s).const_mul _)]
  apply setIntegral_mono_on (first_int e h s x)
    ((first_int e h s y).add ((cubic_int e h s).const_mul _)) me
  intro t ht
  rw [Pi.add_apply,← add_mul,abs_sub_comm x y]
  exact mul_le_mul_of_nonneg_right (abs_sub_le t y x) (cubic_nonneg h (s ht))

lemma first_bound (e : LocalEdge P) (h : P.t₀ = 0) (me : MeasurableSet E) (s : E ⊆ Icc 0 P.t₁)
    {b : ℝ} (bd : ∀ t ∈ E, |t-x| ≤ b) : first e E x ≤ b*amount e E := by
  unfold first amount
  rw [← integral_const_mul]
  exact setIntegral_mono_on (first_int e h s x) ((cubic_int e h s).const_mul b) me
    fun t ht => mul_le_mul_of_nonneg_right (bd t ht) (cubic_nonneg h (s ht))

lemma amgm {N r q : ℝ} (hn : 0 < N) (hr : 0 < r) (hq : 0 < q) :
    secantKernel 2 N r q ≤ 2 * ((N*r^3)⁻¹+(N*q^3)⁻¹) := by
  unfold secantKernel
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (r-q)) (add_pos hr hq).le]

structure Copies (P Q : GroupSystem n) : Prop where
  h : P.t₀ = 0
  h' : Q.t₀ = 0
  np : P.N = n
  nq : Q.N = n

abbrev common (P Q : GroupSystem n) := Icc (0:ℝ) (min P.t₁ Q.t₁)
lemma left : common P Q ⊆ Icc 0 P.t₁ := Icc_subset_Icc_right (min_le_left ..)
lemma right : common P Q ⊆ Icc 0 Q.t₁ := Icc_subset_Icc_right (min_le_right ..)

namespace Copies
variable (c : Copies P Q)
include c
lemma nn : 0 < (n:ℝ) := c.np ▸ P.hN

lemma cont (e : LocalEdge P) (f : LocalEdge Q) :
    ContinuousOn (sec e f) (common P Q) :=
  Repeat.continuous c.nn (regular e c.h (min_le_left ..)) (regular f c.h' (min_le_right ..)) _

lemma bound (e : LocalEdge P) (f : LocalEdge Q) {t : ℝ} (ht : t ∈ common P Q) :
    sec e f t ≤ 2 * (cubic e t + cubic f t) := by
  unfold sec cubic
  rw [c.np,c.nq]
  exact amgm c.nn ((regular e c.h le_rfl).pos _ (left ht))
    ((regular f c.h' le_rfl).pos _ (right ht))

lemma charge_le (e : LocalEdge P) (f : LocalEdge Q) (me : MeasurableSet E) (s : E ⊆ common P Q) :
    charge e f E ≤ 2 * (amount e E + amount f E) := by
  have l := cubic_int e c.h (s.trans left)
  have r := cubic_int f c.h' (s.trans right)
  unfold amount charge
  rw [← integral_add l r,← integral_const_mul]
  exact setIntegral_mono_on (((c.cont e f).integrableOn_compact isCompact_Icc).mono_set s)
    ((l.add r).const_mul _) me (fun _ h => c.bound _ _ (s h))

lemma both_le (e : LocalEdge P) (f : LocalEdge Q) (me : MeasurableSet E) (s : E ⊆ common P Q)
    (x : ℝ) : both e f E x ≤ 2 * (first e E x + first f E x) := by
  have l := first_int e c.h (s.trans left) x
  have r := first_int f c.h' (s.trans right) x
  have cont : ContinuousOn (fun t => |t-x| * sec e f t) (common P Q) :=
    (continuousOn_id.sub continuousOn_const).abs.mul (c.cont e f)
  unfold first both
  rw [← integral_add l r,← integral_const_mul]
  apply setIntegral_mono_on ((cont.integrableOn_compact isCompact_Icc).mono_set s)
    ((l.add r).const_mul _) me
  intro t h
  rw [Pi.add_apply,← mul_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (c.bound _ _ (s h)) (abs_nonneg _)

end Copies

end
end CoulombR3.Section3.PinMoment
