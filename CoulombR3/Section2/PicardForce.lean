import CoulombR3.Section2.CoulombClassical
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

structure Box (R L T : ℝ) (f : ℝ → PhasePoint → ℝ) : Prop extends CompactJet R L T f where
  lip : ∀ t ∈ Icc 0 T, ∀ z w, ‖f t z - f t w‖ ≤ L * ‖z-w‖

variable {R L T : ℝ} {f g : ℝ → PhasePoint → ℝ}
def mass (R : ℝ) := |(∫ z, nearK R z) + ∫ z, farK R z| + 1
theorem mp (R : ℝ) : 0 < mass R := by unfold mass; positivity

theorem estimate {x y : R3} (h : Box R L T f) (k : Box R L T g)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hxy : dist y x ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ z, ‖f t (flipAt x z) - g t (flipAt y z)‖ ≤ b) :
    ‖selfField f t x - selfField g t y‖ ≤ mass R * b := by
  rw [selfField_eq,selfField_eq,convK,convK,← integral_sub (h.toCompactJet.int scalarK ht x)
    (k.toCompactJet.int scalarK ht y)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((h.toCompactJet.int scalarK ht x).sub (k.toCompactJet.int scalarK ht y)).norm
    (major_int R b x) ?_).trans ?_)
  · intro z
    change ‖f t (flipAt x z) • coulombK z.1 - g t (flipAt y z) • coulombK z.1‖ ≤ _
    rw [← sub_smul,norm_smul]
    have hd := mul_le_mul_of_nonneg_right (he z) (norm_nonneg (coulombK z.1))
    by_cases hf : f t (flipAt x z) = 0
    · refine major_dom hb hxy z hd ?_
      intro hn
      exact k.supp t ht _ (fun hg => by simp [hf,hg] at hn)
    exact major_dom hb (by simp : dist x x ≤ 1) z hd (fun _ => h.supp t ht _ hf)
  · rw [major_eq,mul_comm b]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hb

theorem force_diff (h : Box R L T f) (k : Box R L T g) {t : ℝ} (ht : t ∈ Icc 0 T)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ z, ‖f t z - g t z‖ ≤ b) (x : R3) :
    ‖selfField f t x - selfField g t x‖ ≤ mass R * b :=
  estimate h k ht (by simp) hb (fun _ => he _)

namespace Box
variable (h : Box R L T f)
include h
theorem field {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) : ‖selfField f t x‖ ≤ mass R * L := by
  have z : Box R L T (fun _ _ => 0) :=
    ⟨⟨h.pos,continuousOn_const,fun _ _ _ => by simpa using h.pos,fun _ _ _ hn => (hn rfl).elim⟩,
      fun _ _ x y => by simpa using mul_nonneg h.pos (norm_nonneg (x-y))⟩
  simpa [selfField] using force_diff h z ht h.pos (fun w => by simpa using h.bd t ht w) x

theorem spatial {t : ℝ} (ht : t ∈ Icc 0 T) (x y : R3) :
    ‖selfField f t x - selfField f t y‖ ≤ (2*mass R*L) * ‖x-y‖ := by
  have hp := mp R
  have hl := h.pos
  by_cases hd : dist y x ≤ 1
  · refine (estimate h h ht hd (mul_nonneg hl (norm_nonneg (x-y))) ?_).trans (by
      nlinarith [mul_nonneg (mul_nonneg hp.le hl) (norm_nonneg (x-y))])
    intro z
    refine (h.lip t ht _ _).trans_eq ?_
    change L * ‖((x-z.1,z.2) : PhasePoint) - (y-z.1,z.2)‖ = _
    simp [Prod.norm_def,sub_sub_sub_cancel_right]
  have hh : 1 ≤ ‖x-y‖ := by rw [← dist_eq_norm,dist_comm]; exact le_of_not_ge hd
  exact (norm_sub_le ..).trans ((add_le_add (h.field ht x) (h.field ht y)).trans
    ((by ring : mass R*L+mass R*L = 2*mass R*L).le.trans (le_mul_of_one_le_right (by positivity) hh)))

def vector (f : ℝ → PhasePoint → ℝ) (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (z.2,selfField f t z.1)
def K (R L : ℝ) := max 1 (2*mass R*L)
omit h in
theorem kp (R L : ℝ) : 0 < K R L := zero_lt_one.trans_le (le_max_left ..)
theorem vlip (t : ℝ) (ht : t ∈ Icc 0 T) (x y : PhasePoint) :
    ‖vector f t x - vector f t y‖ ≤ K R L * ‖x-y‖ :=
  max_le ((show ‖x.2-y.2‖ ≤ ‖x-y‖ from le_max_right ..).trans
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)))
    ((h.spatial ht x.1 y.1).trans (mul_le_mul (le_max_right ..) (le_max_left ..)
      (norm_nonneg _) (kp R L).le))
theorem vc (z : ℝ → PhasePoint) (hz : ContinuousOn z (Icc 0 T)) :
    ContinuousOn (fun t => vector f t (z t)) (Icc 0 T) := by
  unfold vector
  rw [selfField_eq]
  have c := (h.toCompactJet.joint scalarK).comp
    ((continuousOn_id (s := Icc 0 T)).prodMk hz.fst) (fun _ ht => ⟨ht,trivial⟩)
  simp only [comp_def,uncurry, id_eq] at c
  exact hz.snd.prodMk c
theorem vi (z : ℝ → PhasePoint) (hz : ContinuousOn z (Icc 0 T)) :
    IntegrableOn (fun t => vector f t (z t)) (Icc 0 T) := (h.vc z hz).integrableOn_Icc

def flow {s : ℝ} (hs : s ∈ Icc 0 T) : RoughIntegralFlow 0 T s (vector f) :=
  RoughIntegralFlow.construct hs (kp R L).le _ h.vi h.vlip
end Box
end Picard
end
end CoulombR3.Section2.Background
