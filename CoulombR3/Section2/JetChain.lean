import CoulombR3.Section2.PicardUpgrade
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Jet (C : ℝ) (f : X → Y) (d : X → X →L[ℝ] Y) (b : X → X →L[ℝ] X →L[ℝ] Y) : Prop where
  pos : 1 ≤ C
  df : ∀ x, HasFDerivAt f (d x) x
  dd : ∀ x, HasFDerivAt d (b x) x
  bd : ∀ x, ‖d x‖ ≤ C
  bb : ∀ x, ‖b x‖ ≤ C
  lip : ∀ x y, ‖b x-b y‖ ≤ C*‖x-y‖

variable {C M : ℝ} {f : X → Y} {d : X → X →L[ℝ] Y} {b : X → X →L[ℝ] X →L[ℝ] Y}
namespace Jet
theorem mean {u : X → Y} {v : X → X →L[ℝ] Y} (h : ∀ x, HasFDerivAt u (v x) x)
    (k : ∀ x, ‖v x‖ ≤ C) (x y : X) : ‖u x-u y‖ ≤ C*‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (h z).hasFDerivWithinAt) (fun z _ => k z) convex_univ (mem_univ y) (mem_univ x)

theorem mono (h : Jet C f d b) (e : C ≤ M) : Jet M f d b :=
  ⟨h.pos.trans e,h.df,h.dd,fun x => (h.bd x).trans e,fun x => (h.bb x).trans e,
   fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))⟩

theorem act {a : X →L[ℝ] Y} {x : X} {A B : ℝ} (ha : ‖a‖ ≤ A) (hx : ‖x‖ ≤ B) :
    ‖a x‖ ≤ A*B := (a.le_opNorm x).trans (mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem delta {a c : X →L[ℝ] Y} {x y : X} {A B D E : ℝ}
    (ha : ‖a‖ ≤ A) (hc : ‖a-c‖ ≤ B) (hx : ‖x-y‖ ≤ D) (hy : ‖y‖ ≤ E) :
    ‖a x-c y‖ ≤ A*D+B*E := by
  rw [show a x-c y = a (x-y)+(a-c) y by simp]
  exact (norm_add_le ..).trans (add_le_add (act ha hx) (act hc hy))

open ContinuousLinearMap
def chain (d : X → X →L[ℝ] Y) (b : X → X →L[ℝ] X →L[ℝ] Y)
    (f : X → Y) (e : Y → Y →L[ℝ] Z) (a : Y → Y →L[ℝ] Y →L[ℝ] Z) (x : X) :=
  (compL ℝ X Y Z (e (f x))).comp (b x) +
    ((compL ℝ X Y Z).flip (d x)).comp ((a (f x)).comp (d x))
def cost (C M : ℝ) := M*C + M*C*C + M*(C*C+C*C*C) + M*C*C
theorem cp (h : 1 ≤ C) (k : 1 ≤ M) : 1 ≤ cost C M := by
  unfold cost
  have hp : 0 < C := by linarith
  have hq : 0 < M := by linarith
  exact (((one_le_mul_of_one_le_of_one_le k h).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem compose {g : Y → Z} {e : Y → Y →L[ℝ] Z} {a : Y → Y →L[ℝ] Y →L[ℝ] Z}
    (h : Jet C f d b) (k : Jet M g e a) :
    Jet (cost C M) (g ∘ f) (fun x => (e (f x)).comp (d x)) (chain d b f e a) := by
  have hc := zero_lt_one.trans_le h.pos
  have hm := zero_lt_one.trans_le k.pos
  have hp := cp h.pos k.pos
  have hn := zero_le_one.trans hp
  refine ⟨hp,fun x => (k.df _).comp x (h.df x),fun x =>
    ((k.dd _).comp x (h.df x)).clm_comp (h.dd x),?_,?_,?_⟩
  · intro x
    refine ((e _).opNorm_comp_le _).trans ((mul_le_mul (k.bd _) (h.bd x) (norm_nonneg _) hm.le).trans ?_)
    unfold cost
    exact ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · intro x
    apply opNorm_le_of_unit_norm hn
    intro u hu
    apply opNorm_le_of_unit_norm hn
    intro v hv
    change ‖e (f x) (b x u v)+a (f x) (d x u) (d x v)‖ ≤ _
    refine (norm_add_le ..).trans ((add_le_add
      (act (k.bd _) (act (act (h.bb x) hu.le) hv.le))
      (act (act (k.bb _) (act (h.bd x) hu.le)) (act (h.bd x) hv.le))).trans ?_)
    unfold cost
    ring_nf
    nlinarith [mul_nonneg hm.le (pow_nonneg hc.le 2),mul_nonneg hm.le (pow_nonneg hc.le 3)]
  · intro x y
    have nn := mul_nonneg hn (norm_nonneg (x-y))
    apply opNorm_le_of_unit_norm nn
    intro u hu
    apply opNorm_le_of_unit_norm nn
    intro v hv
    have dl (w : X) (hw : ‖w‖ = 1) : ‖d x w-d y w‖ ≤ C*‖x-y‖*1 :=
      act (mean h.dd h.bb x y) hw.le
    have bl : ‖b x u v-b y u v‖ ≤ C*‖x-y‖*1*1 := act (act (h.lip x y) hu.le) hv.le
    have fl := mean h.df h.bd x y
    have el := (mean k.dd k.bb (f x) (f y)).trans (mul_le_mul_of_nonneg_left fl hm.le)
    have al := (k.lip (f x) (f y)).trans (mul_le_mul_of_nonneg_left fl hm.le)
    change ‖(e (f x) (b x u v)+a (f x) (d x u) (d x v))-
      (e (f y) (b y u v)+a (f y) (d y u) (d y v))‖ ≤ _
    rw [add_sub_add_comm]
    refine (norm_add_le ..).trans ((add_le_add
      (delta (k.bd _) el bl (act (act (h.bb y) hu.le) hv.le))
      (delta (act (k.bb _) (act (h.bd x) hu.le))
        (delta (k.bb _) al (dl u hu) (act (h.bd y) hu.le)) (dl v hv) (act (h.bd y) hv.le))).trans_eq ?_)
    unfold cost
    ring
end Jet
end
end CoulombR3.Section2.Background.Picard
