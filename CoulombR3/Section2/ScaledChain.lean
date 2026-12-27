import CoulombR3.Section2.JetExistence
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

structure Bound (D : ℝ) (C : ℝ) (f : X → Y) (d : X → X →L[ℝ] Y) (b : X → X →L[ℝ] X →L[ℝ] Y) : Prop where
  scale : 1 ≤ D
  pos : 1 ≤ C
  df : ∀ x, HasFDerivAt f (d x) x
  dd : ∀ x, HasFDerivAt d (b x) x
  bd : ∀ x, ‖d x‖ ≤ C
  bb : ∀ x, ‖b x‖ ≤ C*D
  lip : ∀ x y, ‖b x-b y‖ ≤ C*D^2*‖x-y‖


variable {f : X → Y} {d : X → X →L[ℝ] Y} {b : X → X →L[ℝ] X →L[ℝ] Y}

theorem Bound.mono (h : Bound D C f d b) (e : C ≤ M) : Bound D M f d b :=
  ⟨h.scale,h.pos.trans e,h.df,h.dd,fun x => (h.bd x).trans e,
   fun x => (h.bb x).trans (mul_le_mul_of_nonneg_right e (zero_le_one.trans h.scale)),
   fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right e (sq_nonneg D)) (norm_nonneg _))⟩

theorem Bound.full (h : Bound D C f d b) : Jet (C*D^2) f d b := by
  have hc := zero_le_one.trans h.pos
  have hd := h.scale
  have e : C ≤ C*D := le_mul_of_one_le_right hc hd
  have k : C*D ≤ C*D^2 := mul_le_mul_of_nonneg_left (by nlinarith) hc
  exact ⟨h.pos.trans (e.trans k),h.df,h.dd,fun x => (h.bd x).trans (e.trans k),
    fun x => (h.bb x).trans k,h.lip⟩

def Reg (D C : ℝ) (f : X → Y) := Bound D C f (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f))
theorem reg (h : Bound D C f d b) : Reg D C f := by
  unfold Reg
  rw [show fderiv ℝ f = d from funext fun x => (h.df x).fderiv,
    show fderiv ℝ d = b from funext fun x => (h.dd x).fderiv]
  exact h

open ContinuousLinearMap
theorem compose {g : Y → Z} {e : Y → Y →L[ℝ] Z} {a : Y → Y →L[ℝ] Y →L[ℝ] Z}
    (h : Bound D C f d b) (k : Bound D M g e a) :
    Bound D (cost C M) (g ∘ f) (fun x => (e (f x)).comp (d x)) (chain d b f e a) := by
  have hc := zero_lt_one.trans_le h.pos
  have hm := zero_lt_one.trans_le k.pos
  have hp := cp h.pos k.pos
  have hn := zero_le_one.trans hp
  have hd := zero_lt_one.trans_le h.scale
  refine ⟨h.scale,hp,fun x => (k.df _).comp x (h.df x),fun x =>
    ((k.dd _).comp x (h.df x)).clm_comp (h.dd x),?_,?_,?_⟩
  · intro x
    refine ((e _).opNorm_comp_le _).trans ((mul_le_mul (k.bd _) (h.bd x) (norm_nonneg _) hm.le).trans ?_)
    unfold cost
    exact ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · intro x
    apply opNorm_le_of_unit_norm (mul_nonneg hn hd.le)
    intro u hu
    apply opNorm_le_of_unit_norm (mul_nonneg hn hd.le)
    intro v hv
    change ‖e (f x) (b x u v)+a (f x) (d x u) (d x v)‖ ≤ _
    refine (norm_add_le ..).trans ((add_le_add
      (act (k.bd _) (act (act (h.bb x) hu.le) hv.le))
      (act (act (k.bb _) (act (h.bd x) hu.le)) (act (h.bd x) hv.le))).trans ?_)
    have hle : M*C+M*C*C ≤ cost C M := by
      unfold cost
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hle hd.le)
  · intro x y
    have nn := mul_nonneg (mul_nonneg hn (sq_nonneg D)) (norm_nonneg (x-y))
    apply opNorm_le_of_unit_norm nn
    intro u hu
    apply opNorm_le_of_unit_norm nn
    intro v hv
    have dl (w : X) (hw : ‖w‖ = 1) : ‖d x w-d y w‖ ≤ C*D*‖x-y‖*1 :=
      act (mean h.dd h.bb x y) hw.le
    have bl : ‖b x u v-b y u v‖ ≤ C*D^2*‖x-y‖*1*1 := act (act (h.lip x y) hu.le) hv.le
    have fl := mean h.df h.bd x y
    have el := (mean k.dd k.bb (f x) (f y)).trans (mul_le_mul_of_nonneg_left fl (mul_nonneg hm.le hd.le))
    have al := (k.lip (f x) (f y)).trans (mul_le_mul_of_nonneg_left fl (mul_nonneg hm.le (sq_nonneg D)))
    change ‖(e (f x) (b x u v)+a (f x) (d x u) (d x v))-
      (e (f y) (b y u v)+a (f y) (d y u) (d y v))‖ ≤ _
    rw [add_sub_add_comm]
    refine (norm_add_le ..).trans ((add_le_add
      (delta (k.bd _) el bl (act (act (h.bb y) hu.le) hv.le))
      (delta (act (k.bb _) (act (h.bd x) hu.le))
        (delta (k.bb _) al (dl u hu) (act (h.bd y) hu.le)) (dl v hv) (act (h.bd y) hv.le))).trans_eq ?_)
    unfold cost
    ring

end Scaled
end
end CoulombR3.Section2.Background.Picard
