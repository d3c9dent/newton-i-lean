import NewtonI.Cover.Mesh

/-! Families have the constants fixed before the initial pair is chosen.
Validity is precisely the deterministic input and the measurable
no-hit test used in the proof of the volume lemma. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI.Cover
open Tube Binary Pair Linear
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 8192

structure Family where
  D : Setup
  n : ℕ
  b : ℝ
  H : ℝ
  R : ℝ
  M : ℝ
  large : 2 ≤ b
  mass : 1 ≤ M
  small : D.S*b < 1
  scale : D.S = Pair.scale n
  cut : D.R = threshold b
  field : Curvature D.B H R
  short : D.B.T < 0.089
  quadratic : H*D.B.T^2 ≤ 1/64

namespace Family
variable (A : Family) {x : Two} {u : ℝ}

abbrev T := A.D.B.T
abbrev S := A.D.S
abbrev I := Icc 0 A.T
abbrev p := tubePower A.T A.H A.R A.D.B.L0
abbrev δ := thickness A.b A.p 5
lemma b1 : 1 ≤ A.b := by linarith [A.large]
lemma bp : 0 < A.b := by linarith [A.large]
lemma hundred : 100 ≤ A.p := by unfold p tubePower; omega
lemma thick_pos {b : ℝ} (h : 0 < b) (k j : ℕ) : 0 < thickness b k j := by
  rw [thickness]; exact inv_pos.mpr (pow_pos h _)
lemma δ_pos : 0 < A.δ := thick_pos A.bp A.p 5
lemma δ_le : A.δ ≤ 1 := by rw [δ,thickness]; exact inv_le_one_of_one_le₀ (one_le_pow₀ A.b1)
lemma δ_rad : A.δ ≤ radius A.b := by
  rw [δ,thickness]
  exact inv_anti₀ (pow_pos A.bp _) (pow_le_pow_right₀ A.b1 (by have := A.hundred; omega))

def valid : Set Two := {x | A.D.input A.b A.M x} ∩ (A.D.risk A.b A.M)ᶜ
lemma survives (h : x ∈ A.valid) : Survives A.D A.n A.b A.M x :=
  A.D.survives A.scale A.large A.cut h.1 h.2

lemma orbit (h : x ∈ A.valid) : Orbit A.T 1 A.H (A.D.y x) (A.D.u x) 0 (A.D.F x) := by
  have o := (A.survives h).orbit
  refine ⟨o.time,one_pos,A.field.nn,o.pos,o.dy,o.du,o.cg,o.cF,?_⟩
  intro t ht
  rw [A.D.F_eq,norm_smul,Setup.y,relX,norm_smul,mul_left_comm A.H]
  exact mul_le_mul_of_nonneg_left (Tube.field_lip A.field ht _ _) (norm_nonneg _)

def model (x : Two) (h : x ∈ A.valid) : Model :=
  ⟨A.D,A.n,A.b,A.H,A.R,A.M,x,A.large,A.small.le,A.field,
    A.survives h,A.orbit h,A.short,A.quadratic⟩

def arc (x : Two) : History := ⟨A.D.y x,A.D.u x,A.D.c x,A.D.a x,0,0⟩
lemma arc_solves (h : x ∈ A.valid) {s t : ℝ} (hs : s ∈ A.I) (ht : t ∈ A.I) :
    Solves A.D (A.arc x) s t 0 := (A.model x h).ref_solves hs ht
lemma rel_zero (x : Two) : (A.arc x).rel 0 = relative A.S x := by
  simp only [arc,History.rel,Setup.y,Setup.u,A.D.initial]; rfl
lemma cen_zero (x : Two) : (A.arc x).cen 0 = centre x := by
  simp only [arc,History.cen,Setup.c,Setup.a,A.D.initial]; rfl
lemma rel_bound (h : x ∈ A.valid) : ‖(A.arc x).rel 0‖ ≤ A.b := by
  obtain ⟨h₁,h₂,_⟩ := Pair.initial_parts h.1.2.2
  exact max_le h₁ h₂
lemma cen_bound (h : x ∈ A.valid) : ‖(A.arc x).cen 0‖ ≤ A.M := by
  rw [A.cen_zero]; exact h.1.1

lemma cy (hu : u ∈ A.I) : Continuous (fun x => A.D.y x u) :=
  (relX_cont A.S).comp (A.D.fixed_cont hu)
lemma cv (hu : u ∈ A.I) : Continuous (fun x => A.D.u x u) :=
  (relU_cont A.S).comp (A.D.fixed_cont hu)
lemma mc : Measurable (fun x => (A.arc x).cen 0) := by
  simp_rw [A.cen_zero,centre_eq]
  fun_prop
lemma mr : Measurable (fun x => (A.arc x).rel 0) :=
  ((A.cy A.D.zero).prodMk (A.cv A.D.zero)).measurable

lemma valid_meas : MeasurableSet A.valid := by
  have hx := (A.cy A.D.zero).measurable
  have hv := (A.cv A.D.zero).measurable
  have hc : Measurable centre := by simp_rw [show centre = _ from funext centre_eq]; fun_prop
  have hm : Measurable (fun x => ‖A.D.y x 0‖+‖A.D.u x 0‖+Real.sqrt (‖A.D.y x 0‖⁻¹)) :=
    (hx.norm.add hv.norm).add (Real.continuous_sqrt.measurable.comp hx.norm.inv)
  exact ((measurableSet_le hc.norm (measurable_const (a:=A.M))).inter
    ((measurableSet_lt (measurable_const (a:=(0:ℝ))) hx.norm).inter (measurableSet_le hm (measurable_const (a:=A.b))))).inter
    (A.D.risk_meas A.bp A.M).compl

end Family
end
end NewtonI.Cover
