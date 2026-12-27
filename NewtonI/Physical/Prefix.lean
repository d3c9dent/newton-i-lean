import NewtonI.Passage.Geometry
import NewtonI.Local.Shape
import NewtonI.Cover.Proposition

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

/-! An arbitrary regular prefix of the *uncut* N-body dynamics.
The terms U and prim are defined label by label before subtraction. -/
structure Prefix (A : Cover.Family) where
  a : Passage.Arc.Parameters
  x : State A.n
  z : ℝ → State A.n
  s : ℝ
  sample : 3 ≤ (A.n:ℝ)
  origin : 0 ≤ s
  duration : s ≤ A.T
  regular : Regular x s z

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

abbrev J := Icc 0 P.s
abbrev zero : (0:ℝ) ∈ P.J := ⟨le_rfl,P.origin⟩
lemma full (h : t ∈ P.J) : t ∈ A.I := ⟨h.1,h.2.trans P.duration⟩
include P in
lemma nn : 0 < (A.n:ℝ) := by linarith [P.sample]
include P in
lemma size : 0 < A.n := by exact_mod_cast P.nn

abbrev X (i : Fin A.n) (t : ℝ) := (P.z t i).1
abbrev V (i : Fin A.n) (t : ℝ) := (P.z t i).2
abbrev y (i j : Fin A.n) (t : ℝ) := diff (P.z t) i j
abbrev v (i j : Fin A.n) (t : ℝ) := relV (P.z t) i j
abbrev r (i j : Fin A.n) (t : ℝ) := ‖P.y i j t‖
abbrev qAt (i j : Fin A.n) (t : ℝ) := speedScale (P.z t) i j
abbrev E (i : Fin A.n) (t : ℝ) := A.D.B.E t (P.X i t)
abbrev force (i j : Fin A.n) (t : ℝ) := pairForce (P.z t) i j
def U (i j : Fin A.n) (t : ℝ) := (∫ a in (0:ℝ)..t, P.force i j a + P.E i a) + (P.x i).2
def prim (i j : Fin A.n) (t : ℝ) := P.V i t - P.U i j t
def u (i j : Fin A.n) (t : ℝ) := P.U i j t - P.U j i t
def g (i j : Fin A.n) (t : ℝ) := P.prim i j t - P.prim j i t
def F (i j : Fin A.n) (t : ℝ) := P.E i t - P.E j t

lemma cX (i : Fin A.n) : ContinuousOn (P.X i) P.J :=
  fun _ ht => (P.regular.dx ht i).continuousAt.continuousWithinAt
lemma cV (i : Fin A.n) : ContinuousOn (P.V i) P.J :=
  fun _ ht => (P.regular.dv ht i).continuousAt.continuousWithinAt
lemma cy (i j : Fin A.n) : ContinuousOn (P.y i j) P.J := (P.cX i).sub (P.cX j)
lemma cv (i j : Fin A.n) : ContinuousOn (P.v i j) P.J := (P.cV i).sub (P.cV j)
lemma rr (h : i ≠ j) (ht : t ∈ P.J) : 0 < P.r i j t := P.regular.apart t ht i j h
lemma cE (i : Fin A.n) : ContinuousOn (P.E i) P.J :=
  A.D.B.hE_cont.comp (continuousOn_id.prodMk (P.cX i)) (fun _ h => ⟨P.full h,trivial⟩)
lemma cforce (i j : Fin A.n) : ContinuousOn (P.force i j) P.J := by
  by_cases h : i = j
  · subst j
    rw [show P.force i i = fun _ => 0 from funext fun t => pairForce_self (P.z t) i]
    exact continuousOn_const
  have hK : ContinuousOn (fun t => coulombK (P.y i j t)) P.J :=
    (((P.cy i j).norm.pow 3).inv₀ fun _ ht => pow_ne_zero _ (P.rr h ht).ne').smul (P.cy i j)
  exact (continuousOn_const (c:=-(A.n:ℝ)⁻¹)).smul hK

lemma dU (i j : Fin A.n) (ht : t ∈ P.J) :
    HasDerivWithinAt (P.U i j) (P.force i j t + P.E i t) P.J t := by
  have : Fact (t ∈ Icc 0 P.s) := ⟨ht⟩
  have hc := (P.cforce i j).add (P.cE i)
  exact (intervalIntegral.integral_hasDerivWithinAt_right (a:=0) (s:=Icc 0 P.s)
    (hc.mono (uIcc_subset_Icc P.zero ht) |>.intervalIntegrable)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)).add_const _
lemma cU (i j : Fin A.n) : ContinuousOn (P.U i j) P.J :=
  fun _ ht => (P.dU i j ht).continuousWithinAt
lemma cprim (i j : Fin A.n) : ContinuousOn (P.prim i j) P.J :=
  (P.cV i).sub (P.cU i j)
lemma prim_zero (i j : Fin A.n) : P.prim i j 0 = 0 := by
  simp [prim,V, U,P.regular.initial]
lemma g_zero (i j : Fin A.n) : P.g i j 0 = 0 := by simp [g,P.prim_zero]
lemma ug (i j : Fin A.n) (t : ℝ) : P.u i j t + P.g i j t = P.v i j t := by
  change P.U i j t - P.U j i t + ((P.V i t - P.U i j t) - (P.V j t - P.U j i t)) =
    P.V i t - P.V j t
  abel
lemma u_zero (i j : Fin A.n) : P.u i j 0 = relV P.x i j := by
  have h := P.ug i j 0
  rw [P.g_zero,add_zero,v,P.regular.initial] at h
  exact h
lemma y_zero (i j : Fin A.n) : P.y i j 0 = diff P.x i j := by rw [y,P.regular.initial]

/-- Equation (iso), including the factor two and attractive sign. -/
theorem orbit (h : i ≠ j) :
    Orbit P.s (A.n:ℝ)⁻¹ A.H (P.y i j) (P.u i j) (P.g i j) (P.F i j) := by
  refine ⟨P.origin,inv_pos.mpr P.nn,A.field.nn,fun _ ht => P.rr h ht,?_,?_,
    (P.cprim i j).sub (P.cprim j i),(P.cE i).sub (P.cE j),
    fun _ ht => Tube.field_lip A.field (P.full ht) _ _⟩
  · intro a ha
    rw [P.ug]
    exact (P.regular.relative ha h).1.hasDerivWithinAt
  · intro a ha
    refine ((P.dU i j ha).sub (P.dU j i ha)).congr_deriv ?_
    rw [force,force,pairForce_antisymmetric _ i j,pairForce,acceleration,y,F]
    module

end Prefix

end
end NewtonI.Physical
