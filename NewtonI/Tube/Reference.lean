import NewtonI.Tube.History

/-! Comparison with the original signed orbit, and the Lipschitz
defect of the relative force about its derivative on that orbit. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Tube.Model
open Binary Linear Pair Transfer
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 8192
variable (A : Model) {s t u e : ℝ} {U V : History}

def ref : History := ⟨A.y₀,A.v₀,A.c₀,A.a₀,0,0⟩
def close (U : History) (s t : ℝ) := ∀ u ∈ uIcc s t, ‖U.y u-A.y₀ u‖ ≤ radius A.b

lemma ref_close (s t : ℝ) : A.close A.ref s t := by
  intro u _
  change ‖A.y₀ u-A.y₀ u‖ ≤ _
  rw [sub_self,norm_zero]
  exact (radius_pos A.large).le

lemma ref_solves (hs : s ∈ A.I) (ht : t ∈ A.I) : Solves A.D A.ref s t 0 := by
  have hi := uIcc_subset_Icc hs ht
  refine ⟨hs,ht,rfl,rfl,continuousOn_const,continuousOn_const,?_,?_,?_,?_,?_,?_⟩
  · simp [ref]
  · simp [ref]
  · exact fun _ hu => (A.orbit.dy_zero (hi hu)).mono hi
  · exact fun _ hu => (A.survive.dc _ (hi hu)).mono hi
  · intro u hu
    have he : (fun v => A.ref.v v-A.ref.er v) = A.v₀ := by simp [ref]
    rw [he]
    exact (A.orbit.du u (hi hu)).mono hi
  · intro u hu
    have he : (fun v => A.ref.a v-A.ref.ec v) = A.a₀ := by simp [ref]
    rw [he]
    exact (A.survive.da u (hi hu)).mono hi

lemma close_pos (hu : A.close U s t) (h : Solves A.D U s t e) :
    ∀ u ∈ uIcc s t, 0 < ‖U.y u‖ := by
  intro u hv
  have hp := A.bp
  exact lt_trans (by positivity) (safe A.large (A.ref_radius (h.within hv)) (hu u hv))

def defect (U V : History) (u : ℝ) :=
  U.R A.D u - V.R A.D u - A.system.L u (U.y u - V.y u)

lemma cdefect {f : ℝ} (h : Solves A.D U s t e) (h' : Solves A.D V s t f)
    (hu : A.close U s t) (hv : A.close V s t) : ContinuousOn (A.defect U V) (uIcc s t) :=
  ((h.cR (A.close_pos hu h)).sub (h'.cR (A.close_pos hv h'))).sub
    ((A.system.cont.mono (uIcc_subset_Icc h.start h.finish)).clm_apply (h.cy.sub h'.cy))

lemma defect_bound (ht : u ∈ A.I)
    (hu : ‖U.y u-A.y₀ u‖ ≤ radius A.b) (hv : ‖V.y u-A.y₀ u‖ ≤ radius A.b) :
    ‖A.defect U V u‖ ≤ (2+2*A.H)*‖U.y u-V.y u‖+A.R*A.U*A.b*‖U.c u-V.c u‖ := by
  let F := tide A.D.B A.S u
  let x := U.y u
  let y := V.y u
  let c := U.c u
  let d := V.c u
  let k := coulombK x - coulombK y - DK (A.y₀ u) (x-y)
  have hk : ‖k‖ ≤ ‖x-y‖ := force_defect A.large (A.ref_radius ht) hu hv
  have ht' : ‖F x c-F y d‖ ≤ A.H*‖x-y‖+A.R*A.U*A.b*‖c-d‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F y c) _).trans
    refine add_le_add (tide_relative A.field A.sp ht x y c)
      ((tide_centre A.field A.sp ht y c d).trans ?_)
    rw [mul_assoc A.R A.U]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (A.local_scale ht hv) A.rn)
      (norm_nonneg _)
  have hJ : ‖A.D.Jrel A.x u (x-y)‖ ≤ A.H*‖x-y‖ :=
    ((A.D.Jrel A.x u).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (tideY_bound A.field.toGradient ht _ _ _) (norm_nonneg _))
  have he : A.defect U V u =
      (-2:ℝ) • k + (F x c-F y d) - A.D.Jrel A.x u (x-y) := by
    change (-(2*1:ℝ) • coulombK x+F x c)-(-(2*1:ℝ) • coulombK y+F y d)-
      ((-2:ℝ) • DK (A.y₀ u) (x-y)+A.D.Jrel A.x u (x-y)) = _
    unfold k; module
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) hJ).trans
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  change _ ≤ (2+2*A.H)*‖x-y‖+A.R*A.U*A.b*‖c-d‖
  linarith only [hk,ht']

end
end NewtonI.Tube.Model
