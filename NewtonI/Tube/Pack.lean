import NewtonI.Tube.Relative

/-! Rescaling of the centre by b. Use the direct-sum Euclidean norm
for the signed transfer, and the maximum norm for histories. -/
open Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Tube
open Linear Linear.System Transfer
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 8192

def pack (b : ℝ) : PhasePoint →L[ℝ] Phase :=
  injX.comp (ContinuousLinearMap.fst ℝ R3 R3) +
    b • injY.comp (ContinuousLinearMap.snd ℝ R3 R3)

variable {b s t T B D : ℝ}
lemma pack_eq (b : ℝ) (z : PhasePoint) :
    pack b z = injX z.1 + b • injY z.2 := rfl
lemma pack_phase (b : ℝ) (z : PhasePoint) :
    pack b z = euclidean (z.1,b • z.2) := by
  rw [pack_eq,← map_smul]
  change euclidean (z.1,0) + euclidean (0,b • z.2) = _
  rw [← map_add,Prod.mk_add_mk,zero_add,add_zero]
lemma pack_upper (hb : 0 < b) (z : PhasePoint) :
    ‖pack b z‖ ≤ ‖z.1‖ + b*‖z.2‖ := by
  rw [pack_eq]
  apply (norm_add_le _ _).trans_eq
  rw [injX_norm,norm_smul,Real.norm_of_nonneg hb.le,injY_norm]
lemma pack_first (b : ℝ) (z : PhasePoint) : ‖z.1‖ ≤ ‖pack b z‖ := by
  rw [pack_phase]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_euclidean_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)
lemma pack_second (hb : 0 < b) (z : PhasePoint) : b*‖z.2‖ ≤ ‖pack b z‖ := by
  rw [pack_phase]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_euclidean_sq]
  change _ ≤ ‖z.1‖^2+‖b • z.2‖^2
  rw [norm_smul,Real.norm_of_nonneg hb.le]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma pack_L (R : Linear.System 0 T R3) (u b : ℝ) (z : PhasePoint) :
    R.withCentre.L u (pack b z) = pack b (R.L u z.1,0) := by
  change injX (R.L u (outX (pack b z))) = _
  rw [pack_eq,map_add,out_inX,map_smul,out_inY,smul_zero,add_zero,pack_eq]
  simp

theorem combine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : PhasePoint →L[ℝ] E) (S : Linear.System 0 T E) (R : Linear.System 0 T R3)
    (hJ : ∀ u z, S.L u (J z) = J (R.L u z.1,0))
    {x v e g : ℝ → PhasePoint}
    (dx : ∀ u ∈ uIcc s t, HasDerivWithinAt x (v u) (uIcc s t) u)
    (dv : ∀ u ∈ uIcc s t, HasDerivWithinAt (fun w => v w-e w)
      ((R.L u (x u).1,0)+g u) (uIcc s t) u)
    (ce : ContinuousOn e (uIcc s t)) (cg : ContinuousOn g (uIcc s t)) (he : e s = 0)
    (h1 : ∀ u ∈ uIcc s t, ‖J (e u)‖ ≤ D)
    (h2 : ∀ u ∈ uIcc s t, ‖J (g u)‖ ≤ B*‖J (x u)‖) :
    Driven S s t (J ∘ x) (J ∘ v) (J ∘ e) (J ∘ g) B 0 D := by
  refine ⟨fun u hu => J.hasFDerivAt.comp_hasDerivWithinAt u (dx u hu),?_,
    J.continuous.comp_continuousOn ce,J.continuous.comp_continuousOn cg,
    by rw [comp_apply,he,map_zero],h1,fun u hu => by rw [add_zero]; exact h2 u hu⟩
  intro u hu
  have hd := J.hasFDerivAt.comp_hasDerivWithinAt u (dv u hu)
  rw [map_add,← hJ] at hd
  exact hd.congr (fun _ _ => (map_sub J _ _).symm) (map_sub J _ _).symm

end
end NewtonI.Tube
