import NewtonI.Transfer.Coupling

/-! Exact splitting of the position response with a free centre. -/
open MeasureTheory Set Function
open scoped Topology
open CoulombR3.Section1
namespace NewtonI
open Linear
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
variable {T s t C : ℝ} {Ω : ℝ → ℝ}
namespace Linear.System

lemma out_inX (x : R3) : outX (injX x) = x := by
  change (euclidean.symm (euclidean (x,0))).1 = _
  rw [euclidean.symm_apply_apply]
lemma out_inY (x : R3) : outX (injY x) = 0 := by
  change (euclidean.symm (euclidean (0,x))).1 = _
  rw [euclidean.symm_apply_apply]

theorem free_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (S : System 0 T R3) (J : System 0 T E)
    (i j : R3 →L[ℝ] E) (p q : E →L[ℝ] R3)
    (hj : ∀ u z, J.L u z = i (S.L u (p z)))
    (hpi : ∀ v, p (i v) = v) (hpj : ∀ v, p (j v) = 0)
    (hij : ∀ z, i (p z) + j (q z) = z)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : E) :
    J.response t s z = i (S.response t s (p z)) + (t-s) • j (q z) := by
  let w : R3 × R3 := (0,p z)
  let x (u : ℝ) := i (S.X s w u) + j ((u-s) • q z)
  let v (u) := i (S.V s w u) + j (q z)
  have hi := uIcc_subset_Icc hs ht
  have dx (u) (hu : u ∈ uIcc s t) : HasDerivWithinAt x (v u) (uIcc s t) u := by
    have hi' : HasDerivWithinAt (fun v => i (S.X s w v)) (i (S.V s w u)) (Icc 0 T) u :=
      i.hasFDerivAt.comp_hasDerivWithinAt u (S.DX s w (hi hu))
    have hf := ((hasDerivAt_id' u).sub_const s).smul_const (q z)
    rw [one_smul] at hf
    have hy : HasDerivWithinAt (fun v => j ((v-s) • q z)) (j (q z)) (Icc 0 T) u :=
      j.hasFDerivAt.comp_hasDerivWithinAt u hf.hasDerivWithinAt
    exact (hi'.add hy).mono hi
  have dv (u) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt v (J.L u (x u)) (uIcc s t) u := by
    have hi' : HasDerivWithinAt (fun v => i (S.V s w v))
        (i (S.L u (S.X s w u))) (Icc 0 T) u :=
      i.hasFDerivAt.comp_hasDerivWithinAt u (S.DV s w (hi hu))
    refine ((hi'.add_const (j (q z))).mono hi).congr_deriv ?_
    rw [hj u]
    unfold x; rw [map_add,hpi,hpj,add_zero]
  have he := J.unique hs ht dx dv
  have hx : x s = 0 := by simp [x,w,S.pos_start hs]
  have hv : v s = z := by simpa only [v,w,S.vel_start hs] using hij z
  rw [hx,hv] at he
  rw [← map_smul]
  exact congrArg Prod.fst he.symm

theorem free_response (S : System 0 T R3)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : Phase) :
    S.withCentre.response t s z =
      injX (S.response t s (outX z)) + (t-s) • injY (outY z) :=
  free_abstract S S.withCentre injX injY outX outY (fun _ _ => rfl)
    out_inX out_inY split hs ht z

end Linear.System
namespace Transfer.Weighted
open Linear.System
variable {S : Linear.System 0 T R3}

theorem centre (W : Weighted S Ω C) : Weighted S.withCentre Ω (C+1) := by
  have hC := W.nn
  refine ⟨W.short,by positivity,W.cont,W.one,?_⟩
  intro s hs t ht z
  rw [S.free_response hs ht]
  apply (norm_add_le _ _).trans
  rw [injX_norm,norm_smul,Real.norm_eq_abs,injY_norm]
  have ht' := W.pos ht
  have hs' := W.pos hs
  have h₁ := (W.impulse s hs t ht (outX z)).trans
    (mul_le_mul_of_nonneg_left (outX_norm z) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left (outY_norm z) (abs_nonneg (t-s))
  have h₃ := le_mul_of_one_le_left (mul_nonneg (abs_nonneg (t-s)) (norm_nonneg z))
    (one_le_mul_of_one_le_of_one_le (W.one t ht) (W.one s hs))
  linarith only [h₁,h₂,h₃]

end Transfer.Weighted
end
end NewtonI
