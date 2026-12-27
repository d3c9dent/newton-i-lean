import CoulombR3.Section2.RoughCutMatrix

/-! Uniform linear estimates on the response across the frozen middle pin. -/

open Set MeasureTheory Matrix
open scoped Interval ENNReal RealInnerProductSpace Matrix.Norms.Operator

namespace CoulombR3.Section2
open CoulombR3.Section1

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable local instance (priority := 2000) : TopologicalSpace Mat3 :=
  (@NormedAddCommGroup.toMetricSpace Mat3 Matrix.linftyOpNormedAddCommGroup).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem roughCutMatrix_adjoint (A : R3 →L[ℝ] R3) :
    roughCutMatrix (ContinuousLinearMap.adjoint A) = (roughCutMatrix A)ᵀ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  change (Matrix.toEuclideanLin.symm (ContinuousLinearMap.adjoint A).toLinearMap) =
    (Matrix.toEuclideanLin.symm A.toLinearMap)ᵀ
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint A.toLinearMap) =
    (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap)ᵀ
  rw [LinearMap.toMatrix_adjoint, conjTranspose_eq_transpose_of_trivial]

private theorem roughCutMatrix_wronskian (M P : R3 →L[ℝ] R3)
    (h : ∀ x y, ⟪M x, P y⟫ = ⟪P x, M y⟫) :
    (roughCutMatrix M)ᵀ * roughCutMatrix P = (roughCutMatrix P)ᵀ * roughCutMatrix M := by
  rw [← roughCutMatrix_adjoint, ← roughCutMatrix_adjoint,
    ← roughCutMatrix_mul, ← roughCutMatrix_mul]
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_right ℝ
  intro x
  rw [real_inner_comm x ((ContinuousLinearMap.adjoint M).comp P y),
    real_inner_comm x ((ContinuousLinearMap.adjoint P).comp M y)]
  exact ((M.adjoint_inner_right x (P y)).trans (h x y)).trans
    (P.adjoint_inner_right x (M y)).symm

private theorem roughCutMatrix_gap (A : R3 →L[ℝ] R3) {K : ℝ}
    (hb : ‖A‖ ≤ K) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) :
    (K • (1 : Mat3) - roughCutMatrix A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hM : (roughCutMatrix A).IsHermitian :=
      Matrix.isSymmetric_toEuclideanLin_iff.mp (fun x y => by simpa only [roughCutMatrix_apply] using hs x y)
    change (K • (1 : Mat3) - roughCutMatrix A)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM.eq, star_trivial]
  · intro v
    let x : R3 := WithLp.toLp 2 v
    have hr := (real_inner_le_norm x (A x)).trans
      (mul_le_mul_of_nonneg_left ((A.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))
    have hpos : 0 ≤ ⟪x, (K • x) - A x⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith only [hr]
    have he : toEuclideanLin (K • (1 : Mat3) - roughCutMatrix A) x = K • x - A x := by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, roughCutMatrix_apply]
      have h₁ : toEuclideanLin (1 : Mat3) x = x := by
        change toLpLin 2 2 (1 : Mat3) x = x
        rw [Matrix.toLpLin_apply, one_mulVec, WithLp.toLp_ofLp]
      rw [h₁]
    rw [← he, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hpos
    exact hpos

theorem RoughActualCut.parent_response_bounds
    {B : RoughSpatialField} {a b : ℝ} (C : RoughActualCut B a b) (u : R3)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (M P : ℝ → R3 →L[ℝ] R3)
    (hd : ∀ t ∈ Icc a b, HasFDerivAt (fun v => (C.parent v t).1) (M t) u ∧
      HasFDerivAt (fun v => (C.parent v t).2) (P t) u) :
    let K := max 1 B.lip
    let G := Real.exp (K * (b - a))
    (∀ t ∈ Icc a b, ‖M t‖ ≤ G ^ 2 ∧ ‖P t‖ ≤ G ^ 2) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖M t - M s‖ ≤ K * G ^ 2 * |t - s| ∧ ‖P t - P s‖ ≤ K * G ^ 2 * |t - s|) ∧
    (∀ t ∈ Icc a b, ∀ x : R3, (G ^ 2)⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ ‖M t x‖ ^ 2 + ‖P t x‖ ^ 2) ∧
    (∀ t ∈ Icc a b, ∀ x y : R3, ⟪M t x, P t y⟫ = ⟪P t x, M t y⟫) := by
  dsimp only
  let K := max 1 B.lip
  let G := Real.exp (K * (b - a))
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  have hG : 0 < G := Real.exp_pos _
  let J := ContinuousLinearMap.inr ℝ R3 R3
  have hJ (x : R3) : ‖J x‖ = ‖x‖ := by change ‖((0 : R3), x)‖ = _; simp
  have hentry : HasFDerivAt C.firstPhase J u := by
    have hx : HasFDerivAt (fun _ : R3 => C.entryPhase.1) 0 u := hasFDerivAt_const (𝕜 := ℝ) _ u
    exact hx.prodMk ((hasFDerivAt_id u).const_add C.entryPhase.2)
  obtain ⟨V₁, hc₁, he₁, hd₁, _⟩ := B.flow_variational C.entryTime_mem C.firstForce_int (C.firstPhase u)
  obtain ⟨V₂, hc₂, he₂, hd₂, _⟩ := B.flow_variational C.bridgeTime_mem C.bridgeForce_int (C.bridgePhase u)
  let W := (V₁ C.bridgeTime).comp J
  let D (t : ℝ) := (V₂ t).comp W
  have hBridge : HasFDerivAt C.bridgePhase W u :=
    ((hd₁ C.bridgeTime C.bridgeTime_mem).comp u hentry).add_const C.bridgeOffset
  have hcomp (t : ℝ) (ht : t ∈ Icc a b) (x : R3) : (M t x, P t x) = D t x := by
    have H := ((hd t ht).1.prodMk (hd t ht).2).unique ((hd₂ t ht).comp u hBridge)
    exact congrArg (fun A : R3 →L[ℝ] PhasePoint => A x) H
  have H₁ := B.flow_response_norm C.entryTime_mem C.bridgeTime_mem C.firstForce_int
    (hd₁ _ C.bridgeTime_mem)
  have H₂ (t : ℝ) (ht : t ∈ Icc a b) :=
    B.flow_response_norm C.bridgeTime_mem ht C.bridgeForce_int (hd₂ t ht)
  have hupW (x : R3) : ‖W x‖ ≤ G * ‖x‖ := by
    change ‖V₁ C.bridgeTime (J x)‖ ≤ _
    rw [← hJ x]
    exact ((V₁ C.bridgeTime).le_opNorm _).trans (mul_le_mul_of_nonneg_right H₁.1 (norm_nonneg _))
  have hup (t : ℝ) (ht : t ∈ Icc a b) (x : R3) : ‖D t x‖ ≤ G ^ 2 * ‖x‖ := by
    change ‖V₂ t (W x)‖ ≤ _
    calc
      _ ≤ G * ‖W x‖ := ((V₂ t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (H₂ t ht).1 (norm_nonneg _))
      _ ≤ _ := by rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_left (hupW x) hG.le
  have hlo (t : ℝ) (ht : t ∈ Icc a b) (x : R3) : ‖x‖ ≤ G ^ 2 * ‖D t x‖ := by
    have h₁ := H₁.2 (J x)
    rw [hJ] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_left ((H₂ t ht).2 (W x)) hG.le).trans_eq
      (by rw [pow_two, mul_assoc]; rfl))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    constructor <;> apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg G) <;> intro x
    · exact (show ‖M t x‖ ≤ ‖(M t x, P t x)‖ from le_max_left ..).trans (hcomp t ht x ▸ hup t ht x)
    · exact (show ‖P t x‖ ≤ ‖(M t x, P t x)‖ from le_max_right ..).trans (hcomp t ht x ▸ hup t ht x)
  · intro s hs t ht
    have hini (x : R3) : ‖D t x - D s x‖ ≤ (K * G ^ 2 * |t - s|) * ‖x‖ := by
      have hV := rough_variational_apply C.bridgeTime_mem hK
        (B.phaseLinear_aestronglyMeasurable ((B.flow C.bridgeTime_mem C.bridgeForce_int).continuousOn _))
        (fun r _ => B.phaseLinear_bound r _) hc₂ he₂ (W x)
      change ‖V₂ t (W x) - V₂ s (W x)‖ ≤ _
      rw [hV.2 s hs t ht]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * (G ^ 2 * ‖x‖))
        (fun r hr => ?_)).trans_eq (by ring)
      have hi : r ∈ Icc a b := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)
      exact ((B.phaseLinear r (C.parent u r)).le_opNorm _).trans
        (mul_le_mul (B.phaseLinear_bound _ _) (hup r hi x) (norm_nonneg _) hK)
    have hN : 0 ≤ K * G ^ 2 * |t - s| := by positivity
    constructor <;> apply ContinuousLinearMap.opNorm_le_bound _ hN <;> intro x
    · change ‖M t x - M s x‖ ≤ _
      exact (show ‖M t x - M s x‖ ≤ ‖(M t x, P t x) - (M s x, P s x)‖ from le_max_left ..).trans
        (by rw [hcomp t ht, hcomp s hs]; exact hini x)
    · change ‖P t x - P s x‖ ≤ _
      exact (show ‖P t x - P s x‖ ≤ ‖(M t x, P t x) - (M s x, P s x)‖ from le_max_right ..).trans
        (by rw [hcomp t ht, hcomp s hs]; exact hini x)
  · intro t ht x
    have hu : (G ^ 2)⁻¹ * ‖x‖ ≤ ‖D t x‖ := by
      rw [← div_eq_inv_mul, div_le_iff₀ (pow_pos hG 2), mul_comm]
      exact hlo t ht x
    have H := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (sq_nonneg G)) (norm_nonneg _)) hu 2
    rw [mul_pow, ← hcomp t ht x, Prod.norm_def] at H
    rcases le_total ‖M t x‖ ‖P t x‖ with hh | hh
    · rw [max_eq_right hh] at H
      linarith only [H, sq_nonneg ‖M t x‖]
    · rw [max_eq_left hh] at H
      linarith only [H, sq_nonneg ‖P t x‖]
  · intro t ht x y
    have h₁ := rough_phase_response_symplectic B C.entryTime_mem _
      ((B.flow C.entryTime_mem C.firstForce_int).continuousOn _) (fun r hr => hSym r hr _)
      V₁ hc₁ he₁ C.bridgeTime C.bridgeTime_mem (J x) (J y)
    have h₂ := rough_phase_response_symplectic B C.bridgeTime_mem _
      ((B.flow C.bridgeTime_mem C.bridgeForce_int).continuousOn _) (fun r hr => hSym r hr _)
      V₂ hc₂ he₂ t ht (W x) (W y)
    have hzero : roughSymplectic (D t x) (D t y) = 0 :=
      h₂.trans (h₁.trans (by change ⟪(0 : R3), y⟫ - ⟪x, (0 : R3)⟫ = 0; simp))
    rw [← hcomp t ht x, ← hcomp t ht y] at hzero
    exact sub_eq_zero.mp hzero

/-- The bad-time bound on a smooth time piece is uniform over both
velocity variables and the frozen hard pin. -/
theorem rough_actual_bad_time {B : RoughSpatialField} {a b : ℝ} (hab : a ≤ b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ H : ℝ, 0 < H ∧ ∀ (C : RoughActualCut B a b) (u : R3) {d e δ : ℝ},
      a ≤ d → d ≤ e → e ≤ b → 0 ≤ δ →
      (∀ t ∈ interior (Icc d e), ContinuousAt (fun r => B.spatial r (C.parent u r).1) t) →
      volume {t ∈ Icc d e | ∃ x : R3, x ≠ 0 ∧
        ‖fderiv ℝ (fun v => (C.parent v t).1) u x‖ ≤ δ * ‖x‖} ≤ ENNReal.ofReal (H * δ) := by
  let K := max 1 B.lip
  let G := Real.exp (K * (b - a))
  let L := K * G ^ 2
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  have hG : 0 < G := Real.exp_pos _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let Λ : NNReal := ⟨‖roughCutMatrix‖ * L, mul_nonneg (norm_nonneg roughCutMatrix) hL⟩
  obtain ⟨H, hH, huse⟩ := RoughActualCut.parent_bad_time (sub_nonneg.mpr hab)
    (mul_nonneg (norm_nonneg roughCutMatrix) (sq_nonneg G))
    (inv_pos.mpr (pow_pos hG 2)) (show 0 ≤ B.lip + 1 by linarith [B.lip_nonneg]) Λ
  refine ⟨H, hH, ?_⟩
  intro C u d e δ had hde heb hδ hcont
  have hsub : Icc d e ⊆ Icc a b := Icc_subset_Icc had heb
  let M (t : ℝ) := fderiv ℝ (fun v => (C.parent v t).1) u
  let P (t : ℝ) := fderiv ℝ (fun v => (C.parent v t).2) u
  have hDer (t : ℝ) (ht : t ∈ Icc a b) :
      HasFDerivAt (fun v => (C.parent v t).1) (M t) u ∧
      HasFDerivAt (fun v => (C.parent v t).2) (P t) u := by
    obtain ⟨M', P', _, _, hD, _⟩ := C.parent_variational u
    obtain ⟨hm', hp'⟩ := hD t ht
    exact ⟨hm'.differentiableAt.hasFDerivAt, hp'.differentiableAt.hasFDerivAt⟩
  obtain ⟨hup, hLip, hlo, hWr⟩ := C.parent_response_bounds u hSym M P hDer
  have hmat (F : ℝ → R3 →L[ℝ] R3)
      (hF : ∀ s ∈ Icc d e, ∀ t ∈ Icc d e, ‖F t - F s‖ ≤ L * |t - s|) :
      LipschitzOnWith Λ (roughCutMatrix ∘ F) (Icc d e) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro t ht s hs
    change ‖roughCutMatrix (F t) - roughCutMatrix (F s)‖ ≤
      (‖roughCutMatrix‖ * L) * ‖t - s‖
    rw [← map_sub, Real.norm_eq_abs, mul_assoc]
    exact (roughCutMatrix.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hF s hs t ht) (norm_nonneg _))
  refine huse C u had hde heb (by linarith) hδ M P hDer hcont
    (hmat M (fun s hs t ht => (hLip s (hsub hs) t (hsub ht)).1))
    (hmat P (fun s hs t ht => (hLip s (hsub hs) t (hsub ht)).2))
    (fun t ht => ⟨(roughCutMatrix.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hup t (hsub ht)).1 (norm_nonneg _)),
      (roughCutMatrix.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hup t (hsub ht)).2 (norm_nonneg _))⟩)
    (fun t ht => roughCutMatrix_wronskian _ _ (hWr t (hsub ht)))
    (fun t ht => hlo t (hsub ht)) (fun t ht => ?_)
  rw [add_sub_cancel_right]
  exact roughCutMatrix_gap _ (B.spatial_bound _ _) (hSym t (hsub ht) _)

/-- Split once at the field's time discontinuity. The bound still holds
over the entire range of possible second pin times. -/
theorem rough_actual_bad_time_split {B : RoughSpatialField} {a b : ℝ} (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫) :
    ∃ H : ℝ, 0 < H ∧ ∀ (C : RoughActualCut B a b) (u : R3) {δ : ℝ},
      0 ≤ δ →
      (∀ t ∈ interior (Icc a 0), ContinuousAt (fun r => B.spatial r (C.parent u r).1) t) →
      (∀ t ∈ interior (Icc 0 b), ContinuousAt (fun r => B.spatial r (C.parent u r).1) t) →
      volume {t ∈ Icc a b | ∃ x : R3, x ≠ 0 ∧
        ‖fderiv ℝ (fun v => (C.parent v t).1) u x‖ ≤ δ * ‖x‖} ≤ ENNReal.ofReal (H * δ) := by
  obtain ⟨H, hH, huse⟩ := rough_actual_bad_time (h0.1.trans h0.2) hSym
  refine ⟨2 * H, by positivity, ?_⟩
  intro C u δ hδ hl hr
  let bad := fun t => ∃ x : R3, x ≠ 0 ∧ ‖fderiv ℝ (fun v => (C.parent v t).1) u x‖ ≤ δ * ‖x‖
  have hsub : {t ∈ Icc a b | bad t} ⊆ {t ∈ Icc a 0 | bad t} ∪ {t ∈ Icc 0 b | bad t} := by
    rintro t ⟨ht, htest⟩
    rcases le_total t 0 with h | h
    · exact Or.inl ⟨⟨ht.1, h⟩, htest⟩
    · exact Or.inr ⟨⟨h, ht.2⟩, htest⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (huse C u le_rfl h0.1 h0.2 hδ hl)
    (huse C u h0.1 h0.2 le_rfl hδ hr)).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hH.le hδ) (mul_nonneg hH.le hδ)]
  congr 1
  ring

end CoulombR3.Section2
