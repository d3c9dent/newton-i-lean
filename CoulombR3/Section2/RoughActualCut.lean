import CoulombR3.Section2.RoughCutDensity
import CoulombR3.Section2.RoughSymplectic
import CoulombR3.Section2.RoughRiccati

/-! The actual map from the two ordinary pin velocities to the
time-zero phase at the lower end of the cut. -/

open Set MeasureTheory Matrix
open scoped Interval ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Frozen data for a cut. The intermediate translation represents the
hard pin when present. An adjacent ordinary pair uses a zero translation
at the entry time. The parent path is constructed before the second pin
time is selected. -/
structure RoughActualCut (B : RoughSpatialField) (a b : ℝ) where
  entryTime : ℝ
  entryTime_mem : entryTime ∈ Icc a b
  entryPhase : PhasePoint
  bridgeTime : ℝ
  bridgeTime_mem : bridgeTime ∈ Icc a b
  bridgeOffset : PhasePoint
  firstForce : ℝ → R3
  firstForce_int : IntegrableOn firstForce (Icc a b)
  bridgeForce : ℝ → R3
  bridgeForce_int : IntegrableOn bridgeForce (Icc a b)
  exitPositionOffset : R3
  exitForce : ℝ → R3
  exitForce_int : IntegrableOn exitForce (Icc a b)

namespace RoughActualCut

variable {B : RoughSpatialField} {a b : ℝ} (C : RoughActualCut B a b)

def firstPhase (u : R3) : PhasePoint := (C.entryPhase.1, C.entryPhase.2 + u)

noncomputable def bridgePhase (u : R3) : PhasePoint :=
  (B.flow C.entryTime_mem C.firstForce_int).atPhase (C.firstPhase u) C.bridgeTime +
    C.bridgeOffset

noncomputable def parent (u : R3) (t : ℝ) : PhasePoint :=
  (B.flow C.bridgeTime_mem C.bridgeForce_int).atPhase (C.bridgePhase u) t

noncomputable def secondPhase (t : ℝ) (u : PhasePoint) : PhasePoint :=
  ((C.parent u.1 t).1 + C.exitPositionOffset, (C.parent u.1 t).2 + u.2)

noncomputable def cut {t : ℝ} (ht : t ∈ Icc a b) (u : PhasePoint) : PhasePoint :=
  (B.flow ht C.exitForce_int).atPhase (C.secondPhase t u) 0

private noncomputable def positionDeriv (W : R3 →L[ℝ] PhasePoint) : R3 →L[ℝ] R3 :=
  (ContinuousLinearMap.fst ℝ R3 R3).comp W

private noncomputable def velocityDeriv (W : R3 →L[ℝ] PhasePoint) : R3 →L[ℝ] R3 :=
  (ContinuousLinearMap.snd ℝ R3 R3).comp W

set_option maxHeartbeats 1400000 in
/-- Differentiate the two actual forced legs across the intermediate
translation. The translation has identity derivative. The final
linear system starts from the derivative delivered by the first leg. -/
theorem parent_variational (u : R3) :
    ∃ M P : ℝ → R3 →L[ℝ] R3, ContinuousOn M (Icc a b) ∧ ContinuousOn P (Icc a b) ∧
      (∀ t ∈ Icc a b,
        HasFDerivAt (fun v => (C.parent v t).1) (M t) u ∧
        HasFDerivAt (fun v => (C.parent v t).2) (P t) u) ∧
      (∀ t ∈ interior (Icc a b),
        ContinuousAt (fun r => B.spatial r (C.parent u r).1) t →
        HasDerivAt M (P t) t ∧ HasDerivAt P ((B.spatial t (C.parent u t).1).comp (M t)) t) := by
  let inj := ContinuousLinearMap.inr ℝ R3 R3
  have hentry : HasFDerivAt C.firstPhase inj u := by
    have hx : HasFDerivAt (fun _ : R3 => C.entryPhase.1) 0 u := hasFDerivAt_const (𝕜 := ℝ) _ u
    exact hx.prodMk ((hasFDerivAt_id u).const_add C.entryPhase.2)
  obtain ⟨V₁, _, _, h₁, _⟩ := B.flow_variational C.entryTime_mem C.firstForce_int (C.firstPhase u)
  let W := (V₁ C.bridgeTime).comp inj
  have hBridge : HasFDerivAt C.bridgePhase W u :=
    ((h₁ C.bridgeTime C.bridgeTime_mem).comp u hentry).add_const C.bridgeOffset
  obtain ⟨V₂, hV₂, hVeq, h₂, _⟩ := B.flow_variational C.bridgeTime_mem C.bridgeForce_int (C.bridgePhase u)
  let D (t : ℝ) := (V₂ t).comp W
  let M (t : ℝ) := positionDeriv (D t)
  let P (t : ℝ) := velocityDeriv (D t)
  have hDc : ContinuousOn D (Icc a b) := hV₂.clm_comp continuousOn_const
  refine ⟨M, P, continuousOn_const.clm_comp hDc, continuousOn_const.clm_comp hDc, ?_, ?_⟩
  · intro t ht
    have hh := (h₂ t ht).comp u hBridge
    exact ⟨(ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp u hh,
      (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp u hh⟩
  · intro t ht hR
    let A (r : ℝ) := B.phaseLinear r (C.parent u r)
    have hAc : ContinuousAt A t :=
      RoughSpatialField.continuous_phaseOperator.continuousAt.comp hR
    have hVd := rough_variational_time_derivative C.bridgeTime_mem
      (zero_le_one.trans (le_max_left (1 : ℝ) B.lip))
      (B.phaseLinear_aestronglyMeasurable ((B.flow C.bridgeTime_mem C.bridgeForce_int).continuousOn _))
      (fun r _ => B.phaseLinear_bound r _) hV₂ hVeq ht hAc
    let lift : (PhasePoint →L[ℝ] PhasePoint) →L[ℝ] R3 →L[ℝ] PhasePoint :=
      (ContinuousLinearMap.compL ℝ R3 PhasePoint PhasePoint).flip W
    let lm : (PhasePoint →L[ℝ] PhasePoint) →L[ℝ] R3 →L[ℝ] R3 :=
      (ContinuousLinearMap.compL ℝ R3 PhasePoint R3 (ContinuousLinearMap.fst ℝ R3 R3)).comp lift
    let lp : (PhasePoint →L[ℝ] PhasePoint) →L[ℝ] R3 →L[ℝ] R3 :=
      (ContinuousLinearMap.compL ℝ R3 PhasePoint R3 (ContinuousLinearMap.snd ℝ R3 R3)).comp lift
    exact ⟨lm.hasFDerivAt.comp_hasDerivAt t hVd, lp.hasFDerivAt.comp_hasDerivAt t hVd⟩

/-- A uniform second-order remainder on the two legs of the parent
trajectory. The constant depends only on the interval and field bounds. -/
theorem parent_taylor {t : ℝ} (ht : t ∈ Icc a b) (x y : R3)
    {M : R3 →L[ℝ] R3}
    (hM : HasFDerivAt (fun u => (C.parent u t).1) M x) :
    let G := Real.exp (max 1 B.lip * (b - a))
    let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a))
    ‖(C.parent y t).1 - (C.parent x t).1 - M (y - x)‖ ≤ L * (G ^ 2 + G) * ‖y - x‖ ^ 2 := by
  let G := Real.exp (max 1 B.lip * (b - a))
  let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a))
  let J := ContinuousLinearMap.inr ℝ R3 R3
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (mul_nonneg B.remainder_nonneg (sub_nonneg.mpr
      (C.entryTime_mem.1.trans C.entryTime_mem.2))) (Real.exp_nonneg _)
  let U₁ := (B.flow C.entryTime_mem C.firstForce_int).atPhase
  let U₂ := (B.flow C.bridgeTime_mem C.bridgeForce_int).atPhase
  obtain ⟨V₁, _, _, hd₁, hr₁⟩ := B.flow_variational C.entryTime_mem C.firstForce_int (C.firstPhase x)
  obtain ⟨V₂, _, _, hd₂, hr₂⟩ := B.flow_variational C.bridgeTime_mem C.bridgeForce_int (C.bridgePhase x)
  let D₁ := V₁ C.bridgeTime
  let D₂ := V₂ t
  let w := C.bridgePhase y - C.bridgePhase x
  let q := J (y - x)
  have hq : ‖q‖ = ‖y - x‖ := by change ‖((0 : R3), y - x)‖ = _; simp
  have hfirst : C.firstPhase x + q = C.firstPhase y := by
    change (C.entryPhase.1, C.entryPhase.2 + x) + (0, y - x) = _
    apply Prod.ext
    · exact add_zero _
    · change C.entryPhase.2 + x + (y - x) = C.entryPhase.2 + y
      abel
  have hw : w = U₁ (C.firstPhase y) C.bridgeTime - U₁ (C.firstPhase x) C.bridgeTime := by
    change _ + C.bridgeOffset - (_ + C.bridgeOffset) = _
    exact add_sub_add_right_eq_sub ..
  have h₁ := hr₁ C.bridgeTime C.bridgeTime_mem q
  change ‖U₁ (C.firstPhase x + q) C.bridgeTime - U₁ (C.firstPhase x) C.bridgeTime - D₁ q‖ ≤
    L * ‖q‖ ^ 2 at h₁
  rw [hfirst, ← hw, hq] at h₁
  have hwl : ‖w‖ ≤ G * ‖y - x‖ := by
    have hl := (B.flow_uniform_lip C.entryTime_mem C.bridgeTime_mem C.firstForce_int).dist_le_mul
      (C.firstPhase y) (C.firstPhase x)
    simp only [dist_eq_norm] at hl
    have hq' : C.firstPhase y - C.firstPhase x = q := by rw [← hfirst, add_sub_cancel_left]
    rwa [hq', hq, ← hw] at hl
  have h₂ := hr₂ t ht w
  change ‖U₂ (C.bridgePhase x + w) t - U₂ (C.bridgePhase x) t - D₂ w‖ ≤ L * ‖w‖ ^ 2 at h₂
  have hsum : C.bridgePhase x + w = C.bridgePhase y := by dsimp [w]; abel
  rw [hsum] at h₂
  have hentry : HasFDerivAt C.firstPhase J x := by
    have hx : HasFDerivAt (fun _ : R3 => C.entryPhase.1) 0 x := hasFDerivAt_const (𝕜 := ℝ) _ x
    exact hx.prodMk ((hasFDerivAt_id x).const_add C.entryPhase.2)
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  have hbridge : HasFDerivAt C.bridgePhase (D₁.comp J) x :=
    ((hd₁ C.bridgeTime C.bridgeTime_mem).comp x hentry).add_const _
  have hphase := (hd₂ t ht).comp x hbridge
  have hpos := fst.hasFDerivAt.comp x hphase
  have he := hM.unique hpos
  have hD₂ := (B.flow_response_norm C.bridgeTime_mem ht C.bridgeForce_int (hd₂ t ht)).1
  change ‖D₂‖ ≤ G at hD₂
  have hsplit : C.parent y t - C.parent x t - D₂ (D₁ q) =
      (U₂ (C.bridgePhase y) t - U₂ (C.bridgePhase x) t - D₂ w) + D₂ (w - D₁ q) := by
    rw [map_sub D₂ w (D₁ q)]
    change U₂ _ t - U₂ _ t - _ = _
    generalize D₂ w = v
    generalize D₂ (D₁ q) = r
    abel
  calc
    _ ≤ ‖C.parent y t - C.parent x t - D₂ (D₁ q)‖ := by
      rw [he]
      exact le_max_left .. 
    _ ≤ L * ‖w‖ ^ 2 + G * (L * ‖y - x‖ ^ 2) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add h₂ (((D₂.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hD₂ (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left h₁ hG)))
    _ ≤ L * (G ^ 2 + G) * ‖y - x‖ ^ 2 := by
      calc
        _ ≤ L * (G * ‖y - x‖) ^ 2 + G * (L * ‖y - x‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwl 2) hL) le_rfl
        _ = _ := by ring

private noncomputable def cutBlock (M P : R3 →L[ℝ] R3) : PhasePoint →L[ℝ] PhasePoint :=
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  let snd := ContinuousLinearMap.snd ℝ R3 R3
  (M.comp fst).prod (P.comp fst + snd)

private theorem cutBlock_det (M P : R3 →L[ℝ] R3) : (cutBlock M P).det = M.det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  simp only [ContinuousLinearMap.det]
  rw [← LinearMap.det_toMatrix (b.prod b), LinearMap.toMatrix_prod_eq_fromBlocks]
  have h₁ : LinearMap.fst ℝ R3 R3 ∘ₗ (cutBlock M P).toLinearMap ∘ₗ LinearMap.inl ℝ R3 R3 =
      M.toLinearMap := by ext x i; rfl
  have h₂ : LinearMap.fst ℝ R3 R3 ∘ₗ (cutBlock M P).toLinearMap ∘ₗ LinearMap.inr ℝ R3 R3 =
      0 := by ext x i; simp [cutBlock]
  have h₃ : LinearMap.snd ℝ R3 R3 ∘ₗ (cutBlock M P).toLinearMap ∘ₗ LinearMap.inr ℝ R3 R3 =
      LinearMap.id := by ext x i; simp [cutBlock]
  rw [h₁, h₂, h₃, map_zero, LinearMap.toMatrix_id, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one, LinearMap.det_toMatrix]

/-- Actual velocity-to-phase Jacobian at the second pin and after
transport to time zero. -/
theorem cut_jacobian {t : ℝ} (ht : t ∈ Icc a b) (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (w : PhasePoint) (M P : R3 →L[ℝ] R3)
    (hM : HasFDerivAt (fun u => (C.parent u t).1) M w.1)
    (hP : HasFDerivAt (fun u => (C.parent u t).2) P w.1) :
    ∃ D : PhasePoint →L[ℝ] PhasePoint, HasFDerivAt (C.cut ht) D w ∧ |D.det| = |M.det| := by
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  let snd := ContinuousLinearMap.snd ℝ R3 R3
  have hfirst := (hM.comp w fst.hasFDerivAt).add_const C.exitPositionOffset
  have hsecond := (hP.comp w fst.hasFDerivAt).add
    (snd.hasFDerivAt : HasFDerivAt (fun z : PhasePoint => z.2) snd w)
  obtain ⟨V, hV, hv⟩ := B.flow_det ht h0 C.exitForce_int hSym (C.secondPhase t w)
  refine ⟨V.comp (cutBlock M P), hV.comp w (hfirst.prodMk hsecond), ?_⟩
  change |(V.toLinearMap.comp (cutBlock M P).toLinearMap).det| = _
  rw [LinearMap.det_comp, abs_mul]
  change |V.det| * |(cutBlock M P).det| = _
  rw [hv, one_mul, cutBlock_det]

theorem cut_measurable {t : ℝ} (ht : t ∈ Icc a b) (h0 : 0 ∈ Icc a b) :
    Measurable (C.cut ht) := by
  have hs : Measurable C.firstPhase :=
    measurable_const.prodMk (measurable_const.add measurable_id)
  have hb : Measurable C.bridgePhase :=
    ((B.flow_measurable C.entryTime_mem C.bridgeTime_mem C.firstForce_int).comp hs).add measurable_const
  have hp : Measurable (fun u => C.parent u t) :=
    (B.flow_measurable C.bridgeTime_mem ht C.bridgeForce_int).comp hb
  exact (B.flow_measurable ht h0 C.exitForce_int).comp
    (((hp.fst.comp measurable_fst).add measurable_const).prodMk ((hp.snd.comp measurable_fst).add measurable_snd))

/-- Apply the good-chart density estimate to the actual cut, with the
position derivative and Taylor bounds on the first-velocity charts. -/
theorem cut_good_density {t : ℝ} (ht : t ∈ Icc a b) (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    {δ A C₀ L ρ : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hsmall : L * ρ < δ)
    {S : Set PhasePoint} (hS : MeasurableSet S) {n : ℕ} (charts : Fin n → Set R3)
    (hcharts : ∀ i, MeasurableSet (charts i))
    (hcover : ∀ w ∈ S, w.1 ∈ ⋃ i, charts i)
    (hdiam : ∀ i, ∀ x ∈ charts i, ∀ y ∈ charts i, ‖y - x‖ ≤ ρ)
    (M P : R3 → R3 →L[ℝ] R3)
    (hM : ∀ x, HasFDerivAt (fun u => (C.parent u t).1) (M x) x)
    (hP : ∀ x, HasFDerivAt (fun u => (C.parent u t).2) (P x) x)
    (hDet : ∀ w ∈ S, δ ^ 3 ≤ |(M w.1).det|)
    (hExp : ∀ w ∈ S, ∀ v, δ * ‖v‖ ≤ ‖M w.1 v‖)
    (hTaylor : ∀ x y, ‖(C.parent y t).1 - (C.parent x t).1 - M x (y - x)‖ ≤ L * ‖y - x‖ ^ 2)
    (hvel : ∀ w ∈ S, δ ≤ ‖w.1‖ ∧ δ ≤ ‖w.2‖)
    (hcount : (n : ℝ) ≤ C₀ * (δ ^ 3)⁻¹) :
    Measure.map (C.cut ht) ((volume.restrict S).withDensity
      (fun x => ENNReal.ofReal (A * ‖x.1‖⁻¹ * ‖x.2‖⁻¹))) ≤
      ENNReal.ofReal (C₀ * A * (δ ^ 8)⁻¹) • volume := by
  classical
  choose D hD hd using fun w => C.cut_jacobian ht h0 hSym w (M w.1) (P w.1) (hM _) (hP _)
  refine roughCut_good_velocity_density hδ hA (fun i => Prod.fst ⁻¹' charts i)
    (C.cut_measurable ht h0) hS (fun i => measurable_fst (hcharts i)) ?_
    (fun w _ => (hD w).hasFDerivWithinAt) ?_
    (fun w hw => (hd w).symm ▸ hDet w hw) hvel hcount
  · intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover w hw)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · intro i x hx y hy he
    have hp := B.flow_injective ht h0 C.exitForce_int he
    have hpos := congrArg Prod.fst hp
    have hpos' : (C.parent x.1 t).1 = (C.parent y.1 t).1 := add_right_cancel hpos
    have hInj := roughCut_position_injective (A := {u | u ∈ charts i ∧ ∃ v, (u,v) ∈ S})
      (d := δ) hδ hL hsmall (fun u hu v hv => hdiam i u hu.1 v hv.1)
      (fun u hu => by obtain ⟨v,hv⟩ := hu.2; exact hExp (u,v) hv)
      (fun u _ v _ => hTaylor u v)
    have h₁ := hInj (show x.1 ∈ _ from ⟨hx.2, x.2, hx.1⟩)
      (show y.1 ∈ _ from ⟨hy.2, y.2, hy.1⟩) hpos'
    have h₂ := congrArg Prod.snd hp
    change (C.parent x.1 t).2 + x.2 = (C.parent y.1 t).2 + y.2 at h₂
    rw [h₁] at h₂
    exact Prod.ext h₁ (add_left_cancel h₂)

end RoughActualCut
end CoulombR3.Section2
