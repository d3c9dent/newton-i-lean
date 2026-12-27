import NewtonI.Rough.LocalLong
import NewtonI.Rough.LongRoom

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

universe u
open CoulombR3.Section2.RoughCutLayout
set_option maxHeartbeats 2300000 in
theorem long_one {a b T R C A q : ℝ} (B : RoughSpatialField)
    (h0 : 0 ∈ Icc a b) (hTb : T ≤ b) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hNeg : ∀ t ∈ interior (Icc a 0), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hPos : ∀ t ∈ interior (Icc 0 b), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) 
    {N Λ : ℝ} (room : Room N Λ B a b) (rΛ : R ≤ Λ) (cΛ : C ≤ Λ)
    (dΛ : A * Real.log N ^ q ≤ Λ) (qΛ : (volume Q).toReal ≤ Λ^30)
    (hhΛ : (rough_actual_bad_time_fiber h0 hSym).choose ≤ Λ) :
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let D := A * Real.log N ^ q
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
      [DecidableRel U.Adj] (root v w : V),
    (∀ x, x ∈ (treePath U hU root v).support ∨ x ∈ (treePath U hU root w).support) →
    ∀ (hard : SimpleGraph V), (∀ {v x y : V}, hard.Adj v x → hard.Adj v y → x = y) →
    ∀ (g : (V → RoughPin) → RoughVertexForces V a b) (z : PhasePoint)
      (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (free : V → Prop) [DecidablePred free],
    (∀ x, ¬ free x → ∀ y ∈ (treePath U hU root x).support, ¬ free y) →
    8 ≤ (treePath U hU v w).edges.countP (roughExteriorEdge free) →
    ∀ (m : V → Measure R3) [∀ x, IsProbabilityMeasure (m x)],
    (∀ x (hx : 0 < U.dist root x), ¬ hard.Adj (treeParent U hU root x hx) x → free x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc a b)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    (∀ p q, (∀ x (hx : 0 < U.dist root x), hard.Adj (treeParent U hU root x hx) x → p x = q x) →
      g p = g q) →
    ∀ M : ℝ≥0∞, 1 ≤ M → (∀ x, ν x univ ≤ M) →
    ∀ E : Set (V → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, free x → (p x).1 ∈ Icc a b ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let X := fun x (t : Icc a b) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest U hU root (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(X x t).2‖ ≤ C) ∧
      ∃ t : Icc 0 T, let t' : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hTb⟩
        ‖(X v t').1 - (X w t').1‖ ≤ η) →
    let J := M ^ Fintype.card V
    Measure.pi ν E ≤ 2 * ENNReal.ofReal (N ^ (-double)) * J * J * J := by
  classical
  let Kb := (bad_frame B h0 hR hSym hNeg hPos).choose
  let c := Real.exp (max 1 B.lip * (b-a))
  let l := B.remainder * (b-a) * Real.exp (3 * max 1 B.lip * (b-a)) * (c^2+c)
  let F := (12 * R * (1+l)+1)^3
  let P := (T+C)*(1+2*C)^3*C^3*unitBallVolumeR3^2*C^2
  have hab := sub_nonneg.mpr (h0.1.trans h0.2)
  have hl : 0 ≤ l := by
    have := B.remainder_nonneg
    unfold l c
    positivity
  have hF : 1 ≤ F := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hp : 0 ≤ P := by unfold P; positivity
  have hKb : Kb < ⊤ := (bad_frame B h0 hR hSym hNeg hPos).choose_spec.1
  have leak : Kb.toReal ≤ Λ^30 := by
    unfold Kb
    rw [(bad_frame B h0 hR hSym hNeg hPos).choose_spec.2.1]
    exact room.bad h0 hR rΛ (rough_actual_bad_time_fiber h0 hSym).choose_spec.1 hhΛ
  have hcost := long_price room.toLarge A q F P hA hq hF hp Kb _ (ENNReal.ofReal (b-a)^2)
    hKb hQfin (by finiteness) dΛ (room.phase h0 hR rΛ) (room.hit h0 hT hTb hC cΛ)
      leak qΛ (room.duration h0)
  have hN := room.toLarge.ge
  intro δ η D V _ _ U hU _ root v w span hard matchH g z ν _ free _ closed count m _ dom
    localG M hm mass E he support dyn J
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hδ : 0 < δ := Real.rpow_pos_of_pos hn _
  have hδ1 : δ ≤ 1 := by
    simpa [δ,roughDelta] using Real.rpow_le_rpow_of_exponent_le hN
      (show -(1/3000 : ℝ) ≤ 0 by norm_num)
  have hη : 0 < η := mul_pos hC (Real.rpow_pos_of_pos hδ _)
  have hη1 : η ≤ C := mul_le_of_le_one_right hC.le (Real.rpow_le_one hδ.le hδ1 (by norm_num))
  have hD : 0 ≤ D := mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg (Real.log_nonneg hN) _)
  have hgood : ENNReal.ofReal ((T+η)*(1+2*C)^3*C^3*unitBallVolumeR3^2*η^2) ≤
      ENNReal.ofReal (P*(δ ^ (150 : ℝ))^2) := by
    apply ENNReal.ofReal_le_ofReal
    unfold P
    rw [mul_assoc _ (C^2),← mul_pow]
    change _ ≤ (T+C)*(1+2*C)^3*C^3*unitBallVolumeR3^2*η^2
    gcongr
  let P₀ := ENNReal.ofReal (N ^ (-double))
  have small : ENNReal.ofReal (δ^(1/2:ℝ)) ≤ P₀ := by
    apply ENNReal.ofReal_le_ofReal
    unfold δ roughDelta
    rw [← Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [double,roughD0])
  have hbad := (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 5)).trans (hcost.1.trans small)
  let W := RoughGoodCutData.phaseWeight B (a := a) (b := b) R δ (D*D)
  let τ := ENNReal.ofReal (b-a)^2
  let Z := max 1 W * max 1 (volume Q) * max 1 τ
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..)) (le_max_left ..)
  have hW : W*τ ≤ Z^5 := by
    refine le_trans (b := Z) ?_ ?_
    · exact mul_le_mul' ((le_max_right ..).trans (le_mul_of_one_le_right' (le_max_left ..)))
        (le_max_right ..)
    simpa using pow_le_pow_right₀ hZ (show 1 ≤ 5 by decide)
  have hpay := (mul_le_mul' hgood hW).trans (hcost.2.trans small)
  rw [← mul_assoc,mul_comm _ W] at hpay
  rw [roughPi_apply_sections ν free he]
  refine le_trans (lintegral_mono (g := fun _ => 2*P₀*J*J) ?_) ?_
  · intro fixed
    refine (fixed_chord U hU root v w span hard matchH B g h0 z
      hSym hNeg hPos hR hδ hδ1 hTb hT hη hC.le ν free fixed closed count m D hD
      (fun {x} hx => dom x hx) hQ hQfin he localG M hm mass support dyn).trans ?_
    rw [two_mul P₀]
    exact mul_le_mul' (mul_le_mul' (add_le_add hbad hpay) le_rfl) le_rfl
  · rw [lintegral_const,Measure.pi_univ]
    apply mul_le_mul' le_rfl
    refine (Finset.prod_le_prod' (fun x _ => mass x.val)).trans ?_
    rw [Finset.prod_const,Finset.card_univ]
    exact pow_le_pow_right₀ hm (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
end
end NewtonI.Rough
