import CoulombR3.Section3.SpeedImpulse
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

variable (Y₀ : RoughLeg (Kick.span B) L.value 0)
lemma residual (u : Bound B P i₀ W) (x : w.Prefixes B A P)
    (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    ‖(P.v i₀ t₁-Y₀.v t₁) - (P.v i₀ s-Y₀.v s) - ∫ r in s..t₁, gapF P i₀ Y₀ r‖ ≤
      2 * W := by
  have fit := (prefix_info x.first).2.2.2
  have sub := to_span fit
  have b := Y₀.field_integrable _ (sub hs) _ (sub ht)
  have d := (fc (physical x.first) fit i₀).mono (uIcc_subset_Icc hs ht)
  have eq := Y₀.v_equation _ (sub hs) _ (sub ht)
  simp only [Pi.zero_apply,add_zero] at eq
  unfold gapF
  rw [intervalIntegral.integral_sub d.intervalIntegrable b]
  convert u.increment x hs ht using 2
  rw [sub_sub_sub_comm (P.v _ _),eq]
  abel

lemma advance (a : Kick.Field B L) (u : Bound B P i₀ W) (x : w.Prefixes B A P)
    (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    Kick.delta P i₀ Y₀ t₁ ≤ Real.exp (Restoration.rate B * |t₁-s|) *
      (Kick.delta P i₀ Y₀ s + 2*W) := by
  have fit := (prefix_info x.first).2.2.2
  have sub := to_span fit
  have c := physical x.first
  have vx : ContinuousOn (P.v i₀) (Icc 0 P.t₁) := by rw [←c.zero]; exact P.hv_cont _
  have vy := Y₀.continuous_v.mono sub
  have ec : ContinuousOn (Kick.delta P i₀ Y₀) (Icc 0 P.t₁) :=
    ((one_x c i₀).sub (Y₀.continuous_x.mono sub)).norm.add (vx.sub vy).norm
  rw [mul_comm]
  refine rough_gronwall_unordered hs (rate_nn B)
    (add_nonneg (delta_nn ..) (mul_nonneg (by norm_num) (u.nonneg c))) ec ?_ _ ht
  intro t h
  have arc := (uIoc_subset_uIcc (a:=s) (b:=t)).trans (uIcc_subset_Icc hs h)
  have g : IntervalIntegrable (gapF P i₀ Y₀) volume s t :=
    ((fc c fit i₀).mono (uIcc_subset_Icc hs h)).intervalIntegrable.sub
      (Y₀.field_integrable _ (sub hs) _ (sub h))
  have j := intervalIntegrable_iff.mp g.norm
  have k := ((vx.sub vy).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have v := (ec.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  simp only [Pi.sub_apply] at k
  have b : (∫ r in Set.uIoc s t, ‖P.v i₀ r - Y₀.v r‖) + (∫ r in Set.uIoc s t, ‖gapF P i₀ Y₀ r‖) ≤
      ∫ r in Set.uIoc s t, Restoration.rate B * Kick.delta P i₀ Y₀ r := by
    rw [←integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro r hr
    have z := arc hr
    have l : ‖gapF P i₀ Y₀ r‖ ≤ B.L0*‖P.x i₀ r-Y₀.x r‖ := by
      rw [gapF,a.pos _ ⟨z.1,z.2.trans fit⟩]
      exact B.hE_lip_global _ _ _
    simp only [Pi.add_apply,Kick.delta,Restoration.rate]
    linarith only [l,norm_nonneg (P.x i₀ r-Y₀.x r),mul_nonneg B.hL0 (norm_nonneg (P.v i₀ r-Y₀.v r))]
  have d := diff_increment vx vy hs h
    (P.hx_int i₀ s (c.zero.symm ▸ hs) t (c.zero.symm ▸ h))
    (Y₀.x_equation _ (sub hs) _ (sub h))
  have e := residual Y₀ u x hs h
  have r := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  unfold Kick.delta at *
  linarith only [d,r,b,norm_le_norm_sub_add (P.v i₀ t-Y₀.v t) (P.v i₀ s-Y₀.v s)]

lemma negative_v (a : Kick.Field B L) 
    (hs : s ∈ span B) (z : s ≤ 0) : Y₀.v s = Y₀.v 0 := by
  have y : (∫ r in s..(0:ℝ), L.value r (Y₀.x r) + (0 : ℝ → R3) r) = ∫ _ in s..(0:ℝ), (0:R3) := by
    apply intervalIntegral.integral_congr_Ioo_of_le z
    intro t ht
    simp only [a.neg _ ht.2,Pi.zero_apply,add_zero]
  rw [←Y₀.v_equation s hs 0 (zero B),intervalIntegral.integral_zero] at y
  exact (sub_eq_zero.mp y).symm

lemma free_leg (a : Kick.Field B L) 
    (hs : s ∈ span B) : path Y₀ s = castPin s (path Y₀ (pin s)) := by
  rcases le_total 0 s with y|y
  · simp [pin,max_eq_left y,castPin,min_eq_right y,path]
  have j : (∫ r in s..(0:ℝ), Y₀.v r) = (∫ _ in s..(0:ℝ), Y₀.v 0) :=
    intervalIntegral.integral_congr (by
      intro t ht
      exact negative_v Y₀ a (uIcc_subset_Icc hs (zero B) ht) (ht.2.trans (max_le y le_rfl)))
  rw [←Y₀.x_equation _ hs _ (zero B),intervalIntegral.integral_const,zero_sub,neg_smul] at j
  simp only [path,pin,castPin,max_eq_right y,min_eq_left y,negative_v Y₀ a hs y]
  exact Prod.ext (by change Y₀.x s = _; rw [sub_eq_iff_eq_add] at j; rw [j]; abel_nf) rfl


end
end CoulombR3.Section3.VelocityTest
