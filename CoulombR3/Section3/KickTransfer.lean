import CoulombR3.Section3.KickResidual
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}
variable {L : RoughSpatialField} {f : ℝ → R3}
    {t₁ r : ℝ} {i₀ : Fin n}

variable (Y₀ : RoughLeg (span B) L.value f)

lemma delta_nn (P : GroupSystem n) (i : Fin n) (s : ℝ) :
    0 ≤ delta P i Y₀ s := by unfold delta; positivity

lemma advance (a : Field B L) (u : Signal B P A C i₀ f) (x : w.Prefixes B A P)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (ap : 0 < A)
    (m : Accurate w B A P) (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    delta P i₀ Y₀ t₁ ≤ Real.exp (Restoration.rate B * |t₁-s|) *
      (delta P i₀ Y₀ s + 2*cost w n) := by
  have fit := (prefix_info x.first).2.2.2
  have sub := to_span fit
  have c := physical x.first
  have vx : ContinuousOn (P.v i₀) (Icc 0 P.t₁) := by rw [←c.zero]; exact P.hv_cont _
  have vy := Y₀.continuous_v.mono sub
  have ec : ContinuousOn (delta P i₀ Y₀) (Icc 0 P.t₁) :=
    ((one_x c i₀).sub (Y₀.continuous_x.mono sub)).norm.add (vx.sub vy).norm
  rw [mul_comm]
  refine rough_gronwall_unordered hs (rate_nn B)
    (add_nonneg (delta_nn ..) (by positivity [cost_nn w n])) ec ?_ _ ht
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
      ∫ r in Set.uIoc s t, Restoration.rate B * delta P i₀ Y₀ r := by
    rw [←integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro r hr
    have z := arc hr
    have l : ‖gapF P i₀ Y₀ r‖ ≤ B.L0*‖P.x i₀ r-Y₀.x r‖ := by
      rw [gapF,a.pos _ ⟨z.1,z.2.trans fit⟩]
      exact B.hE_lip_global _ _ _
    simp only [Pi.add_apply,delta,Restoration.rate]
    linarith only [l,norm_nonneg (P.x i₀ r-Y₀.x r),mul_nonneg B.hL0 (norm_nonneg (P.v i₀ r-Y₀.v r))]
  have d := diff_increment vx vy hs h
    (P.hx_int i₀ s (c.zero.symm ▸ hs) t (c.zero.symm ▸ h))
    (Y₀.x_equation _ (sub hs) _ (sub h))
  have e := residual Y₀ u x hn hc ap m hs h
  have r := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  unfold delta at *
  linarith only [d,r,b,norm_le_norm_sub_add (P.v i₀ t-Y₀.v t) (P.v i₀ s-Y₀.v s)]

end Kick

end
end CoulombR3.Section3.TreeVolume
