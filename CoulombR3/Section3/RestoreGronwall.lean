import CoulombR3.Section3.RestoreUniform
import CoulombR3.Section2.RoughIntegralFlow
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

variable {i₀ j₀ l : Fin n} {s t₀ u : ℝ}

def rate (B : ExtendedBackground) := 1+B.L0
lemma rate_nn (B : ExtendedBackground) : 0 ≤ rate B := add_nonneg zero_le_one B.hL0
lemma phase_nn (P Q : GroupSystem n) (i : Fin n) (s : ℝ) : 0 ≤ err P Q i s := by
  unfold err; positivity
lemma err_c (T : Twin P Q) (i) : ContinuousOn (err P Q i) (common P Q) :=
  (xc T i).norm.add (vc T i).norm

theorem transfer (T : Twin P Q) (fit : duration P Q ≤ B.T)
    (p : 0 ≤ D) (h : Residual B P Q H D) (x : H.verts)
    (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) :
    err P Q x t₀ ≤ Real.exp (rate B*|t₀-s|)*(err P Q x s + D) := by
  rw [mul_comm]
  refine rough_gronwall_unordered hs (rate_nn B) (add_nonneg (phase_nn ..) p)
    (err_c T x) ?_ t₀ ht
  intro u hu
  have arc := (uIoc_subset_uIcc (a:=s) (b:=u)).trans (uIcc_subset_Icc hs hu)
  have j := ((bg_cont T fit x).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have k := ((vc T x).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have v := ((err_c T x).integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have y : (∫ r in Set.uIoc s u, ‖dv P Q x r‖) + (∫ r in Set.uIoc s u, ‖bg B P Q x r‖) ≤
      ∫ r in Set.uIoc s u, rate B * err P Q x r := by
    rw [← integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro r _
    have l : ‖bg B P Q x r‖ ≤ B.L0*‖dx P Q x r‖ := B.hE_lip_global r _ _
    simp only [Pi.add_apply,err,rate]
    linarith only [l,norm_nonneg (dx P Q x r),mul_nonneg B.hL0 (norm_nonneg (dv P Q x r))]
  have m : ‖dx P Q x u-dx P Q x s‖ ≤ ∫ r in Set.uIoc s u, ‖dv P Q x r‖ := by
    rw [move T _ hs hu]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have e := h x s hs u hu
  unfold resid at e
  have b := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  unfold err at *
  linarith only [m,b,y,norm_le_norm_sub_add (dx P Q x u) (dx P Q x s),
    norm_le_norm_sub_add (dv P Q x u) (dv P Q x s)]

end
end CoulombR3.Section3.Restoration
