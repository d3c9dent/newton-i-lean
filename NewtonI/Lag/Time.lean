-- Adapted from CoulombR3/Section3/LagTime.lean for the attractive comparison field.
import NewtonI.Lag.Peak
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Lag
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section3.Lag TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : Coarse.Kit} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

variable (g : Scales C p q) (hr : 0 ≤ R) (ok : ∀ i, τ i ∈ B.interval)
    (d₁ : 0 < gap c τ i)

lemma kernel_integral (pd : 0 < D) (pa : 0 < a) (h : 0 ≤ W) (t : ℝ) :
    ∫⁻ s : ℝ, kernel W D a (t-s) ≤ ENNReal.ofReal (W/D^2) := by
  unfold kernel
  simp_rw [ENNReal.ofReal_mul (mul_nonneg h (sq_nonneg a))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (lintegral_inv_add_abs_pow_three_le (mul_pos pd pa) t)).trans_eq ?_
  rw [←ENNReal.ofReal_mul (mul_nonneg h (sq_nonneg a))]
  congr 1;field_simp

def timePrice (B : Coarse.Kit) (W C D : ℝ) (n : ℕ) :=
  (W / D^2 * (2*C*D)^(n-2)) * (B.T - -B.Tbar)

lemma time_cost {f : (V → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (pd : 0 < D) (pa : 0 < a) (cw : 0 ≤ W) (cp : 0 < C) (ne : j ≠ i)
    (supp : ∀ τ, f τ ≠ 0 → window B C D τ)
    (cost : ∀ τ, f τ ≤ kernel W D a (τ i-τ j)) :
    ∫⁻ τ, f τ ≤ ENNReal.ofReal (timePrice B W C D (Fintype.card V)) := by
  let Y := B.interval
  let w := ENNReal.ofReal (W/D^2) * ENNReal.ofReal (2*C*D)^(Fintype.card V-2)
  have h : w * volume Y = ENNReal.ofReal (timePrice B W C D (Fintype.card V)) := by
    rw [show volume Y = ENNReal.ofReal (B.T - -B.Tbar) from Real.volume_Icc]
    unfold w timePrice
    rw [←ENNReal.ofReal_pow (by positivity : 0 ≤ 2*C*D),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  change (∫⁻ τ, f τ ∂Measure.pi fun _ : V => (volume : Measure ℝ)) ≤ _
  rw [lintegral_eq_lmarginal_univ 0,lmarginal_erase f hf (Finset.mem_univ i),←h,
    ←lintegral_indicator_const (show MeasurableSet Y from measurableSet_Icc)]
  apply lintegral_mono
  intro t
  let b := update (0 : V → ℝ) i t
  let S := fun _ : V => Icc (t-C*D) (t+C*D)
  have m : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have ep (τ : V → ℝ) (g : ∀ k ∉ Finset.univ.erase i, τ k = b k) : τ i = t :=
    (g i (by simp)).trans (update_self ..)
  refine (slice_box _ _ b S m (fun _ _ => measurableSet_Icc) hf (K:=Y.indicator
    (fun _ => ENNReal.ofReal (W/D^2)) t) ?_ ?_).trans_eq ?_
  · intro τ h nz k _
    have l := (supp τ nz).2.2 k i
    rw [ep _ h,abs_le] at l
    exact ⟨by linarith,by linarith⟩
  · intro τ h
    by_cases q : t ∈ Y
    · rw [indicator_of_mem q]
      refine le_trans (lintegral_mono fun s => ?_) (kernel_integral pd pa cw t)
      have u := cost (update τ j s)
      rwa [update_of_ne ne.symm,update_self,ep _ h] at u
    rw [indicator_of_notMem q]
    have a (s : ℝ) : f (update τ j s) = 0 := by
      by_contra v
      have k := (supp _ v).1 i
      rw [update_of_ne ne.symm,ep _ h] at k
      exact q k
    simp [a]
  · have v (x : V) : volume (S x) = ENNReal.ofReal (2*C*D) := by
      unfold S;rw [Real.volume_Icc];congr 1;ring
    simp only [v,Finset.prod_const,Finset.card_erase_of_mem m,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    by_cases a : t ∈ Y <;> simp [a,w,show Fintype.card V-1-1=Fintype.card V-2 by omega]

end
end NewtonI.Lag
