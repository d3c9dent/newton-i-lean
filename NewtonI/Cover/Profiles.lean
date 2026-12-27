import NewtonI.Cover.Pivot

/-! Explicit Borel choices in Proposition (p:binarytransfer).
For the ordered terms the amplification factors telescope exactly. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI.Cover.Family
open Tube Binary Pair Transfer
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 8192
variable (A : Family) {x : Two} {B s t u : ℝ}

def amp (B : ℝ) (x : Two) :=
  if A.escape x then Transfer.D A.b (A.pivot x) (A.H+B) else fun _ _ => 1

lemma amp_meas (B : ℝ) :
    Measurable (fun z : Two × ℝ × ℝ => A.amp B z.1 z.2.1 z.2.2) := by
  have he : MeasurableSet {z : Two × ℝ × ℝ | A.escape z.1} :=
    A.escape_meas.preimage measurable_fst
  have ht : Measurable (fun z : Two × ℝ × ℝ => A.pivot z.1) := A.pivot_meas.comp measurable_fst
  have h₁ : Measurable (fun z : Two × ℝ × ℝ => z.2.1) := measurable_snd.fst
  have h₂ : Measurable (fun z : Two × ℝ × ℝ => z.2.2) := measurable_snd.snd
  have hm {f : Two × ℝ × ℝ → ℝ} (hf : Measurable f) :
      Measurable (fun z => major (cutoff A.b) (A.pivot z.1) (amplitude (A.H+B)) (f z)) := by
    unfold major Transfer.weight Transfer.gauge
    exact ((measurable_const.add ((hf.sub ht).max measurable_const)).div
      (measurable_const.add ((ht.sub hf).max measurable_const))).pow_const _
  simp only [amp,ite_apply]
  exact Measurable.ite he ((hm (h₁.max h₂)).div (hm (h₁.min h₂))) measurable_const

lemma amp_mul (h : u ∈ uIcc s t) :
    A.amp B x s u * A.amp B x u t = A.amp B x s t := by
  unfold amp
  split
  · exact gain_mul (major_pos (cutoff_pos A.large) _ _) h
  · exact one_mul _

lemma amp_mono {s' t' : ℝ} (h : uIcc s' t' ⊆ uIcc s t) :
    A.amp B x s' t' ≤ A.amp B x s t := by
  unfold amp
  split
  · exact factor_mono (cutoff_pos A.large) h
  · exact le_rfl

theorem profile (hx : x ∈ A.valid) (hB : 0 ≤ B) :
    ∃ P : Profile A.T A.b (responseConstant A.T A.H B) (responsePower A.T A.H B),
    P.Ω = A.Ω x ∧ P.amp = A.amp B x ∧ Robust P (A.model x hx).system B :=
  Setup.signed_transfer_at A.field.toGradient (A.survives hx) (A.orbit hx)
    (A.pivot x) (A.envelope hx) A.large hB

theorem cell_profile (hx : x ∈ A.valid) {y : Two} (hy : y ∈ A.valid) (he : A.key x = A.key y) :
    ∀ u ∈ A.I, A.Ω x u ≤ 4*A.Ω y u ∧ A.Ω y u ≤ 4*A.Ω x u :=
  fun _ hu => ⟨A.omega_compare hx hy he hu,A.omega_compare hy hx he.symm hu⟩

end
end NewtonI.Cover.Family
