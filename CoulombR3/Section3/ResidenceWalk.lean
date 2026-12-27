import CoulombR3.Section3.ResidenceMotion
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Anchor
lemma moves_cast (c : ContinuousOn X (Kick.span B))
    (pos : ∀ t ∈ Icc 0 B.T, X t = Y t)
    (der : ∀ t ∈ Icc 0 B.T, HasDerivAt (fun u => (Y u).1) (Y t).2 t)
    (neg : ∀ t ≤ 0, X t = Restoration.castPin t (Y 0)) :
    Moves B X := by
  refine ⟨c,?_⟩
  intro t ht
  have a : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.hT.le⟩
  rw [pos 0 a]
  rcases le_total 0 t with h|h
  · have m : uIcc 0 t ⊆ Icc 0 B.T := uIcc_subset_Icc a ⟨h,ht.2⟩
    rw [pos t ⟨h,ht.2⟩]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun r => (Y r).1)
      (fun u hu => by rw [pos u (m hu)];exact der u (m hu))
      (c.snd.mono (uIcc_subset_Icc (Kick.zero B) ht)).intervalIntegrable).symm
  have v : (∫ s in (0:ℝ)..t, (X s).2) = ∫ _s in (0:ℝ)..t, (Y 0).2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    have b := (show u ≤ 0 by rw [uIcc_of_ge h] at hu; exact hu.2)
    dsimp only
    rw [neg u b]
    rfl
  rw [v,neg t h,intervalIntegral.integral_const,sub_zero]
  simp [Restoration.castPin,min_eq_left h]

lemma coupled (B : ExtendedBackground) (pn : 0 < N) (R s : ℝ) (z : Pair) :
    Moves B (fun t => (follow B N R s z t).1) ∧
      Moves B (fun t => (follow B N R s z t).2) := by
  have c : Continuous (follow B N R s z) :=
    (follow_cont B N R).comp (f:=fun t : ℝ => ((s,z),t))
      (continuous_const.prodMk continuous_id)
  have g t (ht : t ≤ 0) :
      follow B N R s z t = (Restoration.castPin t (Anchor.run B N R s z 0).1,
        Restoration.castPin t (Anchor.run B N R s z 0).2) := by
    rw [follow_at (ht.trans B.hT.le)]
    simp only [pin,max_eq_right ht ]
  exact ⟨moves_cast (Y:=fun t => (Anchor.run B N R s z t).1) c.fst.continuousOn
      (fun t ht => congrArg Prod.fst (follow_eq ht _ _ _ _))
      (fun t ht => (OneChord.Pivot.run_deriv pn ht R s z).1)
      (fun t ht => congrArg Prod.fst (g t ht)),
    moves_cast (Y:=fun t => (Anchor.run B N R s z t).2) c.snd.continuousOn
      (fun t ht => congrArg Prod.snd (follow_eq ht _ _ _ _))
      (fun t ht => (OneChord.Pivot.run_deriv pn ht R s z).2)
      (fun t ht => congrArg Prod.snd (g t ht))⟩

end Residence

end
end CoulombR3.Section3.TwoChords
