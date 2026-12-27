import CoulombR3.Section3.PlainIntegrate
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

open Section2.Particles Diagonal Orbit TreeVolume Repeat
variable {P : X → GroupSystem n} {B : ExtendedBackground} {U : Calibration}
  {p : LocalTestParams} {A d : ℝ} {t : X → ℝ} {j : Sym2 (Fin n)}

variable {e : (x : X) → LocalEdge (P x)}

namespace Paths
variable (h : Paths B P)
include h

lemma number : Measurable fun x => (P x).N := by
  simp only [fun x => (h.flow x).size]; exact measurable_const

lemma clamped (m : Measurable t) : Measurable fun x => clampAt 0 (P x).t₁ (t x) :=
  (m.max measurable_const).min h.stop

lemma caliper (u : Fixed e) (m : Measurable t) :
    Measurable fun x => scaleAt (e x) (t x) := by
  obtain ⟨i,j,l,r⟩ := u
  simp only [scaleAt,l,r]
  have v x := clamp_mem (h.nn x) (t x)
  exact (h.dist i j (h.clamped m) v).mul (h.scale i j (h.clamped m) v)

lemma dmass (u : Fixed e) {s : X → Set ℝ} (ms : MeasurableSet {z : X × ℝ | z.2 ∈ s z.1}) :
    Measurable fun x => ((e x).dStar B.Tbar).real (s x) := by
  have a := h.initial_band u
  obtain ⟨i,j,l,r⟩ := u
  simp only [LocalEdge.dStar,GroupSystem.pulseDStarMeasure,l,r,measureReal_def]
  simp only [l,r] at a
  have v x : (0:ℝ) ∈ Icc 0 (P x).t₁ := ⟨le_rfl,h.nn x⟩
  apply Measurable.ennreal_toReal
  apply borel_pulse a ((h.number.mul ((h.dist i j measurable_const v).pow_const 2)).mul
    (h.scale i j measurable_const v)).inv h.stop _ _ ms
  let z := h.along (Prod.fst (β:=ℝ)) measurable_fst
  exact (z.number.mul ((z.dist i j (z.clamped measurable_snd)
    (fun _ => clamp_mem (h.nn _) _)).pow_const 3)).inv

lemma positive_rate (i j : Fin n) (m : Measurable t)
    (v : ∀ x, t x ∈ Icc 0 (P x).t₁) :
    Measurable fun x => (P x).pulseWeightDensity i j B.T (t x) := by
  have a := h.dist i j m v
  have u := h.scale i j m v
  have l : Measurable fun x => blockLen B.T (P x).N := by
    simp only [fun x => (h.flow x).size]; exact measurable_const
  exact (l.inv.mul (h.number.mul (a.pow_const 2)).inv).add
    (((measurable_const.add u.log.abs).pow_const 2).div ((h.number.mul (a.pow_const 3)).mul u))

lemma pulseMass (u : Fixed e) (A : ℝ) {s : X → Set ℝ}
    (ms : MeasurableSet {z : X × ℝ | z.2 ∈ s z.1}) :
    Measurable fun x => (lawOf B A (e x)).real (s x) := by
  have a := h.initial_band u
  obtain ⟨i,j,l,r⟩ := u
  simp only [lawOf,LocalEdge.omega,GroupSystem.pulseWeightMeasure,l,r,measureReal_def,
    smul_apply,smul_eq_mul]
  simp only [l,r] at a
  have v x : (0:ℝ) ∈ Icc 0 (P x).t₁ := ⟨le_rfl,h.nn x⟩
  apply Measurable.ennreal_toReal
  refine (measurable_const.mul h.number.log).inv.ennreal_ofReal.mul ?_
  refine borel_pulse a ((h.number.mul ((h.dist i j measurable_const v).pow_const 2)).mul
    ((h.scale i j measurable_const v).pow_const 2)).inv h.stop
      (fun x => (P x).pulseWeightDensity i j B.T) ?_ ms
  let z := h.along (Prod.fst (β:=ℝ)) measurable_fst
  exact z.positive_rate i j (z.clamped measurable_snd) (fun _ => clamp_mem (h.nn _) _)

lemma price (u : Fixed e) (A : ℝ) : Measurable fun x => Pins.weight B A (e x) :=
  h.pulseMass u A (s:=fun _ => univ) MeasurableSet.univ

lemma dprice (u : Fixed e) : Measurable fun x => ((e x).dStar B.Tbar).real univ :=
  h.dmass u (s:=fun _ => univ) MeasurableSet.univ
end Paths

end
end CoulombR3.Section3.FirstEquality
