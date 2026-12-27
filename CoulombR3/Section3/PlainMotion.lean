import CoulombR3.Section3.PlainExtrema
import CoulombR3.Section3.VolumeRun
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

/-- Evaluation on a Borel family of regular trajectories. No global σ-algebra on
the proof-carrying type of group systems is required. -/
structure Paths (B : ExtendedBackground) (P : X → GroupSystem n) : Prop where
  hn : 3 ≤ n
  flow : ∀ x, Physical (P x)
  endT : ∀ x, (P x).t₁ ≤ B.T
  start : Measurable fun x => history (P x) 0
  stop : Measurable fun x => (P x).t₁

namespace Paths
variable (h : Paths B P)
include h
lemma along (g : Y → X) (mg : Measurable g) : Paths B (P ∘ g) :=
  ⟨h.hn,fun _ => h.flow _,fun _ => h.endT _,h.start.comp mg,h.stop.comp mg⟩

lemma nn (x : X) : 0 ≤ (P x).t₁ := (h.flow x).nn


lemma state (m : Measurable t) (v : ∀ x, t x ∈ Icc 0 (P x).t₁) :
    Measurable fun x => history (P x) (t x) := by
  have e : (fun x => history (P x) (t x)) = fun x => motion (history (P x) 0,t x) := by
    funext x
    rw [motion_true (h.flow x) ((h.endT x).trans B.hT_le_one) _ (v x).2,
      max_eq_left (v x).1]
  have hn := h.hn
  exact e.symm ▸ (motion_meas (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))).comp
      (h.start.prodMk m)

lemma pos (m : Measurable t) (v : ∀ x, t x ∈ Icc 0 (P x).t₁) (i : Fin n) :
    Measurable fun x => (P x).x i (t x) :=
  ((measurable_pi_apply i).comp (h.state m v)).fst

lemma vel (m : Measurable t) (v : ∀ x, t x ∈ Icc 0 (P x).t₁) (i : Fin n) :
    Measurable fun x => (P x).v i (t x) :=
  ((measurable_pi_apply i).comp (h.state m v)).snd

lemma dist (i j : Fin n) (m : Measurable t) (v : ∀ x, t x ∈ Icc 0 (P x).t₁) :
    Measurable fun x => (P x).r i j (t x) := ((h.pos m v i).sub (h.pos m v j)).norm

lemma scale (i j : Fin n) (m : Measurable t) (v : ∀ x, t x ∈ Icc 0 (P x).t₁) :
    Measurable fun x => (P x).qScale i j (t x) := by
  have u : Measurable fun x => (P x).N := by
    simp only [fun x => (h.flow x).size]; exact measurable_const
  have a := h.dist i j m v
  exact measurable_const.min ((a.add ((h.vel m v i).sub (h.vel m v j)).norm).add
    ((u.mul a).sqrt.inv))

lemma pulse (i j : Fin n) : Measurable fun x => (P x).pulseInitialWindow i j B.Tbar :=
  measurable_const.min ((h.dist i j measurable_const (fun x => ⟨le_rfl,h.nn x⟩)).div
    (h.scale i j measurable_const (fun x => ⟨le_rfl,h.nn x⟩)))

lemma length (i j : Fin n) (x : X) :
    ContinuousOn ((P x).r i j) (Icc 0 (P x).t₁) := by
  rw [← (h.flow x).zero]
  exact (((P x).hx_cont i).sub ((P x).hx_cont j)).norm

lemma first (i j : Fin n) :
    Measurable fun x => firstMin 0 (P x).t₁ ((P x).r i j) :=
  firstMin_meas measurable_const h.stop h.nn (h.length i j) (fun _ => h.dist i j)
end Paths

end
end CoulombR3.Section3.FirstEquality
