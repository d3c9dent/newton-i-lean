import CoulombR3.Section3.PlainClocks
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

lemma law (u : 0 < A) (e : (x : X) → LocalEdge (P x)) (x : X) :
    ActualLaw B A (e x) := by
  have l := h.hn
  exact omega_law _ (h.flow x).zero B.hT B.hTbar u
    (by rw [(h.flow x).size]; exact_mod_cast l)

lemma cdf (u : Fixed e) (A : ℝ) (m : Measurable t) :
    Measurable fun x => Sync.cdf (lawOf B A (e x)) (t x) :=
  h.pulseMass u A (s:=fun x => Iic (t x))
    (measurableSet_le measurable_snd (m.comp measurable_fst))

lemma quantile (u : Fixed e) (ap : 0 < A) (m : Measurable t) {w : X → ℝ} (mw : Measurable w) :
    Measurable fun x => edgeQ (e x) B.T B.Tbar A (t x) (w x) := by
  let a x := -(P x).pulseInitialWindow (e x).left (e x).right B.Tbar
  let b x := (P x).t₁
  let q x := edgeQ (e x) B.T B.Tbar A (t x) (w x)
  have ma : Measurable a := (h.initial_band u).neg
  have mb : Measurable b := h.stop
  apply measurable_of_Iic
  intro v
  let s x := clampAt (a x) (b x) v
  have ms : Measurable s := (measurable_const.max ma).min mb
  have z : q ⁻¹' Iic v = {x | a x ≤ v} ∩
      {x | max 0 (min (w x) 1) * Sync.cdf (lawOf B A (e x)) (t x) ≤
        Sync.cdf (lawOf B A (e x)) (s x)} := by
    ext x
    have l := h.law ap e x
    obtain ⟨p,f⟩ := l.spec (t x) (w x)
    change q x ≤ v ↔ a x ≤ v ∧ _ ≤ Sync.cdf _ (s x)
    rw [←f,l.strict.le_iff_le p (clamp_mem l.lt.le _)]
    exact ⟨fun hv => ⟨p.1.trans hv,le_min (hv.trans (le_max_left ..)) p.2⟩,fun ⟨av,g⟩ =>
      g.trans ((min_le_left ..).trans (max_le le_rfl av))⟩
  rw [show (fun x => edgeQ (e x) B.T B.Tbar A (t x) (w x)) = q from rfl,z]
  exact (measurableSet_le ma measurable_const).inter (measurableSet_le
    ((measurable_const.max (mw.min measurable_const)).mul (h.cdf u A m)) (h.cdf u A ms))

lemma quant (u : Fixed e) (ap : 0 < A) (w : ℝ) :
    Measurable fun x => edgeQ (e x) B.T B.Tbar A (P x).t₁ w :=
  h.quantile u ap h.stop measurable_const

lemma location_meas (u : Fixed e) (ap : 0 < A) :
    Measurable fun x => location B A (e x) := by
  let δ x := (P x).N^(-(3/100:ℝ))
  let f := fun x z => PrefixMass.mass (lawOf B A (e x)) (PrefixMass.tailSet (δ x) z) (P x).t₁
  refine firstMin_meas (f:=f) measurable_const measurable_const
    (fun _ => by linarith [B.hTbar,B.hT]) ?_ ?_
  · intro x
    have l := h.law ap e x
    let _ := l.finite
    let _ := l.null
    exact ((PrefixMass.tails _ (show 0 ≤ δ x from (Real.rpow_pos_of_pos (P x).hN _).le)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : ℝ => ((P x).t₁,z)))).continuousOn
  intro t m _
  have md : Measurable δ := h.number.pow_const _
  apply h.pulseMass u A (s:=fun x => Iic (P x).t₁ ∩ PrefixMass.tailSet (δ x) (t x))
  change MeasurableSet ({z : X × ℝ | z.2 ≤ (P z.1).t₁} ∩
    {z | δ z.1 < |z.2-t z.1|})
  exact (measurableSet_le measurable_snd (h.stop.comp measurable_fst)).inter
    (measurableSet_lt (md.comp measurable_fst) (measurable_snd.sub (m.comp measurable_fst)).abs)
end Paths

end
end CoulombR3.Section3.FirstEquality
