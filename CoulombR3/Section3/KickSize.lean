import CoulombR3.Section3.VolumeExtra
import CoulombR3.Section3.KickValid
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

def coef (B : ExtendedBackground) (U : Pins.Calibration) :=
  max ((U.Cq/U.c)^2 + (2/B.T)*(2/U.c^2)*U.R +
    U.Cq * (1+Real.log U.Cq)^2 * (U.c^3)⁻¹ * (2+Real.log U.Cq)^2) U.Θ

lemma coef_pos (B : ExtendedBackground) (U : Pins.Calibration) : 0 < coef B U :=
  U.ht.trans_le (le_max_right ..)

def large (B : ExtendedBackground) (A : ℝ) (e : LocalEdge P) :=
  P.N ^ (7/10:ℝ) < Pins.weight B A e

def hard (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) (i j : Fin n) :=
  P.N ^ (7/10:ℝ) < bulkWeight P B.T A i j

lemma centred (L : Lane P B U l A d M) (hn : 1 ≤ P.N) (h : large B A e) :
    Pins.centred B U A e ∧ ∃ F, U.peak B e = some F := by
  have hl := l.hlam_lt
  norm_num at hl
  have t := L.tests.heavy e ((Real.rpow_le_rpow_of_exponent_le hn
    (show 2*l.lam ≤ 7/10 by linarith)).trans h.le)
  have s := (L.tests.isolated_iff _).mpr t
  rw [L.shared] at s
  exact ⟨⟨t,(Real.rpow_le_rpow_of_exponent_le hn (by norm_num : -(1:ℝ)/10 ≤ 7/10)).trans h.le⟩,s⟩

lemma big_price (ap : 0 < A) (pn : 3 ≤ P.N) (u : P.t₁ ≤ B.T)
    (F : PulseProfile P e.left e.right) (h : large B A e) :
    P.N ^ (7/10:ℝ) < P.totalWeight e.left e.right B.T A := by
  change _ < (P.pulseWeightMeasure e.left e.right B.T B.Tbar A).real univ at h
  rwa [P.pulseWeightMeasure_real_univ e.left e.right F.h0 F.hsim F.hsep B.hT B.hTbar ap pn u] at h

lemma sizes (ap : 0 < A) (pn : 3 ≤ P.N) (u : P.t₁ ≤ B.T)
    (k : U.peak B e = some F) (h : large B A e) :
    let c := coef B U
    F.p ≤ c*(c*Real.log P.N/A)*P.N^(-(7/10:ℝ)) ∧
    F.Q⁻¹ ≤ c*Real.sqrt (c*Real.log P.N/A)*P.N^(3/20:ℝ) := by
  obtain ⟨_,r,_,g,t,p,_⟩ := U.peak_fits k
  obtain ⟨_,_,a,b⟩ := F.hardpredict_scales B.hT ap pn u p (coef_pos B U) (by
    unfold PulseProfile.qFactor; rw [r,g]; exact le_max_left ..)
    (big_price ap pn u F h) (t.trans (le_max_right ..))
  exact ⟨b,a⟩

lemma pin_width (ap : 0 < A) (pn : 3 ≤ P.N) (u : P.t₁ ≤ B.T)
    (k : U.peak B e = some F) (h : large B A e) :
    let c := coef B U
    let f := c*Real.log P.N/A
    F.h ≤ c^2*f*Real.sqrt f*P.N^(-(11/20:ℝ)) := by
  obtain ⟨i,j⟩ := sizes ap pn u k h
  rw [PulseProfile.h,div_eq_mul_inv]
  have v := coef_pos B U
  have y := P.hN
  have x := log_pos_of_three_le pn
  refine (mul_le_mul i j (inv_nonneg.mpr F.hQ.le) (by positivity)).trans_eq ?_
  rw [show -(11/20:ℝ) = -(7/10:ℝ)+3/20 by norm_num,Real.rpow_add y]
  ring

lemma step_le (pn : 1 ≤ N) : step N ≤ roughDelta N :=
  Real.rpow_le_rpow_of_exponent_le pn (by norm_num)

end Kick

end
end CoulombR3.Section3.TreeVolume
