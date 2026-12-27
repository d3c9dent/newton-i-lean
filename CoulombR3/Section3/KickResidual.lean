import CoulombR3.Section3.KickSum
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

abbrev span (B : ExtendedBackground) := Icc (-B.Tbar) B.T
theorem zero (B : ExtendedBackground) : 0 ∈ span B := ⟨neg_nonpos.mpr B.hTbar.le,B.hT.le⟩
variable {L : RoughSpatialField} {f : ℝ → R3}
    {t₁ r : ℝ} {i₀ : Fin n}

structure Field (B : ExtendedBackground) (L : RoughSpatialField) : Prop where
  pos : ∀ t ∈ Icc 0 B.T, L.value t = B.E t
  neg : ∀ t < 0, L.value t = 0
  bound : L.bound = B.L0

variable (Y₀ : RoughLeg (span B) L.value f)

lemma to_span (v : P.t₁ ≤ B.T) : Icc 0 P.t₁ ⊆ span B :=
  Icc_subset_Icc (zero B).1 v

lemma Signal.increment (u : Signal B P A C i₀ f) (x : w.Prefixes B A P)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (ap : 0 < A)
    (m : Accurate w B A P) (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    ‖P.v i₀ t₁ - P.v i₀ s - (∫ r in s..t₁, fieldAt B P i₀ r)
      - ∫ r in s..t₁, f r‖ ≤ 2 * cost w n := by
  have h := physical x.first
  have e := (prefix_info x.first).2.2.2
  have a := (norm_sub_le ..).trans (add_le_add
    (u.from_start x hn hc ap m ht) (u.from_start x hn hc ap m hs))
  have it := fc h e i₀
  rw [←intervalIntegral.integral_interval_sub_left
    (it.mono (uIcc_subset_Icc ⟨le_rfl,h.nn⟩ ht)).intervalIntegrable
    (it.mono (uIcc_subset_Icc ⟨le_rfl,h.nn⟩ hs)).intervalIntegrable,
    ←intervalIntegral.integral_interval_sub_left (u.int.intervalIntegrable (a:=0))
      (u.int.intervalIntegrable),two_mul]
  unfold unpaid at a
  convert a using 2
  abel

def delta (P : GroupSystem n) (i : Fin n) (Y : RoughLeg (span B) L.value f) (t : ℝ) :=
  ‖P.x i t-Y.x t‖ + ‖P.v i t-Y.v t‖
def gapF (P : GroupSystem n) (i : Fin n) (Y : RoughLeg (span B) L.value f) (t : ℝ) :=
  fieldAt B P i t - L.value t (Y.x t)

lemma residual (u : Signal B P A C i₀ f) (x : w.Prefixes B A P)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (ap : 0 < A)
    (m : Accurate w B A P) (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    ‖(P.v i₀ t₁-Y₀.v t₁) - (P.v i₀ s-Y₀.v s) - ∫ r in s..t₁, gapF P i₀ Y₀ r‖ ≤
      2 * cost w n := by
  have fit := (prefix_info x.first).2.2.2
  have sub := to_span fit
  have b := Y₀.field_integrable _ (sub hs) _ (sub ht)
  have d := (fc (physical x.first) fit i₀).mono (uIcc_subset_Icc hs ht)
  have eq := Y₀.v_equation _ (sub hs) _ (sub ht)
  rw [intervalIntegral.integral_add b (u.int.intervalIntegrable)] at eq
  unfold gapF
  rw [intervalIntegral.integral_sub d.intervalIntegrable b]
  convert u.increment x hn hc ap m hs ht using 2
  rw [sub_sub_sub_comm (P.v _ _),eq]
  abel

end Kick

end
end CoulombR3.Section3.TreeVolume
