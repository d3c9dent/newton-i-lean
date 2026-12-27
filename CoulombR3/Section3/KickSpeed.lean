import CoulombR3.Section3.KickAccuracy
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

lemma Signal.strength (u : Signal B P A C i₀ f) (x : Physical P) (p : 0 ≤ C) :
    (∫ s in span B, ‖f s‖) ≤ C := by
  rcases u with ⟨rfl,_⟩|⟨j,z,h,d,res,rfl⟩
  · simpa using p
  have a := res.valid.2.2.1
  have v : mass P.N B.Tbar B.T z ≤ C :=
    (le_trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))) a).trans
      (mul_le_of_le_one_right p (speed_le _ _))
  rw [x.size] at v
  exact v

lemma speed_bound (a : Field B L) (u : Signal B P A C i₀ f) (p : 0 ≤ C)
    (x : Physical P) (hs : s ∈ span B) :
    ‖Y₀.v s‖ ≤ ‖Y₀.v 0‖ + B.L0 + C := by
  have y := zero B
  have b := Y₀.field_integrable _ y _ hs
  have z := Y₀.v_equation _ y _ hs
  rw [intervalIntegral.integral_add b u.int.intervalIntegrable] at z
  have c : ‖∫ t in (0:ℝ)..s, L.value t (Y₀.x t)‖ ≤ B.L0 := by
    have h : |s-0| ≤ 1 := by
      rw [sub_zero,abs_le]; constructor <;> linarith [hs.1,hs.2,B.hTbar_le,B.hT_le_one]
    rw [←a.bound]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ =>
      L.value_bound r (Y₀.x r))).trans (mul_le_of_le_one_right L.bound_nonneg h)
  have d : ‖∫ t in (0:ℝ)..s, f t‖ ≤ C :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      ((setIntegral_mono_set u.int.norm.integrableOn (Eventually.of_forall (fun _ => norm_nonneg _))
        (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc y hs)))).trans
          (u.strength x p))
  have k := norm_le_norm_sub_add (Y₀.v s) (Y₀.v 0)
  rw [z] at k
  exact k.trans ((add_le_add ((norm_add_le ..).trans (add_le_add c d)) le_rfl).trans_eq (by ring))

end Kick

end
end CoulombR3.Section3.TreeVolume
