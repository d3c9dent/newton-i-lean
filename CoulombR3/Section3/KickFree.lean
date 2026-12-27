import CoulombR3.Section3.KickTransfer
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

def path (Y : RoughLeg (span B) L.value f) (s : ℝ) : PhasePoint := (Y.x s,Y.v s)

lemma negative_v (a : Field B L) (u : Signal B P A C i₀ f)
    (hs : s ∈ span B) (z : s ≤ 0) : Y₀.v s = Y₀.v 0 := by
  have y : (∫ r in s..(0:ℝ), L.value r (Y₀.x r) + f r) = ∫ _ in s..(0:ℝ), (0:R3) := by
    apply intervalIntegral.integral_congr_Ioo_of_le z
    intro t ht
    simp only [a.neg _ ht.2,u.negative ht.2.le,Pi.zero_apply,add_zero]
  rw [←Y₀.v_equation s hs 0 (zero B),intervalIntegral.integral_zero] at y
  exact (sub_eq_zero.mp y).symm

lemma free_leg (a : Field B L) (u : Signal B P A C i₀ f)
    (hs : s ∈ span B) : path Y₀ s = castPin s (path Y₀ (pin s)) := by
  rcases le_total 0 s with y|y
  · simp [pin,max_eq_left y,castPin,min_eq_right y,path]
  have j : (∫ r in s..(0:ℝ), Y₀.v r) = (∫ _ in s..(0:ℝ), Y₀.v 0) :=
    intervalIntegral.integral_congr (by
      intro t ht
      exact negative_v Y₀ a u (uIcc_subset_Icc hs (zero B) ht) (ht.2.trans (max_le y le_rfl)))
  rw [←Y₀.x_equation _ hs _ (zero B),intervalIntegral.integral_const,zero_sub,neg_smul] at j
  simp only [path,pin,castPin,max_eq_right y,min_eq_left y,negative_v Y₀ a u hs y]
  exact Prod.ext (by change Y₀.x s = _; rw [sub_eq_iff_eq_add] at j; rw [j]; abel_nf) rfl

lemma shear_gap (s : ℝ) (z v : PhasePoint) (a : -1 ≤ s) :
    ‖z-v‖ ≤ 2*‖castPin s z-castPin s v‖ := by
  let b := min s 0
  have c : |b| ≤ 1 := abs_le.mpr ⟨le_min a (by norm_num),(min_le_right ..).trans zero_le_one⟩
  let r := ‖castPin s z-castPin s v‖
  have d : ‖z.2-v.2‖ ≤ r := norm_snd_le (castPin s z-castPin s v)
  have e : ‖b • (z.2-v.2)‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) c).trans d
  have m : ‖z.1-v.1 + b • (z.2-v.2)‖ ≤ r := by
    rw [smul_sub,sub_add_sub_comm]
    exact norm_fst_le (castPin s z-castPin s v)
  change max ‖z.1-v.1‖ ‖z.2-v.2‖ ≤ 2*r
  apply max_le _ (by linarith [norm_nonneg (z.2-v.2)])
  have q := norm_le_norm_sub_add (z.1-v.1) (-(b • (z.2-v.2)))
  rw [sub_neg_eq_add,norm_neg] at q
  linarith

end Kick

end
end CoulombR3.Section3.TreeVolume
