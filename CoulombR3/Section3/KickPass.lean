import CoulombR3.Section3.KickChain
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

variable {f' : ℝ → R3} {j₀ : Fin n} (Y₁ : RoughLeg (span B) L.value f')

lemma cast_sub (t : ℝ) (x y : PhasePoint) :
    castPin t (x-y) = castPin t x - castPin t y := by
  simp only [castPin,Prod.fst_sub,Prod.snd_sub,smul_sub,sub_add_sub_comm]
  rfl

lemma along (a : Field B L) (u : Signal B P A C i₀ f) (v : Signal B P A C j₀ f')
    (hs : s ∈ span B) (d : ‖(path Y₁ s-path Y₀ s) - segment P j₀ i₀ s‖ ≤ D) :
    delta P j₀ Y₁ (pin s) ≤ delta P i₀ Y₀ (pin s) + 4*D := by
  have h : -1 ≤ s := (neg_le_neg (B.hTbar_le.trans B.hT_le_one)).trans hs.1
  rw [free_leg Y₀ a u hs,free_leg Y₁ a v hs,←cast_sub,Restoration.segment] at d
  have e := (shear_gap s _ _ h).trans (mul_le_mul_of_nonneg_left d (by norm_num))
  rw [Prod.norm_def] at e
  let t := pin s
  have x : ‖(P.x j₀ t - Y₁.x t) - (P.x i₀ t - Y₀.x t)‖ ≤ 2*D := by
    rw [show (P.x j₀ t-Y₁.x t)-(P.x i₀ t-Y₀.x t) =
      (P.x j₀ t-P.x i₀ t)-(Y₁.x t-Y₀.x t) by abel,norm_sub_rev]
    exact (max_le_iff.mp e).1
  have y : ‖(P.v j₀ t - Y₁.v t) - (P.v i₀ t - Y₀.v t)‖ ≤ 2*D := by
    rw [show (P.v j₀ t-Y₁.v t)-(P.v i₀ t-Y₀.v t) =
      (P.v j₀ t-P.v i₀ t)-(Y₁.v t-Y₀.v t) by abel,norm_sub_rev]
    exact (max_le_iff.mp e).2
  change delta P j₀ Y₁ t ≤ delta P i₀ Y₀ t + 4*D
  unfold delta
  linarith only [x,y,norm_le_norm_sub_add (P.x j₀ t-Y₁.x t) (P.x i₀ t-Y₀.x t),
    norm_le_norm_sub_add (P.v j₀ t-Y₁.v t) (P.v i₀ t-Y₀.v t)]

end Kick

end
end CoulombR3.Section3.TreeVolume
