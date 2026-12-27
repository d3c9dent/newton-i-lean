import CoulombR3.Section3.CoordinatesTheorem
import CoulombR3.Section3.Restore
import CoulombR3.Section2.ClassicalBackground
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

/-- Translation estimate used after subtracting the fields within a slow pair. -/
def Curvature (B : ExtendedBackground) :=
  ∀ t ∈ Icc 0 B.T, ∀ x y z : R3,
    ‖(B.E t (x+z)-B.E t x) - (B.E t (y+z)-B.E t y)‖ ≤ B.L0 * ‖z‖ * ‖x-y‖

theorem curvature {b : ℝ} (S : Background.Solution a b) : Curvature S.extended := by
  intro t ht x y z
  change t ∈ Icc 0 b at ht
  change ‖(S.field.value t (x+z)-S.field.value t x) -
    (S.field.value t (y+z)-S.field.value t y)‖ ≤ S.C * ‖z‖ * ‖x-y‖
  simp only [S.e_eq ht]
  let G := fun u => S.E t (u+z) - S.E t u
  have dg (u : R3) : HasFDerivAt G (S.J t (u+z)-S.J t u) u := by
    have q := (S.de t ht (u+z)).comp u ((hasFDerivAt_id (𝕜:=ℝ) u).add_const z)
    have d := q.sub (S.de t ht u)
    simp only [ContinuousLinearMap.comp_id] at d
    exact d
  have bnd (u : R3) : ‖S.J t (u+z) - S.J t u‖ ≤ S.C * ‖z‖ := by
    simpa using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun v _ => (S.dj t ht v).hasFDerivWithinAt) (fun v _ => S.bh t ht v)
      convex_univ (mem_univ u) (mem_univ (u+z))
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ => (dg u).hasFDerivWithinAt) (fun u _ => bnd u)
    convex_univ (mem_univ y) (mem_univ x)

def inc (B : ExtendedBackground) (s : ℝ) (x y : R3) := B.E s (x+y) - B.E s x

lemma inc_lip (B : ExtendedBackground) (s : ℝ) (x y z : R3) :
    ‖inc B s x y - inc B s x z‖ ≤ B.L0 * ‖y-z‖ := by
  simp only [inc,sub_sub_sub_cancel_right]
  simpa using B.hE_lip_global s (x+y) (x+z)

lemma inc_cont {I : Set ℝ} {x y : ℝ → R3}
    (s : I ⊆ Icc 0 B.T) (cx : ContinuousOn x I) (cy : ContinuousOn y I) :
    ContinuousOn (fun u => inc B u (x u) (y u)) I :=
  (B.hE_cont.comp (continuousOn_id.prodMk (cx.add cy)) (fun _ h => ⟨s h,trivial⟩)).sub
    (B.hE_cont.comp (continuousOn_id.prodMk cx) (fun _ h => ⟨s h,trivial⟩))

end
end CoulombR3.Section3.Restoration
