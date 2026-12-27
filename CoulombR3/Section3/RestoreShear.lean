import CoulombR3.Section3.RestoreRead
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

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

lemma backwards {s : ℝ} (m : -1 ≤ s) (x y : PhasePoint) :
    ‖x.1-y.1‖ + ‖x.2-y.2‖ ≤ 3*‖castPin s x - castPin s y‖ := by
  let r := castPin s x - castPin s y
  have a : ‖r.1‖ ≤ ‖r‖ := le_max_left .. 
  have b : ‖r.2‖ ≤ ‖r‖ := le_max_right ..
  have t : |min s 0| ≤ 1 := abs_le.mpr ⟨le_min m (by norm_num),(min_le_right ..).trans zero_le_one⟩
  let d := min s 0 • (x.2-y.2)
  have v : ‖d‖ ≤ ‖x.2-y.2‖ := by
    unfold d
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) t
  have e : x.1-y.1 = r.1 - d := by
    simp only [d,r,castPin,Prod.fst_sub,smul_sub]
    abel
  change ‖x.2-y.2‖ ≤ _ at b
  have p := (norm_sub_le ..).trans (add_le_add a v)
  rw [← e] at p
  linarith

def Close (P Q : GroupSystem n) (J : SimpleGraph H.verts) (c : Scene H) (K : ℝ) :=
  ∀ i j, J.Adj i j → ¬ c.forest.Adj i j →
    ‖segment P i.val j.val (c.t s(i.val,j.val)) -
      segment Q i.val j.val (c.t s(i.val,j.val))‖ ≤ K

lemma uncast (h : Duo w B U M ε d Z D A k b c T) {J : SimpleGraph H.verts}
    (vis : ∀ x y, J.Adj x y → -1 ≤ c.t s(x.val,y.val)) (p : Close P Q J c C) : Bridges P Q c J (3*C) := by
  intro x y m q
  let t := c.t s(x.val,y.val)
  have l : -1 ≤ t := vis x y m
  have z := (backwards l (history P (pin t) x-history P (pin t) y)
    (history Q (pin t) x-history Q (pin t) y)).trans
    (mul_le_mul_of_nonneg_left (p x y m q) (by norm_num))
  have vx : dw P Q x y (pin t) = P.vRel x y (pin t) - Q.vRel x y (pin t) := by
    unfold dw dv GroupSystem.vRel; abel
  change ‖dy P Q x y (pin t)‖ + ‖dw P Q x y (pin t)‖ ≤ _
  rw [edge_eq,vx]
  exact z

end
end CoulombR3.Section3.Restoration
