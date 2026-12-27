import CoulombR3.Section3.RestoreMatching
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

def drag (v N : ℝ) := N^(-(10*v))
def unitCost (η v Y N : ℝ) := 4*R η N + 8*Y*drag v N

def mild (P Q : GroupSystem n) (x y : Fin n) (η v Y : ℝ) :=
  ∀ s ∈ common P Q, ∀ u ∈ common P Q,
    ‖∫ r in s..u, kick P Q x y r‖ ≤ unitCost η v Y n

structure Basic (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A η : ℝ) (k b : ℕ) (c : Scene H) (T : Twin P Q) : Prop
    extends Duo w B U M ε d Z D A k b c T where
  tiny : w.Tiny ε
  large : top w ≤ η
  dp : 0 < D
  ap : 0 < A
  mp : 1 ≤ M
  γsmall : w.γ < η
  edge : Boundary w B A D Z ε n
  lane : Nonempty (Lane P B U (w.q c.slot) A d M)
  left : Ready w B A η P
  right : Ready w B A η Q
  est : ∀ j < w.J,
    Measured B U w.p (w.q c.slot) A M (w.ν (c.slot+1)) (w.lo c.slot j) (w.hi c.slot j)
      H T.size T.l.one T.r.one k c.req.sync c.t

lemma small_norm (T : Twin P Q) (_a : 0 ≤ Y)
    (m : sizeKick P Q x.val y.val (common P Q) ≤ 8*Y*drag v n) :
    mild P Q x.val y.val η v Y := by
  intro s hs u hu
  exact (bill_any T _ _ hs hu).trans (m.trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Rp η T.l.positive).le)))

lemma by_moment (T : Twin P Q) (ne : x.val ≠ y.val) (a : 0 ≤ Y) (z : ℝ)
    (y₁ : Stays P Q x.val Y) (y₂ : Stays P Q y.val Y)
    (hz : z ∈ common P Q) (eq : dy P Q x.val y.val z = 0)
    (m : (∫ u in common P Q, |u-z| * T.K s(x.val,y.val) u) ≤ drag v n) :
    mild P Q x.val y.val η v Y := by
  refine small_norm (x:=x) (y:=y) T a ((bill_part T ne measurableSet_Icc (Subset.refl _)
    (show 0 ≤ 2*Y by positivity) (fun _ hu => y₁.pin T y₂ hz eq hu) m).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold drag; positivity)

lemma by_mass (T : Twin P Q) (ne : x.val ≠ y.val) (a : 0 ≤ Y)
    (y₁ : Stays P Q x.val Y) (y₂ : Stays P Q y.val Y)
    (m : (∫ u in common P Q, T.K s(x.val,y.val) u) ≤ 4*drag v n) :
    mild P Q x.val y.val η v Y := by
  refine small_norm (x:=x) (y:=y) T a ?_
  have c : IntegrableOn (T.K s(x.val,y.val)) (common P Q) :=
    (K_cont T _).integrableOn_compact isCompact_Icc
  have q : 2*Y * (∫ u in common P Q, T.K s(x.val,y.val) u) ≤ 8*Y*drag v n := by
    linarith only [mul_le_mul_of_nonneg_left m a]
  rw [← integral_const_mul] at q
  apply le_trans _ q
  apply setIntegral_mono_on ((kick_cont T _ _).norm.integrableOn_compact isCompact_Icc)
    (c.const_mul _) measurableSet_Icc
  intro u hu
  apply (kick_le T ne hu).trans
  rw [mul_comm (2*Y)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    ((add_le_add (y₁.x hu) (y₂.x hu)).trans_eq (two_mul Y).symm)) (K_nonneg T _ hu)

end
end CoulombR3.Section3.Restoration
