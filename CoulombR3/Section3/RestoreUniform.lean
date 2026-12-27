import CoulombR3.Section3.RestoreVertex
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

def combined (w : Coordinates.Range) (B : ExtendedBackground) (p : LocalTestParams)
    (K C D η v Y N : ℝ) :=
  let F := firstFee w η v Y D N
  F + matchFee B p K F Y N + slowFee B C F Y v N

def Residual (B : ExtendedBackground) (P Q : GroupSystem n) (H : Full n) (F : ℝ) :=
  ∀ x : H.verts, ∀ s ∈ common P Q, ∀ u ∈ common P Q, ‖resid B P Q x.val s u‖ ≤ F

lemma slow_nn (B : ExtendedBackground) (v : ℝ) (c : 0 ≤ C) (m : 0 ≤ M) (a : 0 ≤ Y) :
    0 ≤ slowFee B C M Y v n := by
  have := B.hL0
  have k := coeffSlow_pos B c
  unfold slowFee slowNorm scale amp; positivity

def Uniform (w : Coordinates.Range) (B : ExtendedBackground) (A C : ℝ) (n : ℕ) :=
  ∀ i ≤ w.g, ∀ {P Q : GroupSystem n} (T : Twin P Q),
    w.Prefixes B A P → w.Prefixes B A Q →
    ∀ e, Slow T e (w.ν (i+1)) → Control T e (w.ν (i+1)) C

lemma uniform (w : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A) :
    ∀ᶠ C in atTop, ∀ᶠ n in atTop, Uniform w B A C n := by
  have unit (i) (hi : i ∈ Iic w.g) :
      ∀ᶠ C in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {P Q : GroupSystem n} (T : Twin P Q), w.Prefixes B A P → w.Prefixes B A Q →
      ∀ e, Slow T e (w.ν (i+1)) → Control T e (w.ν (i+1)) C := by
    obtain ⟨L,_,q⟩ := controls B (w.q (i+1)) w.hβ w.hβγ w.hγ w.hC w.hc ap
    filter_upwards [eventually_ge_atTop L] with C h
    filter_upwards [q] with n g P Q T x y e s
    have v := g T (x _ (Nat.succ_le_succ hi)) (y _ (Nat.succ_le_succ hi)) _ s
    obtain ⟨z,m,r⟩ := v.moment
    exact ⟨fun t u => (v.radius t u).trans
        (mul_le_mul_of_nonneg_right h (by unfold scale; positivity)),v.mass.trans
        (mul_le_mul_of_nonneg_right h (by unfold amp; positivity)),z,m,r.trans h⟩
  filter_upwards [(eventually_all_finite (Set.finite_Iic w.g)).mpr unit] with C hc
  exact (eventually_all_finite (Set.finite_Iic w.g)).mpr hc

end
end CoulombR3.Section3.Restoration
