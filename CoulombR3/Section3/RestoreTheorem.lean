import CoulombR3.Section3.RestoreActual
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

variable {b₀ : ℝ}

def Restore (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A b₀ : ℝ) (k b n : ℕ) :=
  ∀ (H : Full n) (q q' : Branch H) (m m' : Mode H) (i : ℕ) (t : Pins.Times n)
    (t₀ : H.verts → ℝ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (P Q : GroupSystem n) (x : H.verts) (K : ℝ), 0 ≤ K →
    recorded w B U M ε d Z D A b₀ k b i q m t t₀ F₀ S₀ P →
    recorded w B U M ε d Z D A b₀ k b i q' m' t t₀ F₀ S₀ Q →
    q.order = q'.order → q.order.z x = x →
    ReadSame (q.order.scene i t t₀ F₀ S₀) x P Q →
    Close P Q q.tree (q.order.scene i t t₀ F₀ S₀) (K*boxScaleP0 n (coarse w H m)) →
    Stronger w B Z (coarse w H m) K k b i H P Q

theorem scales (u : w.Clocks B U M) (e : w.Tiny ε)
    (slots : Pins.Slots w.g w.ν d) (g : w.γ < top w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ A : ℝ, 0 < A → ∀ k b : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ (H : Full n) (m : Mode H), ∃ C,
      Standard w B U M ε d Z D A (coarse w H m) C k b n := by
  filter_upwards [standards B u e slots] with Z z
  intro D dp A ap k b
  filter_upwards [z D dp A ap k b _ le_rfl g,
    z D dp A ap k b _ (lam_cap w).le (g.trans (lam_cap w))] with n small large
  intro H m
  unfold coarse
  split
  · exact small
  exact large

/-- Both graph regimes use the same comparison and uniform threshold in N.
The primitive bound is retained for the subsequent tree comparison. -/
theorem proposition_3_8_restore {t : ℝ} (S : Background.Solution a t)
    (u : w.Clocks S.extended U M) (e : w.Tiny ε)
    (ts : w.Tests b₀ k) (slots : Pins.Slots w.g w.ν d) (g : w.γ < top w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ A : ℝ, 0 < A → ∀ b : ℕ,
    ∀ᶠ n : ℕ in atTop, Nonempty (w.Compiler S.extended A ε D Z b₀ k n) ∧
      Restore w S.extended U M ε d Z D A b₀ k b n := by
  filter_upwards [scales u e slots g,compiler (ε:=ε) ts u slots] with Z z j
  intro D dp A ap b
  filter_upwards [z D dp A ap k b,j D dp A ap] with n r a
  refine ⟨a,?_⟩
  intro H q q' m m' i t t₀ F₀ S₀ P Q x K kp l r' same root read close
  obtain ⟨C,s⟩ := r H m
  exact s.restore (curvature S) kp l r' same root read close

end
end CoulombR3.Section3.Restoration
