-- Adapted from CoulombR3/Section3/LagNormalize.lean for the attractive comparison field.
import NewtonI.Lag.Fixed
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Lag
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section3.Lag TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : Coarse.Kit} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

variable (g : Scales C p q) (hr : 0 ≤ R) (ok : ∀ i, τ i ∈ B.interval)
    (d₁ : 0 < gap c τ i)

def normW (p q : V → ℝ) (i : V) := (p i ^ 3 * q i)⁻¹

def crossConst (C : ℝ) := 27*C^6*unitBallVolumeR3^2
def trailConst (B : Coarse.Kit) (L : RoughSpatialField) (C : ℝ) (n : ℕ) :=
  C^3 * stretchCost B L C n ^3 * unitBallVolumeR3^2

def fixedConst (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ) (n : ℕ) :=
  crossConst C * trailConst B L C n ^ (n-2) * content R R

def weighted (c : Circuit V) (q τ : V → ℝ) (i : V) := gap c τ i * least c q i

lemma trim (c : Circuit V) (i : V) {X : Type} [CommMonoid X] (f : V → X) :
    ∏ j, f j = f i * f (c.after i) * ∏ k ∈ c.trail i, f k := by
  rw [Circuit.trail,mul_assoc,Finset.mul_prod_erase _ _
    (Finset.mem_erase.mpr ⟨c.after_ne i,Finset.mem_univ (c.after i)⟩),
    Finset.mul_prod_erase _ _ (Finset.mem_univ _)]

lemma length (c : Circuit V) (i : V) : (c.trail i).card = Fintype.card V-2 := by
  rw [Circuit.trail,Finset.card_erase_of_mem
    (Finset.mem_erase.mpr ⟨c.after_ne i,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  omega

lemma content_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ content a b := by unfold content;positivity
lemma cross_nn (C : ℝ) : 0 ≤ crossConst C := by unfold crossConst;positivity

include g
lemma norm_pos (i : V) : 0 < normW p q i := by
  have := g.pos i;have := g.vel i;unfold normW; positivity
lemma trail_nn (B : Coarse.Kit) (L : RoughSpatialField) (n : ℕ) :
    0 ≤ trailConst B L C n := by
  have a := g.cp
  have b : 0 ≤ stretchCost B L C n := (show 0 ≤ 2*C by positivity).trans (cost_ge ..)
  unfold trailConst; positivity
lemma fixed_nn (B : Coarse.Kit) (L : RoughSpatialField) (n : ℕ) :
    0 ≤ fixedConst B L C R n := by
  have h : 0 ≤ content R R := by unfold content;rw [←pow_add];norm_num;positivity
  exact mul_nonneg (mul_nonneg (cross_nn C) (pow_nonneg (trail_nn g B L n) _)) h

lemma simple (i : V) : normW p q i * rate B L C p q i =
    trailConst B L C (Fintype.card V) * (q i)^2 := by
  have := g.pos i;have := g.vel i
  unfold normW rate content wide trailConst
  field_simp


include d₁ in
lemma first_scale (qp : 0 < Q) :
    (normW p q i * normW p q (c.after i)) * firstPrice c C p τ i * (width c q i / Q)^3 =
    crossConst C * ((q i)^2 * (q (c.after i))^2) / (Q^3 * (weighted c q τ i)^3) := by
  have m : (width c q i / Q)^3 / (q i * q (c.after i) * (gap c τ i)^3) =
      ((q i)^2 * (q (c.after i))^2) / (Q^3 * (weighted c q τ i)^3) :=
    lag_step1_factor_identity (g.vel _) (g.vel _) qp d₁
  rw [mul_div_assoc,←m]
  have := g.pos i; have := g.pos (c.after i)
  have := g.vel i; have := g.vel (c.after i)
  unfold normW firstPrice content crossConst
  field_simp
  ring

end
end NewtonI.Lag
