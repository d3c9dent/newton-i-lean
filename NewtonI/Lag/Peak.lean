-- Adapted from CoulombR3/Section3/LagPeak.lean for the attractive comparison field.
import NewtonI.Lag.Window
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

lemma cube {u v D d Q W t M A F : ℝ} (up : 0 < u) (vp : 0 < v) (pd : 0 < D) (dp : 0 ≤ d)
    (qp : 0 < Q) (w : 0 < W) (mp : 0 < M) (an : 0 ≤ A) (fn : 0 ≤ F)
    (rank : t ≤ A*Q^3*u^2*v) (sep : D*u+d*v ≤ M*W) :
    F*t / (Q^3*W^3) ≤ F*A*M^3*(u/v)^2 * ((D*(u/v)+d)^3)⁻¹ := by
  have hp : 0 < D*(u/v)+d := by positivity
  have h : (D*(u/v)+d)*v ≤ M*W := by
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ vp.ne']
    exact sep
  calc
    _ ≤ F * (A*Q^3*u^2*v) / (Q^3*W^3) := by gcongr
    _ = F*A*(u/v)^2 * (v/W)^3 := by field_simp
    _ ≤ F*A*(u/v)^2 * (M/(D*(u/v)+d))^3 := by
      have v₁ : v/W ≤ M/(D*(u/v)+d) := (div_le_div_iff₀ w hp).mpr (by rwa [mul_comm v])
      gcongr
    _ = _ := by rw [div_pow M, div_eq_mul_inv (M^3)]; simp only [mul_comm,mul_left_comm,mul_assoc]

def gapConst (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ) (n : ℕ) :=
  fixedConst B L C R n * leftover C n * ((n:ℝ)+1)^3

def kernel (K D a : ℝ) (t : ℝ) := ENNReal.ofReal (K*a^2 * ((D*a+|t|)^3)⁻¹)

include g
lemma gap_nn (B : Coarse.Kit) (L : RoughSpatialField) (n : ℕ) :
    0 ≤ gapConst B L C R n := by
  have := fixed_nn (R:=R) g B L n
  unfold gapConst leftover; positivity

include hr in
lemma by_gap (data : RoughFieldData B.Tbar B.T)
    (e : Extremes q i j k) (pd : 0 < D) (h : window B C D τ) :
    phaseMass B data.field c C R p q τ ≤
      kernel (gapConst B data.field C R (Fintype.card V)) D (q i/q j)
        (τ (c.after (c.after i))-τ (c.after i)) := by
  obtain ⟨l,u,v⟩ := peak_gap g c e pd h.2.1
  have w : 0 < weighted c q τ l := mul_pos u (lt_min (g.vel _) (g.vel _))
  exact (scaled g hr h.1 u data e.high ⟨k,rfl⟩).trans (ENNReal.ofReal_le_ofReal
    (cube (g.vel _) (g.vel _) pd (abs_nonneg _) (g.vel _) w (by positivity)
      (by unfold leftover;positivity) (fixed_nn g B data.field (Fintype.card V)) (ranks g e) v))

end
end NewtonI.Lag
