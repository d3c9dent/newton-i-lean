import NewtonI.Anchor.Survive

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}
open Physical Physical.Trial
variable {A : Cover.Family} {P : Trial A} {i j k : Fin A.n} {e : Edge A.n}
open Binary Tube
variable {y₀ : Two}
def binaryFee (A : Cover.Family) := (7 + 3*A.b^A.p) * Real.exp (1+2*A.D.B.L0)

lemma scaled_velocity (w : (track A ρ x).gap (P.P.ref e.l e.r) t ≤ A.b^A.p * (2*E/A.S))
    (j : (P.P.actual e.l e.r).gap (P.P.ref e.l e.r) t ≤ A.b^A.p*(E/A.S)) :
    ‖velocity (orbit A ρ x t) - velocity (recorded P e t)‖ ≤ 3*A.b^A.p*E := by
  let U := track A ρ x
  let V := P.P.actual e.l e.r
  let R := P.P.ref e.l e.r
  have i := ((U.v_le V t).trans (U.gap_triangle R V t)).trans (add_le_add w
    ((R.gap_symm V t).le.trans j))
  change ‖A.S⁻¹ • velocity (orbit A ρ x t) - A.S⁻¹ • velocity (recorded P e t)‖ ≤ _ at i
  rw [← smul_sub,norm_scale A.D.hs] at i
  apply (div_le_div_iff_of_pos_right A.D.hs).mp
  exact i.trans_eq (by ring)

theorem tiny_pair (r : 0 < ρ) (hv : select e.l e.r P.P.x ∈ A.valid)
    (h : ‖x-recorded P e 0‖ ≤ E) (sm : 2*E/A.S ≤ A.δ)
    (l : ρ*A.b^20 ≤ A.S) (b : P.P.Controlled e.l e.r E) :
    ∀ t ∈ P.P.J, ‖run A.D.B P.N ρ 0 x t-recorded P e t‖ ≤ binaryFee A * E ∧
      ρ ≤ ‖sep (run A.D.B P.N ρ 0 x t)‖ := by
  have a : selectBoth (recorded P e 0) ∈ A.valid := by
    rw [recorded,P.P.regular.initial]
    exact hv
  have d := survive P.P.nn r a h sm l
  have f : ∀ t ∈ P.P.J, ρ ≤ ‖sep (orbit A ρ x t)‖ := fun _ m => (d _ (P.P.full m)).1.le
  have z := run_approx P.P.nn r x P.P.duration P.P.zero f
  have y := truth b
  have p := (norm_nonneg _).trans h
  have u : E/A.S ≤ A.δ := (div_le_div_of_nonneg_right
    (by linarith only [p] : E ≤ 2*E) A.D.hs.le).trans sm
  have v (t) (ht : t ∈ P.P.J) :
      ‖velocity (orbit A ρ x t) - velocity (recorded P e t)‖ ≤ 3*A.b^A.p*E := by
    have j := (d _ (P.P.full ht)).2
    have id : selectBoth (recorded P e 0) = select e.l e.r P.P.x := by rw [recorded,P.P.regular.initial];rfl
    rw [id] at j
    exact scaled_velocity j (P.P.tracking hv b u ht)
  intro t ht
  refine ⟨?_,f _ ht⟩
  refine (z.centre (E:=E) y P.P.zero ht (by rw [begin_at A.D.zero]; exact h)
    (by positivity) (by positivity [A.bp]) v).trans_eq ?_
  unfold binaryFee
  ring

end
end NewtonI.Anchor

