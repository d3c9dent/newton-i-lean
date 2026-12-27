import NewtonI.Anchor.Velocity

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
variable {N M R T S s t u v a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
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
open NewtonI.Timing NewtonI.Coordinates NewtonI.Seed
open scoped Sym2
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {J : Full A.n} {n : ℕ}
variable {fixed slowMode : Bool}
open Predict (depth slack)
def actualPair (P : Trial A) (e : Edge A.n) (t : ℝ) : Pair :=
  (Coarse.phaseAt P e.l t,Coarse.phaseAt P e.r t)

lemma free (ht : t ∈ Icc (-1) P.P.s) (x : Pair) (s ρ : ℝ) (e : Edge A.n) :
    ‖follow A.D.B P.N ρ s x t - actualPair P e t‖ ≤
      2 * ‖run A.D.B P.N ρ s x (pin t) - recorded P e (pin t)‖ := by
  rw [follow_at (ht.2.trans P.P.duration),actualPair,Coarse.phaseAt,Coarse.phaseAt,
    Prod.mk_sub_mk,←cast_sub,←cast_sub]
  let y := run A.D.B P.N ρ s x (pin t) - recorded P e (pin t)
  exact max_le ((cast_one ht.1 y.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) (by norm_num)))
    ((cast_one ht.1 y.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (by norm_num)))

theorem anchor_pair (u : Only P J e) (m : Halt P bg J) (a : Stable bg P)
    (w : Mild P e fixed) (mode : InitMode P bg e s x slowMode) (hs : s ∈ P.P.J)
    (b : ‖x-recorded P e s‖ ≤ primary P.N) :
    let ρ := radius P.N (depth P) fixed
    let Z := follow A.D.B P.N ρ s x
    (∀ t : ℝ, -1 ≤ t → ‖Z t‖ ≤ phaseCap A.D.B (shell A.M A.D.B.Emax A.b fixed)) ∧
    (∀ t ∈ P.P.J, ρ ≤ ‖sep (Z t)‖) ∧
    ∀ t ∈ Icc (-1) P.P.s, ‖Z t - actualPair P e t‖ ≤ 2 * due bg A.b P.N slowMode := by
  intro ρ Z
  have j := u.compare m a w mode hs b
  refine ⟨fun _ l => bounded_follow (u.initial m a w hs b) (P.P.full hs) l,?_,?_⟩
  · intro t ht
    unfold Z
    rw [follow_eq (P.P.full ht)]
    exact (j _ ht).2
  intro t ht
  exact (free ht _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (j _ ⟨le_max_right ..,max_le ht.2 P.P.origin⟩).1 (by norm_num))

lemma Stable.due_bound (a : Stable bg P) (slowMode : Bool) : 2 * due bg A.b P.N slowMode ≤ secondary P.N := by
  have u : extra bg P.N slowMode ≤ bonus bg P.N := by unfold extra; split; exact le_rfl; exact a.bonus_one
  have z : 1 ≤ wallet bg A.b := by linarith only [a.large]
  refine le_trans ?_ a.bill.2
  unfold due
  rw [←mul_assoc,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (primary_nn P)
  apply mul_le_mul _ u (by unfold extra;split;exact zero_le_one.trans a.bonus_one;exact zero_le_one)
    (pow_nonneg (zero_le_one.trans z) _)
  rw [show 21 = (3:ℕ)+18 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right ((show 2 ≤ wallet bg A.b by linarith only [a.large]).trans
    (le_self_pow₀ z (by decide))) (pow_nonneg (zero_le_one.trans z) _)

end
end NewtonI.Anchor
