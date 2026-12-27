import NewtonI.Anchor.Centre
import NewtonI.Physical.Binary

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
def selectBoth (x : Pair) : Two := ![x.1,x.2]
abbrev orbit (A : Cover.Family) (ρ : ℝ) (x : Pair) :=
  run A.D.B A.n ρ 0 x
abbrev track (A : Cover.Family) (ρ : ℝ) (x : Pair) :=
  physical A.S (selectBoth ∘ orbit A ρ x) 0

lemma origin (A : Cover.Family) (ρ : ℝ) (x : Pair) : orbit A ρ x 0 = x :=
  begin_at A.D.zero _ _ _

lemma orbit_member (p : 0 < (A.n:ℝ)) (r : 0 < ρ) (ht : t ∈ A.I)
    (h : ∀ u ∈ uIcc 0 t, ρ ≤ ‖sep (orbit A ρ x u)‖) :
    Members A.D A.n (selectBoth ∘ orbit A ρ x) 0 0 t 0 := by
  have l (u) (hu : u ∈ uIcc 0 t) : Differential A.D.B (pairForce A.n) (orbit A ρ x) u :=
    exact_run p r (uIcc_subset_Icc A.D.zero ht hu) (h u hu)
  refine ⟨A.D.zero,ht,fun _ => rfl,fun _ => continuousOn_const,fun _ _ _ => le_of_eq (norm_zero),
    ?_,?_⟩
  · intro u m b
    fin_cases b
    · exact (l u m).x₁.hasDerivWithinAt
    exact (l u m).x₂.hasDerivWithinAt
  intro u m b
  simp only [Pi.zero_apply,sub_zero]
  fin_cases b
  · change HasDerivWithinAt (fun r => (orbit A ρ x r).1.2)
      (pairForce A.n (sep (orbit A ρ x u)) + A.D.B.E u (orbit A ρ x u).1.1) _ _
    rw [add_comm]
    exact (l u m).v₁.hasDerivWithinAt
  change HasDerivWithinAt (fun r => (orbit A ρ x r).2.2)
    ((A.n:ℝ)⁻¹ • gravity ((orbit A ρ x u).2.1 - (orbit A ρ x u).1.1) +
      A.D.B.E u (orbit A ρ x u).2.1) _ _
  rw [←neg_sub,gravity_neg,smul_neg,add_comm,← sub_eq_add_neg]
  exact (l u m).v₂.hasDerivWithinAt

lemma both_cost (h : ‖x - y‖ ≤ E) :
    ‖x.1-y.1‖ + ‖x.2-y.2‖ ≤ 2*E := by
  rw [two_mul]
  exact add_le_add ((norm_fst_le (x-y)).trans h) ((norm_snd_le (x-y)).trans h)

lemma seed_gap (A : Cover.Family) (ρ : ℝ) (h : ‖x - y‖ ≤ E) :
    (track A ρ x).gap (A.arc (selectBoth y)) 0 ≤ 2*E/A.S := by
  have p := A.D.hs
  have c := both_cost h
  have g : A.S ≤ 1 := (le_mul_of_one_le_right p.le A.b1).trans A.small.le
  rw [History.gap_eq,History.relGap,History.cenGap,A.rel_zero,A.cen_zero]
  change max ‖relative A.S (selectBoth (orbit A ρ x 0)) - relative A.S (selectBoth y)‖
    ‖centre (selectBoth (orbit A ρ x 0)) - centre (selectBoth y)‖ ≤ _
  rw [origin,relative_eq,relative_eq,centre_eq,centre_eq,← smul_sub,← smul_sub]
  change max ‖A.S⁻¹ • (x.1 - x.2 - (y.1 - y.2))‖ ‖(1/2:ℝ) • (x.1 + x.2 - (y.1+y.2))‖ ≤ _
  rw [sub_sub_sub_comm,add_sub_add_comm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply _root_.max_le
  · rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_sub_le ..).trans c) p.le
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    (((norm_add_le ..).trans c).trans (le_div_self
      (by positivity [(norm_nonneg _).trans h]) p g))

end
end NewtonI.Anchor

