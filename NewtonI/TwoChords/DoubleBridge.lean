-- Adapted from CoulombR3/Section3/DoubleBridge.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleScale
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {i j k n l : ℕ}
    {x y z u v : V} {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' x₁ x₂ y₁ y₂ : ℝ} {L₀ : ℝ≥0∞}

variable {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable (cut : Cutoffs b β R) (rg : Ranges p q p' q')
    (rad : Radius b R p q p' q' r σ δ γ) (cp : 0 < C)

def checkHit (C p q : ℝ) (X Y : ℝ → PhasePoint) (t : ℝ) :=
  ‖(X t).1 - (Y t).1‖ ≤ C*p ∧ ‖(X t).2 - (Y t).2‖ ≤ C*q

def path (B : Coarse.Kit) (L : RoughSpatialField) (z : PhasePoint) (t : ℝ) :=
  move B L t z

def drift (C σ : ℝ) (Y Z : ℝ → PhasePoint) (t t' : ℝ) :=
  ‖((Y t).1 - (Z t).1) - ((Y t').1 - (Z t').1)‖ ≤ C*σ*|t-t'| ∧
  ‖(Y t).2 - (Z t).2‖ ≤ C*σ

structure Pinned (C p q p' q' σ : ℝ) (X Y Z : ℝ → PhasePoint) (t t' : ℝ) : Prop where
  left : checkHit C p q X Y t
  right : checkHit C p' q' Y Z t'
  travel : drift C σ Y Z t t'

include rad cp in
lemma distance (l : Pinned C p q p' q' σ X Y Z t t') :
    difference X Z t ≤ 2*C*σ*(r+|t-t'|) := by
  have x := (norm_sub_le_norm_sub_add_norm_sub (X t).1 (Y t).1 (Z t).1).trans
    (add_le_add l.left.1 ((norm_le_norm_sub_add _ _).trans (add_le_add l.travel.1 l.right.1)))
  have y := mul_le_mul_of_nonneg_left ((le_max_left p p').trans rad.cover) cp.le
  have z := mul_le_mul_of_nonneg_left ((le_max_right p p').trans rad.cover) cp.le
  unfold difference
  linarith only [x,y,z,mul_nonneg (mul_pos cp rad.speed).le (abs_nonneg (t-t'))]

include rg rad cp in
lemma bound_of_pinned {F : PhasePoint → ℝ≥0∞}
    (top : ∀ z, F z ≤ ENNReal.ofReal (weightPair p q p' q'))
    (l : ∀ z, F z ≠ 0 → Pinned C p q p' q' σ X (path B L z) Z t t') :
    PairBound B L X Z (2*C) p q p' q' r σ t t' F := by
  have adj (a : ℝ) (h : 0 < a) : C*a ≤ 2*C*a := by nlinarith
  refine ⟨top,⟨?_,?_,?_⟩,fun z h => distance rad cp (l z h)⟩
  · intro z h
    rw [norm_sub_rev]
    exact (l z h).left.1.trans (adj _ rg.rad)
  · exact fun z h => (l z h).right.1.trans (adj _ rg.rad')
  rcases rad.choice with w|w|⟨s,w⟩
  · exact .inr ⟨q',rg.sp',w,(Z t').2,fun z h => (l z h).right.2.trans (adj _ rg.sp')⟩
  · refine .inl ⟨q,rg.sp,w,(X t).2,?_⟩
    intro z h;rw [norm_sub_rev];exact (l z h).left.2.trans (adj _ rg.sp)
  refine .inl ⟨q',rg.sp',w,(Z t).2,?_⟩
  intro z h
  exact (l z h).travel.2.trans (by rw [s]; exact adj _ rg.sp')

end
end NewtonI.TwoChords
