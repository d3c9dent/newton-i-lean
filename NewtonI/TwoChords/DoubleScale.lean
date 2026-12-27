-- Adapted from CoulombR3/Section3/DoubleScale.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoublePair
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

structure Cutoffs (b β R : ℝ) : Prop where
  pos : 0 < b
  mid : 0 < β
  small : b ≤ β
  shift : b*R ≤ β^2

structure Ranges (p q p' q' : ℝ) : Prop where
  rad : 0 < p
  rad' : 0 < p'
  sp : 0 < q
  sp' : 0 < q'
  top : q ≤ 1
  top' : q' ≤ 1

structure Radius (b R p q p' q' r σ δ γ : ℝ) : Prop where
  time : 0 < r
  speed : 0 < σ
  one : σ ≤ 1
  gain : 0 < γ
  cover : max p p' ≤ r*σ
  lo : R ≤ δ
  wide : r*σ ≤ δ
  price : b*δ ≤ γ*(q*q'*r^2)
  choice : (r*q' ≤ p) ∨ (r*q ≤ p') ∨ (σ = q' ∧ r*q' ≤ p')

def scale (R p q p' q' : ℝ) := max R (max (p/q') (p'/q))
def sharp (R p p' : ℝ) := max R (max p p')

variable (cut : Cutoffs b β R) (rg : Ranges p q p' q')
include cut rg in
lemma base_scale (pay : β ≤ p*q ∨ β ≤ p'*q') :
    Radius b R p q p' q' (max (p/q') (p'/q)) 1 (scale R p q p' q') 1 := by
  obtain ⟨a,c,d,e,j,k⟩ := rg
  let u := max (p/q') (p'/q)
  have r₁ : p ≤ u*q' := (div_le_iff₀ e).mp (le_max_left ..)
  have r₂ : p' ≤ u*q := (div_le_iff₀ d).mp (le_max_right ..)
  have t : 0 < u := lt_of_lt_of_le (div_pos a e) (le_max_left ..)
  have z : β ≤ q*q'*u := by
    rcases pay with h|h
    · linarith only [h,mul_le_mul_of_nonneg_right r₁ d.le]
    linarith only [h,mul_le_mul_of_nonneg_right r₂ e.le]
  have s : β ≤ u := z.trans (mul_le_of_le_one_left t.le ((mul_le_of_le_one_right d.le k).trans j))
  refine ⟨t,zero_lt_one,le_rfl,zero_lt_one,?_,le_max_left ..,by rw [mul_one];exact le_max_right ..,?_,?_⟩
  · rw [mul_one]
    exact max_le (r₁.trans (mul_le_of_le_one_right t.le k)) (r₂.trans (mul_le_of_le_one_right t.le j))
  · rw [scale,one_mul,sq,←mul_assoc,mul_max_of_nonneg _ _ cut.pos.le]
    exact max_le (cut.shift.trans (by rw [sq];exact mul_le_mul z s cut.mid.le (by positivity)))
      (mul_le_mul_of_nonneg_right (cut.small.trans z) t.le)
  rcases max_choice (p/q') (p'/q) with m|m
  · left;rw [m,div_mul_cancel₀ _ e.ne']
  right;left;rw [m,div_mul_cancel₀ _ d.ne']

include cut rg in
lemma speed_scale (pay : β ≤ p'*q') (smaller : q' ≤ q) :
    Radius b R p q p' q' (max p p'/q') q' (sharp R p p') q' := by
  obtain ⟨a,c,d,e,j,k⟩ := rg
  let u := max p p'
  have t : 0 < u := lt_of_lt_of_le a (le_max_left ..)
  have l : β ≤ q*u := pay.trans ((mul_le_mul (le_max_right ..) smaller e.le t.le).trans_eq (mul_comm _ _))
  have m : β ≤ u := l.trans (mul_le_of_le_one_left t.le j)
  refine ⟨div_pos t e,e,k,e,by rw [div_mul_cancel₀ _ e.ne'],le_max_left ..,
    by rw [div_mul_cancel₀ _ e.ne'];exact le_max_right ..,?_,?_⟩
  · rw [show q'*(q*q'*(max p p'/q')^2) = (q*u)*u by dsimp [u];field_simp,
      sharp,mul_max_of_nonneg _ _ cut.pos.le]
    exact max_le (cut.shift.trans (by rw [sq];exact mul_le_mul l m cut.mid.le (by positivity)))
      (mul_le_mul_of_nonneg_right (cut.small.trans l) t.le)
  rw [div_mul_cancel₀ _ e.ne']
  exact (max_choice p p').imp le_of_eq (fun p => .inr ⟨rfl,p.le⟩)

end
end NewtonI.TwoChords
