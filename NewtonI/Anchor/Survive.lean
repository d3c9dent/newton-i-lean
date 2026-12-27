import NewtonI.Anchor.Binary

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

lemma orbit_inner (hv : selectBoth y ∈ A.valid) (ht : t ∈ A.I)
    (w : (track A ρ x).gap (A.arc (selectBoth y)) t ≤ Tube.radius A.b)
    (l : ρ * A.b^20 ≤ A.S) : ρ < ‖sep (orbit A ρ x t)‖ := by
  have g := ((track A ρ x).y_le (A.arc (selectBoth y)) t).trans w
  have h := Prefix.inner_bound A.large (show threshold A.b < ‖(A.arc (selectBoth y)).y t‖ from
    (A.survives hv).r _ ht) g
  have e : ‖(track A ρ x).y t‖ = ‖sep (orbit A ρ x t)‖ / A.S :=
    norm_scale A.D.hs (sep (orbit A ρ x t))
  rw [e,div_mul_eq_mul_div,lt_div_iff₀ A.D.hs] at h
  apply (mul_lt_mul_iff_left₀ (pow_pos A.bp 20)).mp
  linarith only [h,l,A.D.hs]

lemma survive (p : 0 < (A.n:ℝ)) (r : 0 < ρ)
    (hv : selectBoth y ∈ A.valid) (h : ‖x-y‖ ≤ E)
    (small : 2*E/A.S ≤ A.δ) (l : ρ * A.b^20 ≤ A.S) :
    ∀ t ∈ A.I, ρ < ‖sep (orbit A ρ x t)‖ ∧
      (track A ρ x).gap (A.arc (selectBoth y)) t ≤ A.b^A.p * (2*E/A.S) := by
  let M := A.model _ hv
  have h₁ : M.b^M.p₁*M.δ 5 ≤ Tube.radius M.b := by
    rw [M.δ_step 4]
    exact (M.δ_lt 3).le.trans M.δ_small
  have v := seed_gap A ρ h
  have z : 0 ∈ A.I := A.D.zero
  let d := fun t => ρ - ‖sep (orbit A ρ x t)‖
  have c : ContinuousOn (orbit A ρ x) A.I := run_c p r le_rfl _ _
  have cd : ContinuousOn d A.I := continuousOn_const.sub (c.fst.fst.sub c.snd.fst).norm
  have start : d 0 < 0 := sub_neg.mpr (orbit_inner hv z (v.trans (small.trans A.δ_rad)) l)
  have step (t) (ht : t ∈ A.I) (safe : ∀ u ∈ uIcc 0 t, d u ≤ 0) :
      d t < 0 ∧ (track A ρ x).gap (A.arc (selectBoth y)) t ≤ A.b^A.p*(2*E/A.S) := by
    have b := orbit_member (x:=x) p r ht fun u m => sub_nonpos.mp (safe u m)
    have g := A.tube hv b (by rw [zero_div,add_zero]; exact v.trans small) _ right_mem_uIcc
    rw [zero_div,add_zero] at g
    have e := g.trans (mul_le_mul_of_nonneg_left v (pow_pos A.bp _).le)
    exact ⟨sub_neg.mpr (orbit_inner hv ht (e.trans ((mul_le_mul_of_nonneg_left small
      (pow_pos A.bp _).le).trans h₁)) l),e⟩
  have s := bootstrap z cd start fun t ht q => (step t ht q).1
  exact fun t ht => ⟨sub_neg.mp (s t ht),
    (step t ht fun u m => (s _ (uIcc_subset_Icc z ht m)).le).2⟩

end
end NewtonI.Anchor
