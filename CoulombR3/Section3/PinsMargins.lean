import CoulombR3.Section3.PinsEvents
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


variable {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams}
  {A d M : ℝ} {e : LocalEdge P}


abbrev ActualLaw (B : ExtendedBackground) (A : ℝ) (e : LocalEdge P) :=
  Law (lawOf B A e) (-P.pulseInitialWindow e.left e.right B.Tbar) P.t₁

theorem domain_full (law : ActualLaw B A e) :
    (lawOf B A e).real (domain B e)ᶜ = 0 := by
  let _ := law.finite
  let a := -P.pulseInitialWindow e.left e.right B.Tbar
  have sub : (domain B e)ᶜ ⊆ Iic a ∪ (Iic P.t₁)ᶜ := by
    intro x h
    by_cases b : x ≤ a
    · exact .inl b
    exact .inr (fun v => h ⟨(not_le.mp b).le, v⟩)
  have r := (measureReal_mono (μ:=lawOf B A e) sub).trans (measureReal_union_le _ _)
  rw [measureReal_compl measurableSet_Iic,← Sync.cdf,← Sync.cdf,law.left,law.right] at r
  exact le_antisymm (by linarith) measureReal_nonneg

theorem middle_mass (law : ActualLaw B A e) :
    weight B A e / 2 ≤ (lawOf B A e).real (mid B A e) := by
  let _ := law.finite
  let q := edgeQ e B.T B.Tbar A P.t₁
  have sub : Iic (q (3/4)) ⊆ Iic (q (1/4)) ∪ mid B A e := by
    intro x hx
    by_cases h : x ≤ q (1/4)
    · exact .inl h
    exact .inr ⟨(not_le.mp h).le,hx⟩
  have r := (measureReal_mono (μ:=lawOf B A e) sub).trans (measureReal_union_le _ _)
  have lo : (lawOf B A e).real (Iic (q (1/4))) = (1/4)*weight B A e :=
    law.full (by norm_num : (1/4:ℝ) ∈ Icc 0 1)
  have hi : (lawOf B A e).real (Iic (q (3/4))) = (3/4)*weight B A e :=
    law.full (by norm_num : (3/4:ℝ) ∈ Icc 0 1)
  rw [lo,hi] at r
  linarith

theorem enough (law : ActualLaw B A e) {ν : ℝ} {pr sy : Prop} {U : Set ℝ}
    (h : pr → weight B A e / 20 ≤ (lawOf B A e).real U)
    (tail : centred B u A e → (lawOf B A e).real (centralBand B u e M)ᶜ ≤ weight B A e / 100) :
    weight B A e ≤ 30 * (lawOf B A e).real (restricted B u A M e ν pr sy U) := by
  let _ := law.finite
  have nn : 0 ≤ weight B A e := measureReal_nonneg
  let S := if pr then U else if sy then mid B A e else univ
  have m : weight B A e / 20 ≤ (lawOf B A e).real S := by
    dsimp [S]
    split
    · exact h ‹pr›
    split
    · linarith [middle_mass law]
    change weight B A e / 20 ≤ weight B A e
    linarith
  change weight B A e ≤ 30 * (lawOf B A e).real (S ∩ _)
  split
  · rename_i w
    have sub : S ⊆ S ∩ centralBand B u e M ∪ (centralBand B u e M)ᶜ :=
      fun x hx => (em (x ∈ centralBand B u e M)).imp (fun h => ⟨hx,h⟩) id
    have r := (measureReal_mono (μ:=lawOf B A e) sub).trans (measureReal_union_le _ _)
    linarith [tail w.1]
  rw [inter_univ]
  linarith

theorem combined (law : ActualLaw B A e)
    (point : (lawOf B A e).real (pointFailure B A d e) ≤ P.N^(-d)*weight B A e / 4)
    (far : centred B u A e → (lawOf B A e).real (centralBand B u e (P.N^d))ᶜ ≤
      P.N^(-d)*weight B A e / 4)
    (late : recent B u p e → (lawOf B A e).real (recentBand B A e)ᶜ ≤
      P.N^(-d)*weight B A e / 4) :
    (lawOf B A e).real (exceptions B u p A d e) ≤ P.N^(-d)*weight B A e := by
  let _ := law.finite
  have nn : 0 ≤ P.N^(-d)*weight B A e :=
    mul_nonneg (Real.rpow_nonneg P.hN.le _) measureReal_nonneg
  have add {S : Set ℝ} {R : Prop} (h : R → (lawOf B A e).real S ≤ P.N^(-d)*weight B A e/4) :
      (lawOf B A e).real (if R then S else ∅) ≤ P.N^(-d)*weight B A e/4 := by
    split
    · exact h ‹R›
    rw [measureReal_empty]
    positivity
  unfold exceptions
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (domain_full law).le point)) (add far))) (add late)).trans ?_)
  linarith


end
end CoulombR3.Section3.Pins
