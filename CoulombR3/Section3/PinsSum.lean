import CoulombR3.Section3.PinsProjection
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)


variable {κ : Sym2 V → ℝ → Fin m} {E : Sym2 V → Set ℝ}
    {μ : Sym2 V → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

def underlying (P : C → Prop) :=
  (Finset.univ.filter P).image fun X : C => X.1.sub

lemma underlying_iff (P : C → Prop) (H : G.Subgraph) :
    H ∈ underlying P ↔ ∃ X, P X ∧ X.1.sub = H := by simp [underlying]

lemma split_graph (P : C → Prop) (f : C → ℝ) :
    (∑ X, if P X then f X else 0) =
      ∑ H ∈ underlying P, ∑ X ∈ stampFibre P H, f X := by
  let s := Finset.univ.filter P
  let u := fun X : C => X.1.sub
  rw [← Finset.sum_filter]
  have q (H) : stampFibre P H = s.filter (fun X => u X = H) := by ext; simp [s,u,stampFibre]
  simp_rw [q]
  exact (Finset.sum_fiberwise_of_maps_to (s:=s) (t:=underlying P) (g:=u)
    (fun X h => Finset.mem_image_of_mem u h) f).symm

lemma positive_only (P : C → Prop) (W f : C → ℝ) (nn : ∀ X, 0 ≤ W X)
    (zero : ∀ X, W X = 0 → f X = 0) :
    (∑ X, if P X then f X else 0) = ∑ X, if P X ∧ 0 < W X then f X else 0 := by
  apply Finset.sum_congr rfl
  intro X _
  rcases (nn X).eq_or_lt with h|h
  · simp [zero _ h.symm]
  simp [h]

theorem sum_unstamped {M c B L : ℝ} (hl : 0 ≤ L)
    (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ) (ha : ∀ g, 0 ≤ a g)
    (w : Sym2 V → ℝ) (mk : ∀ e l, MeasurableSet {t | κ e t = l})
    (me : ∀ e, MeasurableSet (E e)) (P : C → Prop) :
    let W := weightP (G:=G) M c B L w (binMass G μ κ)
    let Z := selectionZ F A R a W
    let Good : C → Prop := fun X => P X ∧ 0 < W X
    1/2 ≤ (∑ X, if P X then selectionMass F A R a W X * assigned29 μ κ E X else 0) →
    Z/2 ≤ ∑ H ∈ underlying Good, outerWeight F a M w H *
      (timeProduct μ H).real (retained Good κ E H) := by
  intro W Z Good low
  have nn : ∀ X, 0 ≤ W X := weightP_nonneg _ _ _ _ _ _ (fun e l => by
    unfold binMass
    split
    · exact measureReal_nonneg
    split <;> norm_num)
  have zn : 0 ≤ Z := Finset.sum_nonneg fun g _ =>
    mul_nonneg (ha g) (specifiedRankSum_nonneg nn g)
  let f := fun X => selectionMass F A R a W X * assigned29 μ κ E X
  have zero (X) (h : W X = 0) : f X = 0 := by simp [f,selectionMass,h]
  rw [positive_only P W f nn zero] at low
  have h0 : 1/2 ≤ ∑ H ∈ underlying Good, ∑ X ∈ stampFibre Good H, f X := by
    refine low.trans_eq (Eq.trans ?_ (split_graph Good f))
    apply Finset.sum_congr rfl
    intro X _
    by_cases h : P X ∧ 0 < W X <;> simp [Good,h]
  have u := mul_le_mul_of_nonneg_left h0 zn
  rw [← mul_div_assoc,mul_one,Finset.mul_sum] at u
  apply u.trans
  apply Finset.sum_le_sum
  intro H _
  rw [Finset.mul_sum]
  exact stampFibre_bill hl F A R a ha w mk me Good H

end
end CoulombR3.Section3.Pins
