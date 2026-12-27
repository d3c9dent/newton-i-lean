import NewtonI.Predict.Energy
import NewtonI.Passage.Integration

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

structure Pivot where
  s : ℝ
  τ : ℝ
  nearest : τ ∈ Icc 0 s

abbrev Pivot.J₀ (P : Pivot) := Icc 0 P.s
lemma Pivot.time (P : Pivot) : 0 ≤ P.s := P.nearest.1.trans P.nearest.2

structure Side (P : Pivot) where
  l : ℝ
  t : ℝ → ℝ
  nn : 0 ≤ l
  ct : Continuous t
  mem : ∀ x ∈ Icc 0 l, t x ∈ P.J₀
  dist : ∀ x ∈ Icc 0 l, |t x - P.τ| = x

namespace Pivot
variable (P : Pivot)

def left : Side P where
  l := P.τ
  t x := P.τ - x
  nn := P.nearest.1
  ct := by fun_prop
  mem x hx := ⟨sub_nonneg.mpr hx.2,by linarith [P.nearest.2,hx.1]⟩
  dist x hx := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hx.1]

def right : Side P where
  l := P.s-P.τ
  t x := P.τ + x
  nn := sub_nonneg.mpr P.nearest.2
  ct := by fun_prop
  mem x hx := ⟨add_nonneg P.nearest.1 hx.1,by linarith [hx.2]⟩
  dist x hx := by rw [add_sub_cancel_left,abs_of_nonneg hx.1]

def tail (d : ℝ) := P.J₀ ∩ {t | d ≤ |t-P.τ|}

lemma sides (f : ℝ → ℝ) (h : IntegrableOn f P.J₀) :
    (∫ t in (0:ℝ)..P.s, f t) =
     (∫ x in (0:ℝ)..P.left.l, f (P.left.t x)) + ∫ x in (0:ℝ)..P.right.l, f (P.right.t x) := by
  change _ = (∫ x in (0:ℝ)..P.τ, f (P.τ-x)) + ∫ x in (0:ℝ)..P.s-P.τ, f (P.τ+x)
  rw [intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
    sub_self,sub_zero,add_zero,add_sub_cancel]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le P.nearest.1).mpr
      (h.mono_set (Icc_subset_Icc_right P.nearest.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le P.nearest.2).mpr
      (h.mono_set (Icc_subset_Icc_left P.nearest.1)))).symm

lemma both {f : ℝ → ℝ} {B : ℝ} (h : ContinuousOn f P.J₀)
    (hb : ∀ J : Side P, (∫ x in (0:ℝ)..J.l, f (J.t x)) ≤ B) :
    (∫ t in (0:ℝ)..P.s, f t) ≤ 2*B := by
  rw [P.sides _ h.integrableOn_Icc]
  linarith [hb P.left,hb P.right]

lemma tails {f : ℝ → ℝ} {d B : ℝ} (h : ContinuousOn f P.J₀) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hb : ∀ J : Side P, d ≤ J.l → (∫ x in d..J.l, f (J.t x)) ≤ B) :
    (∫ t in P.tail d, f t) ≤ 2*B := by
  have hm : MeasurableSet {t | d ≤ |t-P.τ|} :=
    measurableSet_le measurable_const (measurable_id.sub measurable_const).abs
  let g := {t | d ≤ |t-P.τ|}.indicator f
  have he (J : Side P) : (∫ x in (0:ℝ)..J.l, g (J.t x)) ≤ B := by
    have he' : (∫ x in (0:ℝ)..J.l, g (J.t x)) =
        ∫ x in (0:ℝ)..J.l, (Ici d).indicator (fun z => f (J.t z)) x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le J.nn]
      intro x hx
      simp [g,Set.indicator,J.dist _ hx]
    rw [he',intervalIntegral.integral_of_le J.nn,← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Ici,
      show Icc 0 J.l ∩ Ici d = Icc d J.l by ext x; simp; grind]
    rcases le_or_gt d J.l with hc|hc
    · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hc]
      exact hb J hc
    · rw [Icc_eq_empty_of_lt hc,setIntegral_empty]; exact hB
  rw [tail,← setIntegral_indicator hm,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le P.time,
    P.sides _ (h.integrableOn_Icc.indicator hm)]
  change (∫ x in (0:ℝ)..P.left.l, g (P.left.t x)) + (∫ x in (0:ℝ)..P.right.l, g (P.right.t x)) ≤ _
  linarith [he P.left,he P.right]

end Pivot

namespace Pivot
variable (P : Pivot) {f : ℝ → ℝ}

lemma far (h : ContinuousOn f P.J₀) (hd : 0 < d) (hB : 0 ≤ b)
    (k : ∀ t ∈ P.J₀, 0 < |t-P.τ| → f t ≤ b * (|t-P.τ|^2)⁻¹) :
    (∫ t in P.tail d, f t) ≤ 2*(b/d) := by
  apply P.tails h hd.le (by positivity)
  intro J hl
  apply Passage.Integrate.inverse_two (h.comp J.ct.continuousOn (fun _ hx => J.mem _ hx)) hd hl hB
  intro t ht
  have e := Icc_subset_Icc_left hd.le ht
  have v := J.dist t e
  simpa only [comp_apply,v] using k _ (J.mem _ e) (v.symm ▸ hd.trans_le ht.1)

lemma entire (h : ContinuousOn f P.J₀) (hd : 0 < d) (hA : 0 ≤ a) (hB : 0 ≤ b)
    (base : ∀ t ∈ P.J₀, f t ≤ a)
    (k : ∀ t ∈ P.J₀, 0 < |t-P.τ| → f t ≤ b * (|t-P.τ|^2)⁻¹) :
    (∫ t in P.J₀, f t) ≤ 2*(a*d+b/d) := by
  rw [J₀,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le P.time]
  apply P.both h
  intro J
  have hc : ContinuousOn (fun t => f (J.t t)) (Icc 0 J.l) :=
    h.comp J.ct.continuousOn (fun _ hx => J.mem _ hx)
  apply Passage.Integrate.const hc J.nn hd.le hA (by positivity) (fun _ ht _ => base _ (J.mem _ ht))
  intro hl
  apply Passage.Integrate.inverse_two hc hd hl hB
  intro t ht
  have e := Icc_subset_Icc_left hd.le ht
  have v := J.dist t e
  have y := k _ (J.mem _ e) (v.symm ▸ hd.trans_le ht.1)
  simpa only [v] using y

end Pivot

end
end NewtonI.Predict
