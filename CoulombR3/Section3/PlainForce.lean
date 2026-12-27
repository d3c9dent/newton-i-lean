import CoulombR3.Section3.PlainMotion
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

open Section2.Particles Diagonal Orbit TreeVolume Repeat
variable {P : X → GroupSystem n} {B : ExtendedBackground} {U : Calibration}
  {p : LocalTestParams} {A d : ℝ} {t : X → ℝ} {j : Sym2 (Fin n)}

namespace Paths
variable (h : Paths B P)
include h

lemma background (m : Measurable t) (v : ∀ x, t x ∈ Icc 0 (P x).t₁) (i : Fin n) :
    Measurable fun x => B.E (t x) ((P x).x i (t x)) := by
  let R := Icc (0:ℝ) B.T ×ˢ (univ : Set R3)
  have e : (fun x => B.E (t x) ((P x).x i (t x))) =
      (R.piecewise (uncurry B.E) (fun _ => 0)) ∘ (fun x => (t x,(P x).x i (t x))) := by
    funext x
    exact (piecewise_eq_of_mem R (uncurry B.E) (fun _ => 0) (show (t x,(P x).x i (t x)) ∈ R from
      ⟨⟨(v x).1,(v x).2.trans (h.endT x)⟩,mem_univ _⟩)).symm
  rw [e]
  exact (B.hE_cont.measurable_piecewise continuousOn_const
    (measurableSet_Icc.prod MeasurableSet.univ)).comp (m.prodMk (h.pos m v i))

lemma remainder (i : Fin n) (S : Finset (Fin n))
    (m : Measurable t) (v : ∀ x, t x ∈ Icc 0 (P x).t₁) :
    Measurable fun x => bulkRemainderIntegrand B.toVlasovBackground (P x) i S (t x) := by
  refine Measurable.sub (Finset.measurable_sum _ (fun j _ => ?_)) (h.background m v i)
  have p : Measurable (fun x => (P x).N) := by simp only [fun x => (h.flow x).size]; fun_prop
  exact p.inv.smul (measurable_coulombK.comp ((h.pos m v i).sub (h.pos m v j)))

lemma primitive (i : Fin n) (S : Finset (Fin n)) (m : Measurable t)
    (v : ∀ x, t x ∈ Icc 0 (P x).t₁) :
    Measurable fun x => bulkRemainderIntegral B.toVlasovBackground (P x) i S (t x) := by
  let J := {a : X × ℝ | 0 < a.2 ∧ a.2 ≤ t a.1}
  let s := fun a : X × ℝ => clampAt 0 (P a.1).t₁ a.2
  have ms : Measurable s := (measurable_snd.max measurable_const).min (h.stop.comp measurable_fst)
  have mj : MeasurableSet J := (measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_snd (α:=X))).inter
    (measurableSet_le measurable_snd (m.comp measurable_fst))
  let f := fun a : X × ℝ => bulkRemainderIntegrand B.toVlasovBackground (P a.1) i S (s a)
  have mf : Measurable f := (h.along Prod.fst measurable_fst).remainder i S ms
    (fun _ => clamp_mem (h.nn _) _)
  have e : (fun x => bulkRemainderIntegral B.toVlasovBackground (P x) i S (t x)) =
      fun x => ∫ u, J.indicator f (x,u) := by
    funext x
    rw [bulkRemainderIntegral,intervalIntegral.integral_of_le (v x).1,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    dsimp only
    by_cases l : u ∈ Ioc 0 (t x)
    · have eq : s (x,u) = u := clamp_on ⟨l.1.le,l.2.trans (v x).2⟩
      rw [indicator_of_mem l,indicator_of_mem (show (x,u) ∈ J from l)]
      unfold f; rw [eq]
    rw [indicator_of_notMem l,indicator_of_notMem (show (x,u) ∉ J from l)]
  rw [e]
  exact ((mf.indicator mj).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

lemma correction (i j : Fin n) (m : Measurable t)
    (v : ∀ x, t x ∈ Icc 0 (P x).t₁) :
    Measurable fun x => localPairCorrection B.toVlasovBackground (P x) i j (t x) :=
  (h.primitive i {j} m v).sub (h.primitive j {i} m v)
end Paths

end
end CoulombR3.Section3.FirstEquality
