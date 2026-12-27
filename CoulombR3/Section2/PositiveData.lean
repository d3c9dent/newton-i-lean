import CoulombR3.Section2.ClassicalBackground
open Set MeasureTheory Function
open scoped RealInnerProductSpace
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section

structure PositiveData (a T : ℝ) where
  ha : 0 < a
  haT : a ≤ T
  hT : T ≤ 1
  E : ℝ → R3 → R3
  J : ℝ → R3 → R3 →L[ℝ] R3
  Hess : ℝ → R3 → R3 →L[ℝ] (R3 →L[ℝ] R3)
  C : ℝ
  D : ℝ → ℝ
  pos : 0 ≤ C
  nn : ∀ t ∈ Icc 0 T, 0 ≤ D t
  integrable : IntegrableOn D (Icc 0 T)
  budget : ∫ t in Icc 0 T, (t+a)*D t ≤ 1/16
  ce : ContinuousOn (uncurry E) (Icc 0 T ×ˢ univ)
  cj : ContinuousOn (uncurry J) (Icc 0 T ×ˢ univ)
  de : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (E t) (J t x) x
  dj : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (J t) (Hess t x) x
  be : ∀ t ∈ Icc 0 T, ∀ x, ‖E t x‖ ≤ C
  bj : ∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ C
  bd : ∀ t ∈ Icc 0 T, ∀ x, ‖J t x‖ ≤ D t
  bh : ∀ t ∈ Icc 0 T, ∀ x, ‖Hess t x‖ ≤ C
  sym : ∀ t ∈ Icc 0 T, ∀ x u v, ⟪J t x u,v⟫ = ⟪u,J t x v⟫
  f : ℝ → PhasePoint → ℝ
  c₀ : ℝ
  cf : ℝ
  hc₀ : 1 ≤ c₀
  hcf : 0 < cf
  fc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  df : ℝ → PhasePoint → (ℝ × PhasePoint) →L[ℝ] ℝ
  derivative : ∀ t ∈ Ioo 0 T, ∀ z, HasFDerivAt (uncurry f) (df t z) (t,z)
  vlasov : ∀ t ∈ Ioo 0 T, ∀ z, df t z (1,z.2,E t z.1) = 0
  phaseD : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ
  phaseDeriv : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (f t) (phaseD t z) z
  derivBound : ∀ t ∈ Icc 0 T, ∀ z, ‖phaseD t z‖ ≤ cf
  nonneg : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z
  bounded : ∀ t ∈ Icc 0 T, ∀ z, f t z ≤ cf
  support : ∀ t ∈ Icc 0 T, ∀ z, f t z ≠ 0 → ‖z.1‖ + ‖z.2‖ ≤ c₀
  prob : IsProbabilityMeasure (phaseDensity (f 0))
  poisson : ∀ t ∈ Icc 0 T, ∀ x : R3,
    Integrable (fun z : PhasePoint => f t z • coulombK (x - z.1)) volume ∧
    E t x = ∫ z, f t z • coulombK (x - z.1)

namespace PositiveData
variable {a T : ℝ} (P : PositiveData a T)

def solution : Solution a T where
  ha := P.ha
  haT := P.haT
  hT := P.hT
  E := P.E
  J := P.J
  Hess := P.Hess
  C := P.C
  pos := P.pos
  ce := P.ce
  cj := P.cj
  de := P.de
  dj := P.dj
  be := P.be
  bj := P.bj
  bh := P.bh
  sym := P.sym
  f := P.f
  c₀ := P.c₀
  cf := P.cf
  hc₀ := P.hc₀
  hcf := P.hcf
  fc := P.fc
  df := P.df
  derivative := P.derivative
  vlasov := P.vlasov
  phaseD := P.phaseD
  phaseDeriv := P.phaseDeriv
  derivBound := P.derivBound
  nonneg := P.nonneg
  bounded := P.bounded
  support := P.support
  prob := P.prob
  poisson := P.poisson
  D := (Icc 0 T).indicator P.D
  nn t := by
    by_cases h : t ∈ Icc 0 T
    · simpa [h] using P.nn t h
    · simp [h]
  neg t h := indicator_of_notMem (fun ht : t ∈ Icc 0 T => not_lt.mpr ht.1 h) _
  integrable := P.integrable.congr_fun (fun t ht => (indicator_of_mem ht P.D).symm) measurableSet_Icc
  bd t ht x := by rw [indicator_of_mem ht]; exact P.bd t ht x
  budget := by
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc ?_)) P.budget
    intro t ht
    simp [ht]

def extended := P.solution.extended
end PositiveData
end
end CoulombR3.Section2.Background
