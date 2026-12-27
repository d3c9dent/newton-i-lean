import Mathlib

/-!
# Section 2: Core Definitions

Definitions for Section 2 ("Variational labels and static preparation") of
*Deterministic cold mean-field limits for the unregularized gravitational Newton system*.
-/

open scoped BigOperators NNReal ENNReal
open MeasureTheory

namespace ColdMeanField

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Microscopic spacing scale `h = N^{-1/3}`. -/
noncomputable def hScale (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- Optimal separation constant `d₀ = R (4/3)^{1/3}`. -/
noncomputable def d0 (R : ℝ) : ℝ :=
  R * (4 / 3 : ℝ) ^ (1 / 3 : ℝ)

/-- Three-dimensional Coulomb potential `g(x) = |x|⁻¹` (with `g(0) = 0`). -/
noncomputable def coulombG (x : R3) : ℝ :=
  ‖x‖⁻¹

/-- Gravitational inverse-square force kernel `K(z) = ∇g(z) = -z / |z|³`. -/
noncomputable def forceK (z : R3) : R3 :=
  -(‖z‖ ^ 3)⁻¹ • z

/-- Discrete gravitational force `F_N(y)_i = (1/N) ∑_{j ≠ i} K(y_i - y_j)`. -/
noncomputable def discreteForce {N : ℕ} (y : Fin N → R3) (i : Fin N) : R3 :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, forceK (y i - y j)

/-- Ordered-pair index set `{(i, j) | i < j}` on `Fin N`. -/
def orderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Confined Coulomb energy (eq. 2.1) on finite configurations:
`E_N(Y) = (1/N²) ∑_{i < j} g(Y_i - Y_j) + (1/(2 N R³)) ∑_i |Y_i|²`. -/
noncomputable def energyN (R : ℝ) {N : ℕ} (Y : Fin N → R3) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * (∑ p ∈ orderedPairs N, coulombG (Y p.1 - Y p.2)) +
  (2 * (N : ℝ) * R ^ 3)⁻¹ * ∑ i : Fin N, ‖Y i‖ ^ 2

/-- Extended confined Coulomb energy, equal to `+∞` at collisions (`¬ Injective Y`). -/
noncomputable def energyNExt (R : ℝ) {N : ℕ} (Y : Fin N → R3) : EReal :=
  if Function.Injective Y then (energyN R Y : EReal) else ⊤

/-- A configuration `y : Fin N → R3` is a global minimizer of `energyNExt R`. -/
def IsGlobalMinimizer (R : ℝ) {N : ℕ} (y : Fin N → R3) : Prop :=
  ∀ Y : Fin N → R3, energyNExt R y ≤ energyNExt R Y

/-- Single-label energy `m_i(x) = (1/N) ∑_{j ≠ i} g(x - y_j) + (1/(2 R³)) |x|²`. -/
noncomputable def oneLabelEnergy (R : ℝ) {N : ℕ} (y : Fin N → R3) (i : Fin N) (x : R3) : ℝ :=
  (N : ℝ)⁻¹ * (∑ j ∈ Finset.univ.erase i, coulombG (x - y j)) +
  (2 * R ^ 3)⁻¹ * ‖x‖ ^ 2

/-- Empirical probability measure `ν_N = (1/N) ∑_i δ_{y_i}`. -/
noncomputable def empiricalMeasure {N : ℕ} (y : Fin N → R3) : Measure R3 :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (y i)

/-- Uniform probability density `φ_a = |B_a|⁻¹ 1_{B_a}` on the open ball `B_a(0)`. -/
noncomputable def ballDensity (a : ℝ) (x : R3) : ℝ :=
  if ‖x‖ < a then ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ else 0

/-- Uniform probability measure on `B_a(0)`. -/
noncomputable def ballMeasure (a : ℝ) : Measure R3 :=
  volume.withDensity fun x => ENNReal.ofReal (ballDensity a x)

/-- Explicit ball potential `V_a(x) = (g * φ_a)(x)`:
`3/(2a) - |x|²/(2a³)` for `|x| ≤ a`, and `|x|⁻¹` for `|x| ≥ a`. -/
noncomputable def ballPotential (a : ℝ) (x : R3) : ℝ :=
  if ‖x‖ ≤ a then 3 / (2 * a) - ‖x‖ ^ 2 / (2 * a ^ 3) else ‖x‖⁻¹

/-- Equilibrium excess function `ζ_R(x) = V_R(x) + |x|²/(2R³) - 3/(2R)`. -/
noncomputable def zetaR (R : ℝ) (x : R3) : ℝ :=
  ballPotential R x + ‖x‖ ^ 2 / (2 * R ^ 3) - 3 / (2 * R)

/-- Basic properties of `hScale`, `d0`, `coulombG`, `forceK`, and `orderedPairs`. -/
lemma hScale_pos {N : ℕ} (hN : 0 < N) : 0 < hScale N := by
  unfold hScale
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

lemma hScale_cube {N : ℕ} (hN : 0 < N) : (hScale N) ^ 3 = (N : ℝ)⁻¹ := by
  unfold hScale
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  norm_num
  exact Real.rpow_neg_one (N : ℝ)

lemma d0_pos {R : ℝ} (hR : 0 < R) : 0 < d0 R := by
  unfold d0
  positivity

lemma d0_cube (R : ℝ) : (d0 R) ^ 3 = (4 / 3 : ℝ) * R ^ 3 := by
  unfold d0
  rw [mul_pow, ← Real.rpow_natCast ((4 / 3 : ℝ) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  norm_num
  ring

lemma coulombG_nonneg (x : R3) : 0 ≤ coulombG x := by
  unfold coulombG
  exact inv_nonneg.mpr (norm_nonneg x)

lemma coulombG_neg (x : R3) : coulombG (-x) = coulombG x := by
  unfold coulombG
  rw [norm_neg]

lemma coulombG_sub_comm (x y : R3) : coulombG (x - y) = coulombG (y - x) := by
  rw [← neg_sub, coulombG_neg]

lemma forceK_neg (z : R3) : forceK (-z) = -forceK z := by
  unfold forceK
  simp [norm_neg, smul_neg]

lemma forceK_zero : forceK 0 = 0 := by
  unfold forceK
  simp

lemma sum_orderedPairs_eq_half {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    ∑ p ∈ orderedPairs N, f p.1 p.2 =
      (2 : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j := by
  have h1 :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2), f p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [eq_comm]
  have h2 :
      Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2) =
        orderedPairs N ∪ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1) := by
    ext ⟨i, j⟩
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (orderedPairs N)
      (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have h3 :
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1), f p.1 p.2 =
        ∑ p ∈ orderedPairs N, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _
      exact hsym p.1 p.2
  rw [h1, h2, Finset.sum_union hdisj, h3]
  ring

end ColdMeanField
