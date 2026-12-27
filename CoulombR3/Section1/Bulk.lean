import CoulombR3.Section1.Probe
import CoulombR3.Section1.SystemWeights

/-!
# Section 1.4: A comparison on prefixes of the exact system

This file formalizes the model and the statement of Proposition `p:bulk`
(Section 1.4, *A comparison on prefixes of the exact system*).

The exact physical system from which the comparison starts is
\[
  X_i' = V_i,\qquad V_i' = \frac1N \sum_{j\ne i} K(X_i-X_j),
  \qquad (X_i,V_i)(0) = (Y_i,U_i)(0),
\]
where `(Y_i,U_i)` are the characteristics of the Vlasov background.  We model it
by a `GroupSystem N` with `N = (N : ℝ)`, `t₀ = 0`, `t₁ = s`, `L₀ = 0`, a single
interaction class, `F = B = g = 0`, and `u = v`; existence of a global classical
solution is an assumption (`IsPhysicalSystem`), exactly as the paper asserts it
from distinct initial positions.  The pair weights `w_{ij}(s)` are the
`GroupSystem.totalWeight` from `SystemWeights.lean` with the fixed horizon `T`
and the fixed weight parameter `A₀`.

The two structural conditions at time `s` are encoded literally:

* **Tree condition** (`IsWeightTreeBound`): for every injection
  `φ : Fin (K0+1) → Fin N` and every tree `T` on `Fin (K0+1)` (hence with
  `K0` edges), the product of the weights of the edges `{φ i, φ j}` is at most
  `N ^ 2`.  This is exactly "every tree on distinct particle indices with `K0`
  edges".
* **Arm condition** (`IsArmFamily`, `armSum`): an arm is a one-edge path
  `i--j` or a two-edge path `i--j--k` on distinct indices.  A collection is a
  finite set of arms rooted at a common `i` whose non-root vertex sets are
  pairwise disjoint.  `armSum` sums the products of the arm weights over all
  such collections of at most `⌊L⌋` arms; `bulkArmCondition` asks that this sum
  is at most `N ^ C_*` for every root `i`.

The main result `proposition_bulk` is stated conditionally on the good event of
Proposition `p:test` (`probeGood`), on the initial support/separation
assumptions, on the two graph conditions, and on the existence of the physical
system.  Its proof is left as `sorry`; all definitions and the structural
helper lemmas in this file are proved.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

universe u

/-! ### Pair weights and their symmetry -/

namespace GroupSystem

variable {k : ℕ} (S : GroupSystem k)

/-- `r_{ij} = r_{ji}`. -/
lemma r_symm (i j : Fin k) : S.r i j = S.r j i := by
  funext t
  unfold GroupSystem.r
  exact norm_sub_rev _ _

/-- `v_{ij} = -v_{ji}`. -/
lemma vRel_symm (i j : Fin k) : S.vRel i j = -S.vRel j i := by
  funext t
  unfold GroupSystem.vRel
  simp [sub_eq_add_neg]

/-- `q_{ij} = q_{ji}`. -/
lemma qScale_symm (i j : Fin k) : S.qScale i j = S.qScale j i := by
  funext t
  unfold GroupSystem.qScale
  have hr : S.r i j t = S.r j i t := by
    simpa using congrFun (S.r_symm i j) t
  have hv : S.vRel i j t = -S.vRel j i t := by
    simpa using congrFun (S.vRel_symm i j) t
  rw [hr, hv, norm_neg]

/-- `I_{ij} = I_{ji}`. -/
lemma I_int_symm (i j : Fin k) (J' : Set ℝ) : S.I_int i j J' = S.I_int j i J' := by
  unfold GroupSystem.I_int
  have h : S.r i j = S.r j i := S.r_symm i j
  simp only [h]

/-- `W_{ij} = W_{ji}`. -/
lemma W_int_symm (i j : Fin k) (J' : Set ℝ) : S.W_int i j J' = S.W_int j i J' := by
  unfold GroupSystem.W_int
  have hr : S.r i j = S.r j i := S.r_symm i j
  have hq : S.qScale i j = S.qScale j i := S.qScale_symm i j
  simp only [hr, hq]

/-- The block weights are symmetric. -/
lemma blockWeight_symm (i j : Fin k) (T A₀ : ℝ) (l : ℕ) :
    S.blockWeight i j T A₀ l = S.blockWeight j i T A₀ l := by
  unfold GroupSystem.blockWeight
  rw [S.I_int_symm i j (blockTrunc T S.N S.t₁ l),
    S.W_int_symm i j (blockTrunc T S.N S.t₁ l), S.r_symm i j, S.qScale_symm i j]

/-- The total pair weights `w_{ij}(s)` are symmetric. -/
lemma totalWeight_symm (i j : Fin k) (T A₀ : ℝ) :
    S.totalWeight i j T A₀ = S.totalWeight j i T A₀ := by
  unfold GroupSystem.totalWeight
  exact Finset.sum_congr rfl fun l _ => S.blockWeight_symm i j T A₀ l

end GroupSystem

/-- The pair weight `w_{ij}(s)` of the physical system, with fixed horizon `T` and
weight parameter `A₀`.  It is `GroupSystem.totalWeight`; the time `s` is the endpoint
`P.t₁`. -/
noncomputable def bulkWeight {k : ℕ} (P : GroupSystem k) (T A₀ : ℝ) (i j : Fin k) : ℝ :=
  P.totalWeight i j T A₀

lemma bulkWeight_symm {k : ℕ} (P : GroupSystem k) (T A₀ : ℝ) (i j : Fin k) :
    bulkWeight P T A₀ i j = bulkWeight P T A₀ j i :=
  P.totalWeight_symm i j T A₀

/-! ### Arms and the arm sum -/

/-- An arm rooted at a fixed `i`: either the one-edge arm `i--j` (`inl j`) or the two-edge
arm `i--j--k` (`inr (j, k)`).  The root `i` is not stored. -/
abbrev Arm (N : ℕ) := (Fin N) ⊕ (Fin N × Fin N)

/-- The non-root vertices of an arm. -/
def Arm.vertices {N : ℕ} : Arm N → Finset (Fin N)
  | Sum.inl j => {j}
  | Sum.inr (j, k) => {j, k}

/-- An arm has distinct vertices. -/
def Arm.Distinct {N : ℕ} : Arm N → Prop
  | Sum.inl _ => True
  | Sum.inr (j, k) => j ≠ k

/-- An arm is valid from root `i` if its vertices are distinct and different from `i`. -/
def Arm.ValidFrom {N : ℕ} (i : Fin N) (a : Arm N) : Prop :=
  i ∉ a.vertices ∧ a.Distinct

/-- The weight product of an arm: `w_{ij}` for `i--j` and `w_{ij} w_{jk}` for `i--j--k`. -/
noncomputable def Arm.weight {N : ℕ} (w : Fin N → Fin N → ℝ) (i : Fin N) :
    Arm N → ℝ
  | Sum.inl j => w i j
  | Sum.inr (j, k) => w i j * w j k

/-- A valid family of arms rooted at `i`: every arm is valid and any two distinct arms
are disjoint away from the root `i`. -/
def IsArmFamily {N : ℕ} (i : Fin N) (σ : Finset (Arm N)) : Prop :=
  (∀ a ∈ σ, Arm.ValidFrom i a) ∧
    ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → Disjoint a.vertices b.vertices

/-- The sum of the products of arm weights over all unordered valid families of at most
`M` arms rooted at `i`.  The empty family contributes `1`. -/
noncomputable def armSum {N : ℕ} (w : Fin N → Fin N → ℝ) (i : Fin N) (M : ℕ) : ℝ := by
  classical
  exact ∑ σ ∈ (Finset.univ : Finset (Finset (Arm N))).filter
      (fun σ => σ.card ≤ M ∧ IsArmFamily i σ),
    ∏ a ∈ σ, Arm.weight w i a

/-- The arm condition at time `s`: for every root `i`, the sum over valid families of at
most `M = ⌊L⌋` arms is at most `N ^ C_*`. -/
noncomputable def bulkArmCondition {k : ℕ} (P : GroupSystem k) (T A₀ : ℝ)
    (M : ℕ) (Cstar : ℝ) : Prop :=
  ∀ i : Fin k, armSum (bulkWeight P T A₀) i M ≤ P.N ^ Cstar

/-! ### Trees and the tree condition -/

/-- The product of the weights of the edges of a tree `T` on `Fin m`, embedded into
`Fin N` by `φ`.  Edges are unordered pairs (`Sym2`). -/
noncomputable def weightTreeProduct {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hw : ∀ i j, w i j = w j i) {m : ℕ} (T : SimpleGraph (Fin m))
    (φ : Fin m → Fin N) : ℝ := by
  classical
  exact ∏ e ∈ T.edgeFinset,
    Sym2.lift ⟨fun a b => w (φ a) (φ b), fun a b => hw (φ a) (φ b)⟩ e

/-- The tree condition: every tree on `K0 + 1` distinct particle indices (equivalently,
every tree with `K0` edges) has weight product at most `R`. -/
noncomputable def IsWeightTreeBound {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hw : ∀ i j, w i j = w j i) (K0 : ℕ) (R : ℝ) : Prop := by
  classical
  exact ∀ (T : SimpleGraph (Fin (K0 + 1))) (φ : Fin (K0 + 1) → Fin N),
    Function.Injective φ → T.IsTree → T.edgeFinset.card = K0 →
      weightTreeProduct w hw T φ ≤ R

/-- The tree condition for the physical pair weights with `K0 = ⌈4/β⌉` and bound `N ^ 2`. -/
noncomputable def bulkTreeCondition {k : ℕ} (P : GroupSystem k) (T A₀ : ℝ)
    (K0 : ℕ) : Prop :=
  IsWeightTreeBound (bulkWeight P T A₀) (bulkWeight_symm P T A₀) K0 (P.N ^ (2 : ℝ))

/-! ### The strong graph -/

/-- The strong graph at time `s`: `i` and `j` are adjacent iff `i ≠ j` and
`w_{ij}(s) > N ^ β`. -/
noncomputable def bulkStrongGraph {k : ℕ} (P : GroupSystem k) (T A₀ β : ℝ) :
    SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ P.N ^ β < bulkWeight P T A₀ i j
  symm := ⟨fun i j h => ⟨h.1.symm, by
    have hw : bulkWeight P T A₀ i j = bulkWeight P T A₀ j i :=
      bulkWeight_symm P T A₀ i j
    exact hw ▸ h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- The connected component of `i` in the strong graph, as a finite set.  Isolated
vertices form singleton components. -/
noncomputable def bulkStrongComponent {k : ℕ} (G : SimpleGraph (Fin k)) (i : Fin k) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun j => G.Reachable i j)

/-- `U` is a union of one or two connected components of `G`. -/
def IsUnionOfOneOrTwoStrongComponents {k : ℕ} (G : SimpleGraph (Fin k))
    (U : Finset (Fin k)) : Prop :=
  ∃ a b : Fin k, U = bulkStrongComponent G a ∪ bulkStrongComponent G b

/-- The set `A` is admissible for `i` in the strong graph `G` if it contains all strong
neighbours of `i`, does not contain `i`, and has cardinality `< 2 K0`. -/
def IsBulkAdmissible {k : ℕ} (G : SimpleGraph (Fin k)) (K0 : ℕ) (i : Fin k)
    (A : Finset (Fin k)) : Prop :=
  i ∉ A ∧ (∀ j, G.Adj i j → j ∈ A) ∧ A.card < 2 * K0

/-! ### The remainder and the true bounds -/

/-- The Coulomb pair force `F_{ij} = N⁻¹ K(X_i - X_j)` of the physical system. -/
noncomputable def bulkPairForce {k : ℕ} (P : GroupSystem k) (i j : Fin k) (t : ℝ) : R3 :=
  P.N⁻¹ • coulombK (P.x i t - P.x j t)

/-- The integrand of the remainder in `(eq:remainder)` for index set `A`. -/
noncomputable def bulkRemainderIntegrand (B : VlasovBackground) {k : ℕ}
    (P : GroupSystem k) (i : Fin k) (A : Finset (Fin k)) (t : ℝ) : R3 := by
  classical
  exact (∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i), bulkPairForce P i j t) -
    B.E t (P.x i t)

/-- The remainder integral `∫_0^t (∑_{j ∉ A ∪ {i}} F_{ij} - E(u,X_i(u))) du`. -/
noncomputable def bulkRemainderIntegral (B : VlasovBackground) {k : ℕ}
    (P : GroupSystem k) (i : Fin k) (A : Finset (Fin k)) (t : ℝ) : R3 :=
  ∫ u in (0 : ℝ)..t, bulkRemainderIntegrand B P i A u

/-- `ρ(t) = N^{-1/2+γ} exp(t/h)`, with `h = (log N)^{-4/5}`. -/
noncomputable def bulkRho (N : ℕ) (γ : ℝ) (t : ℝ) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * Real.exp (t / probeH N)

/-- Total variation of a path on `[0,s]`, as a real number (with the paper's convention). -/
noncomputable def bulkTotalVariation (f : ℝ → R3) (s : ℝ) : ℝ :=
  (eVariationOn f (Icc (0 : ℝ) s)).toReal

/-- Supremum of a real-valued function on `[0,s]`. -/
noncomputable def bulkSupOn (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup (f '' Icc (0 : ℝ) s)

/-- `max_{j ≠ i} sup_{[0,s]} (N r_{ij})⁻¹`. -/
noncomputable def bulkMaxPairInverseSep {k : ℕ} (P : GroupSystem k) (i : Fin k)
    (s : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ j : Fin k, j ≠ i ∧ ∃ t ∈ Icc (0 : ℝ) s,
    x = (P.N * P.r i j t)⁻¹}

/-- The left-hand side of `(eq:truebounds)`. -/
noncomputable def bulkTrueBoundsLHS {k : ℕ} (P : GroupSystem k) (s : ℝ) (i : Fin k) : ℝ :=
  bulkSupOn (fun t => ‖P.x i t‖ + ‖P.v i t‖) s +
    bulkTotalVariation (P.v i) s +
    (∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s)) +
    bulkMaxPairInverseSep P i s

/-- The true bounds `(eq:truebounds)` for a single label `i`. -/
def bulkTrueBounds {k : ℕ} (P : GroupSystem k) (s : ℝ) (i : Fin k) (C : ℝ) : Prop :=
  BoundedVariationOn (P.v i) (Icc (0 : ℝ) s) ∧ bulkTrueBoundsLHS P s i ≤ C

/-! ### The physical system, test groups, and the scales -/

/-- `P` is the exact physical system on `[0,s]` started from the sample point `ω`. -/
def IsPhysicalSystem {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (B : VlasovBackground)
    (S : CharacteristicSample B N Ω) (ω : Ω) (s : ℝ) (P : GroupSystem N) : Prop :=
  0 ≤ s ∧ s ≤ B.T ∧
    P.t₀ = 0 ∧ P.t₁ = s ∧ P.N = (N : ℝ) ∧ P.L₀ = 0 ∧
    P.cls = (fun _ => (0 : ℕ)) ∧
    (∀ i t, P.F i t = 0) ∧ (∀ i t, P.B i t = 0) ∧ (∀ i t, P.g i t = 0) ∧
    P.u = P.v ∧
    (∀ i, P.x i 0 = (S.Z i ω).1) ∧ (∀ i, P.v i 0 = (S.Z i ω).2)

/-- A subsystem on a finite set `U` of labels forms a test group on `[0,s]` as in
Proposition `p:bulk`: it is a `TestGroup` of size at most `kmax` on `[0,s]` with a single
interaction class, whose positions and velocities agree with the physical system, whose
external force is the Vlasov field, whose velocity perturbation is the remainder
integral with `A = U \ {i}`, and whose parameters match the background (`L0`, `C0`,
`Emax`, `G = 1`). -/
def FormsBulkTestGroupOn (B : VlasovBackground) {N : ℕ} (P : GroupSystem N) (s : ℝ)
    (kmax : ℕ) (U : Finset (Fin N)) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin N) (TG : TestGroup m),
    Function.Injective e ∧ m ≤ kmax ∧
      (∀ x : Fin N, x ∈ U ↔ ∃ i : Fin m, e i = x) ∧
      TG.t₀ = 0 ∧ TG.t₁ = s ∧ TG.N = P.N ∧
      TG.L₀ = B.L0 ∧ TG.C₀ = B.C0 ∧ TG.Emax = B.Emax ∧ TG.G = 1 ∧
      TG.cls = (fun _ => (0 : ℕ)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) s, TG.x i t = P.x (e i) t) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) s, TG.v i t = P.v (e i) t) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) s, TG.g i t =
        bulkRemainderIntegral B P (e i) (U.erase (e i)) t) ∧
      (∀ i t, TG.F i t = B.E t (TG.x i t))

/-- The dyadic scale list `2^j N^{-1/2+γ}`, for `0 ≤ j ≤ ⌊γ log N / log 2⌋`. -/
noncomputable def dyadicScale (N : ℕ) (γ : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ)

/-- The number of dyadic scales in the range `(eq:scale)`. -/
noncomputable def dyadicScaleCount (N : ℕ) (γ : ℝ) : ℕ :=
  Nat.floor (γ * Real.log (N : ℝ) / Real.log 2) + 1

/-- The dyadic scale list as a function on `Fin (dyadicScaleCount N γ)`. -/
noncomputable def dyadicScaleList (N : ℕ) (γ : ℝ) :
    Fin (dyadicScaleCount N γ) → ℝ :=
  fun j => dyadicScale N γ (j : ℕ)

/-- Every entry of the dyadic scale list lies in the range `(eq:scale)`. -/
lemma dyadicScale_mem_scaleRange {N : ℕ} {γ : ℝ} (hN : 1 < N) (hγ : 0 ≤ γ)
    (j : Fin (dyadicScaleCount N γ)) :
    (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ dyadicScale N γ (j : ℕ) ∧
      dyadicScale N γ (j : ℕ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hApos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := Real.rpow_pos_of_pos hNpos _
  constructor
  · unfold dyadicScale
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := by
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith [hApos, hpow]
  · unfold dyadicScale
    have hj : (j : ℕ) ≤ Nat.floor (γ * Real.log (N : ℝ) / Real.log 2) := by
      have hjlt : (j : ℕ) < dyadicScaleCount N γ := j.isLt
      unfold dyadicScaleCount at hjlt
      omega
    have hxnonneg : 0 ≤ γ * Real.log (N : ℝ) / Real.log 2 :=
      div_nonneg (mul_nonneg hγ hlogN.le) hlog2.le
    have hjle : ((j : ℕ) : ℝ) ≤ γ * Real.log (N : ℝ) / Real.log 2 := by
      calc ((j : ℕ) : ℝ) ≤ (Nat.floor (γ * Real.log (N : ℝ) / Real.log 2) : ℝ) := by
            exact_mod_cast hj
        _ ≤ γ * Real.log (N : ℝ) / Real.log 2 := Nat.floor_le hxnonneg
    have h2j : (2 : ℝ) ^ (j : ℕ) ≤ (2 : ℝ) ^ (γ * Real.log (N : ℝ) / Real.log 2) := by
      calc (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ ((j : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (γ * Real.log (N : ℝ) / Real.log 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hjle
    have h2N : (2 : ℝ) ^ (γ * Real.log (N : ℝ) / Real.log 2) = (N : ℝ) ^ γ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hNpos]
      congr 1
      field_simp [hlog2.ne']
    have h2jN : (2 : ℝ) ^ (j : ℕ) ≤ (N : ℝ) ^ γ := by
      rw [← h2N]
      exact h2j
    have hmul : (2 : ℝ) ^ (j : ℕ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤
        (N : ℝ) ^ γ * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) :=
      mul_le_mul_of_nonneg_right h2jN hApos.le
    have hsum : (N : ℝ) ^ γ * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) =
        (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    linarith

/-- `K0 = ⌈4/β⌉`. -/
noncomputable def bulkK0 (β : ℝ) : ℕ := Nat.ceil (4 / β)

/-- `k_* = 2 K0`. -/
noncomputable def bulkKStar (β : ℝ) : ℕ := 2 * bulkK0 β

end Section1
end CoulombR3
