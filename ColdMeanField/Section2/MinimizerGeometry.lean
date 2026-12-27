import ColdMeanField.Section2.Defs
import ColdMeanField.Section2.CrossProduct

/-!
# Section 2: Lemma 2.1 (Existence and Exact Geometry of Minimizing Labels)

Formalizes Lemma 2.1 of Section 2:
- Existence of global minimizers of `E_N` for every `N ≥ 2` and `R > 0`, with distinct positions.
- Eq. (2.2): First-order optimality `F_N(y)_i = -R⁻³ y_i` and center of mass `∑_i y_i = 0`.
- Eq. (2.4): Hessian spectral bounds `0 ≤ H_N := DF_N(y) + R⁻³ I ≤ 3 R⁻³ I` and optimal
  minimum pair separation `min_{i ≠ j} |y_i - y_j| ≥ d₀ h` with `d₀ = R (4/3)^{1/3}`.
- Eq. (2.5): Logarithmic neighbor sum bound
  `max_i (1/N) ∑_{j ≠ i} |y_i - y_j|⁻³ ≤ (81/4) R⁻³ (1 + log N)`.

(Eq. (2.3), the support bound `max_i |y_i| ≤ R √(3 - 2/N)` and energy upper bound
`E_N(y) ≤ 9/(10R) - 3/(5NR)`, are proved in `MinimizerBounds.lean` using the 3D shell and ball
potentials from `NewtonShell.lean`.)
-/

open scoped BigOperators Matrix RealInnerProductSpace ENNReal
open MeasureTheory

namespace ColdMeanField

lemma mem_orderedPairs {N : ℕ} {p : Fin N × Fin N} :
    p ∈ orderedPairs N ↔ p.1 < p.2 := by
  simp [orderedPairs]

/-! ### Part 1: Existence of global minimizers -/

/-- A concrete collision-free trial configuration along the first coordinate axis. -/
noncomputable def lineConfig (N : ℕ) : Fin N → R3 :=
  fun i => EuclideanSpace.single (0 : Fin 3) (i : ℝ)

lemma lineConfig_apply_zero (N : ℕ) (i : Fin N) :
    (lineConfig N i).ofLp 0 = (i : ℝ) := by
  simp [lineConfig, EuclideanSpace.single]

lemma lineConfig_injective (N : ℕ) : Function.Injective (lineConfig N) := by
  intro i j hij
  have h0 : (lineConfig N i).ofLp 0 = (lineConfig N j).ofLp 0 := congrArg (fun x => x.ofLp 0) hij
  rw [lineConfig_apply_zero, lineConfig_apply_zero] at h0
  exact Fin.ext (Nat.cast_injective h0)

lemma lineConfig_dist_ge_one {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    1 ≤ ‖lineConfig N i - lineConfig N j‖ := by
  have hcoord : ‖(lineConfig N i - lineConfig N j).ofLp 0‖ ≤ ‖lineConfig N i - lineConfig N j‖ :=
    PiLp.norm_apply_le (lineConfig N i - lineConfig N j) 0
  refine le_trans ?_ hcoord
  rw [PiLp.sub_apply, lineConfig_apply_zero, lineConfig_apply_zero, Real.norm_eq_abs]
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
    have h1r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h1 : (j : ℕ) + 1 ≤ (i : ℕ) := hgt
    have h1r : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma energyN_nonneg {R : ℝ} (hR : 0 < R) {N : ℕ} (Y : Fin N → R3) :
    0 ≤ energyN R Y := by
  unfold energyN
  have h1 : 0 ≤ ∑ p ∈ orderedPairs N, coulombG (Y p.1 - Y p.2) :=
    Finset.sum_nonneg fun p _ => coulombG_nonneg _
  have h2 : 0 ≤ ∑ i : Fin N, ‖Y i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  positivity

/-- Every global minimizer for `R > 0`, `N ≥ 2` has distinct positions (`Function.Injective y`). -/
lemma IsGlobalMinimizer.injective {R : ℝ} {N : ℕ} {y : Fin N → R3}
    (hy : IsGlobalMinimizer R y) : Function.Injective y := by
  by_contra hnot
  have htop : energyNExt R y = ⊤ := by simp [energyNExt, hnot]
  have hle := hy (lineConfig N)
  rw [htop] at hle
  have hfin : energyNExt R (lineConfig N) = (energyN R (lineConfig N) : EReal) := by
    simp [energyNExt, lineConfig_injective N]
  rw [hfin] at hle
  exact (EReal.coe_lt_top (energyN R (lineConfig N))).not_ge hle

/-- Every global minimizer minimizes `energyN R` over all injective configurations. -/
lemma IsGlobalMinimizer.le_energyN {R : ℝ} {N : ℕ} {y : Fin N → R3}
    (hy : IsGlobalMinimizer R y) {Y : Fin N → R3} (hY : Function.Injective Y) :
    energyN R y ≤ energyN R Y := by
  have hle := hy Y
  simp only [energyNExt, hy.injective, hY, ↓reduceIte] at hle
  exact EReal.coe_le_coe_iff.mp hle

lemma continuousOn_finset_sum' {α X : Type*} [TopologicalSpace X] {K : Set X}
    (s : Finset α) (g : α → X → ℝ) (hg : ∀ a ∈ s, ContinuousOn (g a) K) :
    ContinuousOn (fun x => ∑ a ∈ s, g a x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have : (fun x => ∑ b ∈ insert a s, g b x) = fun x => g a x + ∑ b ∈ s, g b x := by
      ext x; exact Finset.sum_insert ha
    rw [this]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

private lemma energyN_gt_of_norm_gt {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {N : ℕ} (hN : 0 < N)
    {Y : Fin N → R3} {i : Fin N} (hi : Real.sqrt (2 * (N : ℝ) * R ^ 3 * (M + 1)) < ‖Y i‖) :
    M < energyN R Y := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnn : 0 ≤ 2 * (N : ℝ) * R ^ 3 * (M + 1) := by positivity
  have hsq : 2 * (N : ℝ) * R ^ 3 * (M + 1) < ‖Y i‖ ^ 2 := by
    calc 2 * (N : ℝ) * R ^ 3 * (M + 1)
        = (Real.sqrt (2 * (N : ℝ) * R ^ 3 * (M + 1))) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < ‖Y i‖ ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * (N : ℝ) * R ^ 3 * (M + 1))]) hi
  have hsum_le : ‖Y i‖ ^ 2 ≤ ∑ k : Fin N, ‖Y k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖Y k‖) (Finset.mem_univ i)
  have hpair_nn : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ orderedPairs N, coulombG (Y p.1 - Y p.2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => coulombG_nonneg _)
  have hden : 0 < 2 * (N : ℝ) * R ^ 3 := by positivity
  have hconf : M + 1 < (2 * (N : ℝ) * R ^ 3)⁻¹ * ∑ k : Fin N, ‖Y k‖ ^ 2 := by
    rw [lt_inv_mul_iff₀ hden]
    exact lt_of_lt_of_le hsq hsum_le
  unfold energyN
  linarith

private lemma energyN_gt_of_dist_lt {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {N : ℕ} (hN : 0 < N)
    {Y : Fin N → R3} (hY_inj : Function.Injective Y) {i j : Fin N} (hij : i ≠ j)
    (hdist : ‖Y i - Y j‖ < ((N : ℝ) ^ 2 * (M + 1))⁻¹) :
    M < energyN R Y := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpos_dist : 0 < ‖Y i - Y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (hY_inj h))
  obtain ⟨a, b, hab, hnorm_eq⟩ : ∃ a b : Fin N, a < b ∧ ‖Y a - Y b‖ = ‖Y i - Y j‖ := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, rfl⟩
    · exact ⟨j, i, hgt, norm_sub_rev (Y j) (Y i)⟩
  have hmem : (a, b) ∈ orderedPairs N := mem_orderedPairs.mpr hab
  have hden : 0 < (N : ℝ) ^ 2 * (M + 1) := by positivity
  have hterm : (N : ℝ) ^ 2 * (M + 1) < coulombG (Y a - Y b) := by
    unfold coulombG
    rw [hnorm_eq]
    exact (lt_inv_comm₀ hden hpos_dist).mpr hdist
  have hsum_le : coulombG (Y a - Y b) ≤ ∑ p ∈ orderedPairs N, coulombG (Y p.1 - Y p.2) := by
    rw [← Finset.add_sum_erase (orderedPairs N) (fun p => coulombG (Y p.1 - Y p.2)) hmem]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => coulombG_nonneg (Y p.1 - Y p.2))
  have hconf_nn : 0 ≤ (2 * (N : ℝ) * R ^ 3)⁻¹ * ∑ k : Fin N, ‖Y k‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hN2 : 0 < (N : ℝ) ^ 2 := by positivity
  have hpair : M + 1 < ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ orderedPairs N, coulombG (Y p.1 - Y p.2) := by
    rw [lt_inv_mul_iff₀ hN2]
    exact lt_of_lt_of_le hterm hsum_le
  rw [energyN]
  exact lt_of_lt_of_le (lt_trans (lt_add_one M) hpair) (le_add_of_nonneg_right hconf_nn)

/-- **Lemma 2.1 (Existence)**: For every `R > 0` and `N ≥ 2`, a global minimizer of `E_N` exists. -/
theorem exists_globalMinimizer {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 2 ≤ N) :
    ∃ y : Fin N → R3, IsGlobalMinimizer R y := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let Y₀ := lineConfig N
  let M : ℝ := energyN R Y₀
  have hM : 0 ≤ M := energyN_nonneg hR Y₀
  let B : ℝ := max (Real.sqrt (2 * (N : ℝ) * R ^ 3 * (M + 1))) (N : ℝ)
  let δ : ℝ := min (((N : ℝ) ^ 2 * (M + 1))⁻¹) (1 / 2)
  have hB_pos : 0 < B := lt_of_lt_of_le hNpos (le_max_right _ _)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  let K : Set (Fin N → R3) :=
    {Y | (∀ i, ‖Y i‖ ≤ B) ∧ (∀ i j, i ≠ j → δ ≤ ‖Y i - Y j‖)}
  have hY₀_mem : Y₀ ∈ K := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hnorm : ‖Y₀ i‖ = (i : ℝ) := by
        simp [Y₀, lineConfig]
      rw [hnorm]
      exact le_trans (Nat.cast_le.mpr (Nat.le_of_lt i.isLt)) (le_max_right _ _)
    · exact le_trans (min_le_right _ _) (le_trans (by norm_num) (lineConfig_dist_ge_one hij))
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {Y : Fin N → R3 | ∀ i, ‖Y i‖ ≤ B} := by
      have : {Y : Fin N → R3 | ∀ i, ‖Y i‖ ≤ B} = ⋂ i : Fin N, {Y | ‖Y i‖ ≤ B} := by
        ext Y; simp
      rw [this]
      exact isClosed_iInter fun i =>
        isClosed_le ((continuous_apply i).norm) continuous_const
    have h2 : IsClosed {Y : Fin N → R3 | ∀ i j, i ≠ j → δ ≤ ‖Y i - Y j‖} := by
      have : {Y : Fin N → R3 | ∀ i j, i ≠ j → δ ≤ ‖Y i - Y j‖} =
          ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j), {Y | δ ≤ ‖Y i - Y j‖} := by
        ext Y; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (((continuous_apply i).sub (continuous_apply j)).norm)
    exact h1.inter h2
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨B, fun Y hY => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_pos.le]
    exact hY.1
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hcont : ContinuousOn (energyN R) K := by
    have h1 : ContinuousOn
        (fun Y : Fin N → R3 => ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ orderedPairs N, coulombG (Y p.1 - Y p.2)) K := by
      refine ContinuousOn.const_mul (continuousOn_finset_sum' _ _ fun p hp => ?_) _
      have hp' : p.1 < p.2 := mem_orderedPairs.mp hp
      have hne : p.1 ≠ p.2 := ne_of_lt hp'
      have hsub : ContinuousOn (fun Y : Fin N → R3 => ‖Y p.1 - Y p.2‖) K :=
        (((continuous_apply p.1).sub (continuous_apply p.2)).norm).continuousOn
      exact hsub.inv₀ fun Y hY => ne_of_gt (lt_of_lt_of_le hδ_pos (hY.2 p.1 p.2 hne))
    have h2 : ContinuousOn
        (fun Y : Fin N → R3 => (2 * (N : ℝ) * R ^ 3)⁻¹ * ∑ i : Fin N, ‖Y i‖ ^ 2) K := by
      refine ContinuousOn.const_mul (continuousOn_finset_sum' _ _ fun i _ => ?_) _
      exact (((continuous_apply i).norm).pow 2).continuousOn
    exact h1.add h2
  obtain ⟨y, hyK, hyMin⟩ := hK_compact.exists_isMinOn ⟨Y₀, hY₀_mem⟩ hcont
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have hpos : 0 < ‖y i - y j‖ := lt_of_lt_of_le hδ_pos (hyK.2 i j hne)
    simp [hij] at hpos
  refine ⟨y, fun Y => ?_⟩
  by_cases hY_inj : Function.Injective Y
  · simp only [energyNExt, hy_inj, hY_inj, ↓reduceIte, EReal.coe_le_coe_iff]
    by_cases hYK : Y ∈ K
    · exact hyMin hYK
    · have hy_le_M : energyN R y ≤ M := hyMin hY₀_mem
      refine le_trans hy_le_M (le_of_lt ?_)
      simp only [K, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hYK
      rcases hYK with ⟨i, hi⟩ | ⟨i, j, hij, hdist⟩
      · exact energyN_gt_of_norm_gt hR hM (by omega) (lt_of_le_of_lt (le_max_left _ _) hi)
      · exact energyN_gt_of_dist_lt hR hM (by omega) hY_inj hij (lt_of_lt_of_le hdist (min_le_left _ _))
  · simp [energyNExt, hY_inj]

/-! ### Part 2: First-order and second-order directional derivatives of `g` -/

/-- First directional derivative of `t ↦ ‖w + t • u‖⁻¹` at `t` when `w + t • u ≠ 0`. -/
lemma hasDerivAt_coulombG_line (w u : R3) (t : ℝ) (hwt : w + t • u ≠ 0) :
    HasDerivAt (fun s : ℝ => coulombG (w + s • u))
      (-‖w + t • u‖ ^ (-3 : ℤ) * ⟪w + t • u, u⟫) t := by
  have hq : ∀ s : ℝ, ‖w + s • u‖ ^ 2 = ‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2 := by
    intro s
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hpos : 0 < ‖w + t • u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwt)
  have hfn : (fun s : ℝ => coulombG (w + s • u)) =
      (fun s : ℝ => (‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
    ext s
    unfold coulombG
    rw [← hq s]
    have hnn : 0 ≤ ‖w + s • u‖ := norm_nonneg _
    rw [← Real.rpow_natCast ‖w + s • u‖ 2, ← Real.rpow_mul hnn]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hfn]
  have hpoly : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2)
      (2 * ⟪w + t • u, u⟫) t := by
    have h1 : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2)
        (0 + 2 * 1 * ⟪w, u⟫ + (2 * t ^ 1) * ‖u‖ ^ 2) t := by
      refine ((hasDerivAt_const t (‖w‖ ^ 2)).add
        (((hasDerivAt_id t).const_mul 2).mul_const ⟪w, u⟫)).add
        ((hasDerivAt_pow 2 t).mul_const (‖u‖ ^ 2))
    convert h1 using 1
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hrpow := HasDerivAt.rpow_const hpoly (p := -(1 / 2 : ℝ))
    (Or.inl (by rw [← hq t]; exact ne_of_gt hpos))
  convert hrpow using 1
  rw [← hq t]
  have hnn : 0 ≤ ‖w + t • u‖ := norm_nonneg _
  rw [← Real.rpow_natCast ‖w + t • u‖ 2, ← Real.rpow_mul hnn]
  have hexp : ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) - 1) = (-3 : ℤ) := by norm_num
  rw [hexp, Real.rpow_intCast]
  ring

/-- Second directional derivative of `t ↦ ‖w + t • u‖⁻¹` at `t = 0` when `w ≠ 0`. -/
lemma hasDerivAt_coulombG_line_deriv_zero (w u : R3) (hw : w ≠ 0) :
    HasDerivAt (fun t : ℝ => -‖w + t • u‖ ^ (-3 : ℤ) * ⟪w + t • u, u⟫)
      (‖w‖ ^ (-3 : ℤ) * (3 * (⟪w, u⟫ / ‖w‖) ^ 2 - ‖u‖ ^ 2)) 0 := by
  have hq : ∀ s : ℝ, ‖w + s • u‖ ^ 2 = ‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2 := by
    intro s
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hnw
  have hfn : (fun s : ℝ => -‖w + s • u‖ ^ (-3 : ℤ) * ⟪w + s • u, u⟫) =
      (fun s : ℝ => -((‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ))) *
        (⟪w, u⟫ + s * ‖u‖ ^ 2)) := by
    ext s
    rw [← hq s, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ ‖w + s • u‖ := norm_nonneg _
    rw [← Real.rpow_natCast ‖w + s • u‖ 2, ← Real.rpow_mul hnn]
    have hexp : ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = (-3 : ℤ) := by norm_num
    rw [hexp, Real.rpow_intCast]
  rw [hfn]
  have hpoly : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2)
      (2 * ⟪w, u⟫) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2)
        (0 + 2 * 1 * ⟪w, u⟫ + (2 * (0 : ℝ) ^ 1) * ‖u‖ ^ 2) 0 := by
      refine ((hasDerivAt_const 0 (‖w‖ ^ 2)).add
        (((hasDerivAt_id 0).const_mul 2).mul_const ⟪w, u⟫)).add
        ((hasDerivAt_pow 2 0).mul_const (‖u‖ ^ 2))
    convert h1 using 1
    ring
  have hrpow := HasDerivAt.rpow_const hpoly (p := -(3 / 2 : ℝ))
    (Or.inl (by simp [ne_of_gt hpos]))
  have hneg_rpow : HasDerivAt
      (fun s : ℝ => -((‖w‖ ^ 2 + 2 * s * ⟪w, u⟫ + s ^ 2 * ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ))))
      (-((2 * ⟪w, u⟫) * (-(3 / 2 : ℝ)) * (‖w‖ ^ 2 + 2 * 0 * ⟪w, u⟫ + 0 ^ 2 * ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ) - 1))) 0 :=
    hrpow.neg
  have hlin : HasDerivAt (fun s : ℝ => ⟪w, u⟫ + s * ‖u‖ ^ 2) (‖u‖ ^ 2) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) ⟪w, u⟫).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (‖u‖ ^ 2))
    convert h1 using 1
    ring
  have hprod := hneg_rpow.mul hlin
  convert hprod using 1
  simp only [mul_zero, add_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0)]
  have h1 : (‖w‖ ^ 2) ^ (-(3 / 2 : ℝ) - 1) = (‖w‖ ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hnw.le]
    have : ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ) - 1) = -((5 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_neg hnw.le, Real.rpow_natCast]
  have h2 : (‖w‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (‖w‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hnw.le]
    have : ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_neg hnw.le, Real.rpow_natCast]
  have h3 : ‖w‖ ^ (-3 : ℤ) = (‖w‖ ^ 3)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  rw [h1, h2, h3]
  have hnw_ne : ‖w‖ ≠ 0 := ne_of_gt hnw
  field_simp [hnw_ne]
  ring

/-- Second derivative test for a 1D local minimum at `0`. -/
lemma second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {f'' : ℝ}
    (hmin : IsLocalMin f 0)
    (hderiv : ∀ᶠ t in nhds 0, HasDerivAt f (f' t) t)
    (hderiv2 : HasDerivAt f' f'' 0) :
    0 ≤ f'' := by
  by_contra hlt
  push Not at hlt
  have hf'0 : f' 0 = 0 := hmin.hasDerivAt_eq_zero hderiv.self_of_nhds
  have hsub_compl : Set.Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ) := fun t (ht : 0 < t) => ne_of_gt ht
  have hslope : Filter.Tendsto (fun t => (f' t - f' 0) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds f'') :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv2).mono_left (nhdsWithin_mono 0 hsub_compl)
      |>.congr' (by filter_upwards [self_mem_nhdsWithin] with t _; simp [div_eq_inv_mul])
  have hf'_neg : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), f' t < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with t ht htpos
    rw [hf'0, sub_zero, div_lt_iff₀ htpos] at ht
    linarith
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hf'_neg
  obtain ⟨δ₁, hδ₁, h1⟩ := hf'_neg
  rw [Metric.eventually_nhds_iff] at hderiv
  obtain ⟨δ₂, hδ₂, h2⟩ := hderiv
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ₃, hδ₃, h3⟩ := hmin
  let ε : ℝ := min δ₁ (min δ₂ δ₃) / 2
  have hmin_pos : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hε_pos : 0 < ε := half_pos hmin_pos
  have hε_lt₁ : ε < δ₁ := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
  have hε_lt₂ : ε < δ₂ :=
    lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt₃ : ε < δ₃ :=
    lt_of_lt_of_le (half_lt_self hmin_pos) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hcont : ContinuousOn f (Set.Icc 0 ε) := fun t ht => by
    have ht2 : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hε_lt₂
    exact (h2 ht2).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo 0 ε, HasDerivAt f (f' t) t := fun t ht => by
    have ht2 : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact lt_trans ht.2 hε_lt₂
    exact h2 ht2
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope f f' hε_pos hcont hdiff
  have hc1 : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc_mem.1.le]
    exact lt_trans hc_mem.2 hε_lt₁
  have hfc_neg : f' c < 0 := h1 hc1 hc_mem.1
  have hfε_ge : f 0 ≤ f ε := h3 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hε_pos.le]; exact hε_lt₃)
  have hslope_nn : 0 ≤ (f ε - f 0) / (ε - 0) := div_nonneg (sub_nonneg.mpr hfε_ge) (by linarith)
  linarith

/-! ### Part 3: First-order optimality & center of mass (Eq. 2.2) -/

/-- Exact energy difference when replacing label `y_i` by `x`. -/
lemma energyN_update_sub {R : ℝ} {N : ℕ} (y : Fin N → R3) (i : Fin N) (x : R3) :
    energyN R (Function.update y i x) - energyN R y =
      (N : ℝ)⁻¹ * (oneLabelEnergy R y i x - oneLabelEnergy R y i (y i)) := by
  have hpair : ∀ Y : Fin N → R3,
      ∑ p ∈ orderedPairs N, coulombG (Y p.1 - Y p.2) =
        (2 : ℝ)⁻¹ * ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, coulombG (Y a - Y b) :=
    fun Y => sum_orderedPairs_eq_half _ fun a b => coulombG_sub_comm (Y a) (Y b)
  have hsplit_pair : ∀ z : R3,
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, coulombG (Function.update y i z a - Function.update y i z b) =
        2 * (∑ j ∈ Finset.univ.erase i, coulombG (z - y j)) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i, coulombG (y a - y b) := by
    intro z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi_term : ∑ b ∈ Finset.univ.erase i,
        coulombG (Function.update y i z i - Function.update y i z b) =
        ∑ j ∈ Finset.univ.erase i, coulombG (z - y j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update_self, Function.update_of_ne hji]
    have hother : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase a,
        coulombG (Function.update y i z a - Function.update y i z b) =
        (∑ j ∈ Finset.univ.erase i, coulombG (z - y j)) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i, coulombG (y a - y b) := by
      have hterm : ∀ a ∈ Finset.univ.erase i,
          ∑ b ∈ Finset.univ.erase a,
            coulombG (Function.update y i z a - Function.update y i z b) =
          coulombG (z - y a) +
            ∑ b ∈ (Finset.univ.erase a).erase i, coulombG (y a - y b) := by
        intro a ha
        have hai : a ≠ i := (Finset.mem_erase.mp ha).1
        have hi_mem : i ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase _ _ hi_mem]
        congr 1
        · rw [Function.update_of_ne hai, Function.update_self, coulombG_sub_comm]
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
          rw [Function.update_of_ne hai, Function.update_of_ne hbi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [hi_term, hother]
    ring
  have hsplit_quad : ∀ z : R3,
      ∑ a : Fin N, ‖Function.update y i z a‖ ^ 2 =
        ‖z‖ ^ 2 + ∑ a ∈ Finset.univ.erase i, ‖y a‖ ^ 2 := by
    intro z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
  have hy_eq : Function.update y i (y i) = y := Function.update_eq_self i y
  unfold energyN oneLabelEnergy
  rw [hpair (Function.update y i x), hpair y]
  conv_lhs =>
    enter [2, 1, 2, 2]
    rw [← hy_eq]
  conv_lhs =>
    enter [2, 2, 2]
    rw [← hy_eq]
  rw [hsplit_pair x, hsplit_pair (y i), hsplit_quad x, hsplit_quad (y i)]
  ring

/-- For a global minimizer `y`, each label `y_i` is a global minimizer of `m_i` on
`{x | ∀ j ≠ i, x ≠ y_j}`, hence a local minimizer of `m_i`. -/
lemma IsGlobalMinimizer.oneLabel_le {R : ℝ} {N : ℕ} (hN : 0 < N) {y : Fin N → R3}
    (hy : IsGlobalMinimizer R y) (i : Fin N) {x : R3} (hx : ∀ j ≠ i, x ≠ y j) :
    oneLabelEnergy R y i (y i) ≤ oneLabelEnergy R y i x := by
  have hupd_inj : Function.Injective (Function.update y i x) := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · exfalso
      rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact hx b hb hab
    · exfalso
      rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact hx a ha hab.symm
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hy.injective hab
  have hle := hy.le_energyN hupd_inj
  have hsub := energyN_update_sub (R := R) y i x
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : 0 ≤ (N : ℝ)⁻¹ * (oneLabelEnergy R y i x - oneLabelEnergy R y i (y i)) := by
    linarith
  have := nonneg_of_mul_nonneg_right hdiff (inv_pos.mpr hNpos)
  linarith

/-- **Lemma 2.1, Eq. (2.2a)**: Every global minimizer satisfies the central configuration
equation `F_N(y)_i = -R⁻³ y_i`. -/
theorem IsGlobalMinimizer.force_eq {R : ℝ} {N : ℕ} (hN : 0 < N) {y : Fin N → R3}
    (hy : IsGlobalMinimizer R y) (i : Fin N) :
    discreteForce y i = -(R ^ 3)⁻¹ • y i := by
  have hinj := hy.injective
  have hinner_zero : ∀ v : R3, ⟪discreteForce y i + (R ^ 3)⁻¹ • y i, v⟫ = 0 := by
    intro v
    have hmin : IsLocalMin (fun t : ℝ => oneLabelEnergy R y i (y i + t • v)) 0 := by
      have hopen : IsOpen {x : R3 | ∀ j ∈ Finset.univ.erase i, x ≠ y j} := by
        have : {x : R3 | ∀ j ∈ Finset.univ.erase i, x ≠ y j} =
            ⋂ j ∈ Finset.univ.erase i, {x : R3 | x ≠ y j} := by
          ext x; simp
        rw [this]
        exact isOpen_biInter_finset fun j _ => isOpen_ne
      have hmem : y i ∈ {x : R3 | ∀ j ∈ Finset.univ.erase i, x ≠ y j} := fun j hj =>
        fun h => (Finset.mem_erase.mp hj).1 (hinj h.symm)
      have hcont : Continuous (fun t : ℝ => y i + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : ∀ᶠ t in nhds (0 : ℝ), y i + t • v ∈ {x : R3 | ∀ j ∈ Finset.univ.erase i, x ≠ y j} :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hopen.mem_nhds hmem)
      filter_upwards [hnhds] with t ht
      simpa using hy.oneLabel_le hN i (fun j hji => ht j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
    have hderiv_pair : HasDerivAt
        (fun t : ℝ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, coulombG ((y i + t • v) - y j))
        ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ⟪forceK (y i - y j), v⟫) 0 := by
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j hj => ?_)
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hne : y i - y j ≠ 0 := sub_ne_zero.mpr fun h => hji (hinj h).symm
      have hd := hasDerivAt_coulombG_line (y i - y j) v 0 (by simpa using hne)
      have heq : (fun s : ℝ => coulombG ((y i + s • v) - y j)) =
          (fun s : ℝ => coulombG ((y i - y j) + s • v)) := by
        ext s; congr 1; abel
      rw [heq]
      convert hd using 1
      simp only [zero_smul, add_zero, forceK, inner_smul_left, RCLike.conj_to_real, zpow_neg,
        zpow_ofNat]
    have hderiv_quad : HasDerivAt
        (fun t : ℝ => (2 * R ^ 3)⁻¹ * ‖y i + t • v‖ ^ 2)
        ((R ^ 3)⁻¹ * ⟪y i, v⟫) 0 := by
      have hq : ∀ s : ℝ, ‖y i + s • v‖ ^ 2 = ‖y i‖ ^ 2 + 2 * s * ⟪y i, v⟫ + s ^ 2 * ‖v‖ ^ 2 := by
        intro s
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      simp_rw [hq]
      have h1 : HasDerivAt (fun s : ℝ => ‖y i‖ ^ 2 + 2 * s * ⟪y i, v⟫ + s ^ 2 * ‖v‖ ^ 2)
          (0 + 2 * 1 * ⟪y i, v⟫ + (2 * (0 : ℝ) ^ 1) * ‖v‖ ^ 2) 0 := by
        refine ((hasDerivAt_const 0 (‖y i‖ ^ 2)).add
          (((hasDerivAt_id 0).const_mul 2).mul_const ⟪y i, v⟫)).add
          ((hasDerivAt_pow 2 0).mul_const (‖v‖ ^ 2))
      convert h1.const_mul (2 * R ^ 3)⁻¹ using 1
      ring
    have hderiv : HasDerivAt (fun t : ℝ => oneLabelEnergy R y i (y i + t • v))
        ⟪discreteForce y i + (R ^ 3)⁻¹ • y i, v⟫ 0 := by
      unfold oneLabelEnergy
      convert hderiv_pair.add hderiv_quad using 1
      rw [inner_add_left, discreteForce, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, sum_inner]
    exact hmin.hasDerivAt_eq_zero hderiv
  have hnorm0 : ‖discreteForce y i + (R ^ 3)⁻¹ • y i‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner_zero _
  have hzero : discreteForce y i + (R ^ 3)⁻¹ • y i = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  rw [neg_smul, eq_neg_iff_add_eq_zero]
  exact hzero

/-- The sum of all discrete gravitational forces vanishes by oddness of `K`. -/
lemma sum_discreteForce_eq_zero {N : ℕ} (y : Fin N → R3) :
    ∑ i : Fin N, discreteForce y i = 0 := by
  unfold discreteForce
  rw [← Finset.smul_sum]
  suffices h : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, forceK (y i - y j) = 0 by
    rw [h, smul_zero]
  have h1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, forceK (y i - y j) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2), forceK (y p.1 - y p.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [eq_comm]
  have h2 : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2) =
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
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1), forceK (y p.1 - y p.2) =
      -∑ p ∈ orderedPairs N, forceK (y p.1 - y p.2) := by
    rw [← Finset.sum_neg_distrib]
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
      rw [← neg_sub (y p.2) (y p.1), forceK_neg]
  rw [h1, h2, Finset.sum_union hdisj, h3, add_neg_cancel]

/-- **Lemma 2.1, Eq. (2.2b)**: The center of mass of every global minimizer is at the origin:
`∑_i y_i = 0`. -/
theorem IsGlobalMinimizer.sum_eq_zero {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) :
    ∑ i : Fin N, y i = 0 := by
  have h0 : ∑ i : Fin N, discreteForce y i = 0 := sum_discreteForce_eq_zero y
  have h1 : ∑ i : Fin N, discreteForce y i = -(R ^ 3)⁻¹ • ∑ i : Fin N, y i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => hy.force_eq hN i
  rw [h1] at h0
  have hne : -(R ^ 3)⁻¹ ≠ (0 : ℝ) := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 3 hR.ne'))
  exact (smul_eq_zero.mp h0).resolve_left hne

/-! ### Part 4: Hessian bounds and minimum pair separation (Eq. 2.4) -/

/-- Pairwise dipole matrix `w_{ij} (3 n_{ij} n_{ij}ᵀ - I)` in `ℝ^{3×3}` for `r = y_i - y_j`. -/
noncomputable def dipoleBlock (N : ℕ) (r : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b =>
    ((N : ℝ) * ‖r‖ ^ 3)⁻¹ * (3 * (r a / ‖r‖) * (r b / ‖r‖) - if a = b then 1 else 0)

lemma dipoleBlock_symm (N : ℕ) (r : R3) (a b : Fin 3) :
    dipoleBlock N r b a = dipoleBlock N r a b := by
  simp only [dipoleBlock, Matrix.of_apply, eq_comm]
  ring

lemma dipoleBlock_neg (N : ℕ) (r : R3) :
    dipoleBlock N (-r) = dipoleBlock N r := by
  ext a b
  simp only [dipoleBlock, Matrix.of_apply, norm_neg, PiLp.neg_apply]
  ring

lemma dipoleBlock_trace (N : ℕ) {r : R3} (hr : r ≠ 0) :
    ∑ c : Fin 3, dipoleBlock N r c c = 0 := by
  have hnorm_sq : ∑ c : Fin 3, (r c) ^ 2 = ‖r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  simp only [dipoleBlock, Matrix.of_apply, ↓reduceIte]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 : ∑ c : Fin 3, 3 * (r c / ‖r‖) * (r c / ‖r‖) = 3 := by
    have : ∑ c : Fin 3, 3 * (r c / ‖r‖) * (r c / ‖r‖) =
        (3 / ‖r‖ ^ 2) * ∑ c : Fin 3, (r c) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [this, hnorm_sq]
    field_simp [hr_ne]
  rw [h1]
  simp

/-- The rescaled Hessian matrix `H_N = DF_N(y) + R⁻³ I = N D² E_N(y)` on `Fin N × Fin 3`. -/
noncomputable def hessianMatrix (R : ℝ) {N : ℕ} (y : Fin N → R3) :
    Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      (∑ j ∈ Finset.univ.erase p.1, dipoleBlock N (y p.1 - y j) p.2 q.2) +
        if p.2 = q.2 then (R ^ 3)⁻¹ else 0
    else
      -dipoleBlock N (y p.1 - y q.1) p.2 q.2

lemma hessianMatrix_blockSymm (R : ℝ) {N : ℕ} (y : Fin N → R3)
    (i j : Fin N) (a b : Fin 3) :
    hessianMatrix R y (i, b) (j, a) = hessianMatrix R y (i, a) (j, b) := by
  simp only [hessianMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun k _ => dipoleBlock_symm N _ a b
  · simp only [hij, ↓reduceIte]
    rw [dipoleBlock_symm N _ a b]

lemma hessianMatrix_isSymm (R : ℝ) {N : ℕ} (y : Fin N → R3) :
    (hessianMatrix R y).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, hessianMatrix, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij
    simp only [↓reduceIte]
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun k _ => dipoleBlock_symm N _ a b
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have hneg : y j - y i = -(y i - y j) := by abel
    rw [hneg, dipoleBlock_neg, dipoleBlock_symm]

/-- Quadratic form of `H_N` evaluated on `v : Fin N → R3`. -/
noncomputable def hessianQuadForm (R : ℝ) {N : ℕ} (y v : Fin N → R3) : ℝ :=
  ∑ p : Fin N × Fin 3, ∑ q : Fin N × Fin 3,
    v p.1 p.2 * hessianMatrix R y p q * v q.1 q.2

/-- Explicit sum-over-pairs formula for `vᵀ H_N v`. -/
lemma hessianQuadForm_eq_pairSum (R : ℝ) {N : ℕ} (y v : Fin N → R3) :
    hessianQuadForm R y v =
      (N : ℝ)⁻¹ * (∑ p ∈ orderedPairs N,
        ‖y p.1 - y p.2‖ ^ (-3 : ℤ) *
          (3 * (⟪y p.1 - y p.2, v p.1 - v p.2⟫ / ‖y p.1 - y p.2‖) ^ 2 - ‖v p.1 - v p.2‖ ^ 2)) +
      (R ^ 3)⁻¹ * ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hdip_quad : ∀ (r u : R3),
      ∑ a : Fin 3, ∑ b : Fin 3, u a * dipoleBlock N r a b * u b =
        (N : ℝ)⁻¹ * (‖r‖ ^ (-3 : ℤ) * (3 * (⟪r, u⟫ / ‖r‖) ^ 2 - ‖u‖ ^ 2)) := by
    intro r u
    have hinner : ∑ a : Fin 3, u a * r a = ⟪r, u⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hnorm : ∑ a : Fin 3, u a * u a = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Real.norm_eq_abs, sq]
    have hstep : ∑ a : Fin 3, ∑ b : Fin 3,
        u a * (3 * (r a / ‖r‖) * (r b / ‖r‖) - if a = b then 1 else 0) * u b =
        3 * (⟪r, u⟫ / ‖r‖) ^ 2 - ‖u‖ ^ 2 := by
      have h1 : ∀ a : Fin 3, ∑ b : Fin 3,
          u a * (3 * (r a / ‖r‖) * (r b / ‖r‖) - if a = b then 1 else 0) * u b =
          3 * (u a * r a / ‖r‖) * ((∑ b : Fin 3, u b * r b) / ‖r‖) - u a * u a := by
        intro a
        have : ∀ b : Fin 3,
            u a * (3 * (r a / ‖r‖) * (r b / ‖r‖) - if a = b then 1 else 0) * u b =
            (3 * (u a * r a / ‖r‖) / ‖r‖) * (u b * r b) - if b = a then u a * u a else 0 := by
          intro b
          by_cases hab : a = b
          · subst hab; simp; ring
          · have hba : b ≠ a := Ne.symm hab
            simp [hab, hba]; ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp [div_eq_inv_mul, mul_assoc, mul_left_comm, mul_comm]
      simp_rw [h1, Finset.sum_sub_distrib, hinner, hnorm]
      have h2 : ∑ a : Fin 3, 3 * (u a * r a / ‖r‖) * (⟪r, u⟫ / ‖r‖) =
          3 * ((∑ a : Fin 3, u a * r a) / ‖r‖) * (⟪r, u⟫ / ‖r‖) := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      rw [h2, hinner]
      ring
    calc ∑ a : Fin 3, ∑ b : Fin 3, u a * dipoleBlock N r a b * u b
        = ((N : ℝ) * ‖r‖ ^ 3)⁻¹ * ∑ a : Fin 3, ∑ b : Fin 3,
            u a * (3 * (r a / ‖r‖) * (r b / ‖r‖) - if a = b then 1 else 0) * u b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [dipoleBlock, Matrix.of_apply]
          ring
      _ = ((N : ℝ) * ‖r‖ ^ 3)⁻¹ * (3 * (⟪r, u⟫ / ‖r‖) ^ 2 - ‖u‖ ^ 2) := by rw [hstep]
      _ = (N : ℝ)⁻¹ * (‖r‖ ^ (-3 : ℤ) * (3 * (⟪r, u⟫ / ‖r‖) ^ 2 - ‖u‖ ^ 2)) := by
          rw [zpow_neg, zpow_ofNat, mul_inv]
          ring
  have hdip_bilin : ∀ (r u w : R3),
      ∑ a : Fin 3, ∑ b : Fin 3, (u a - w a) * dipoleBlock N r a b * (u b - w b) =
        (∑ a : Fin 3, ∑ b : Fin 3, u a * dipoleBlock N r a b * u b) +
        (∑ a : Fin 3, ∑ b : Fin 3, w a * dipoleBlock N r a b * w b) -
        (∑ a : Fin 3, ∑ b : Fin 3, u a * dipoleBlock N r a b * w b) -
        (∑ a : Fin 3, ∑ b : Fin 3, w a * dipoleBlock N r a b * u b) := by
    intro r u w
    have h : ∀ a b : Fin 3,
        (u a - w a) * dipoleBlock N r a b * (u b - w b) =
        u a * dipoleBlock N r a b * u b + w a * dipoleBlock N r a b * w b -
        u a * dipoleBlock N r a b * w b - w a * dipoleBlock N r a b * u b := fun a b => by ring
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold hessianQuadForm
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsplit : ∀ i : Fin N,
      (∑ a : Fin 3, ∑ j : Fin N, ∑ b : Fin 3, v i a * hessianMatrix R y (i, a) (j, b) * v j b) =
      (R ^ 3)⁻¹ * ‖v i‖ ^ 2 +
      ∑ j ∈ Finset.univ.erase i,
        ((∑ a : Fin 3, ∑ b : Fin 3, v i a * dipoleBlock N (y i - y j) a b * v i b) -
         (∑ a : Fin 3, ∑ b : Fin 3, v i a * dipoleBlock N (y i - y j) a b * v j b)) := by
    intro i
    have hswap : ∀ a : Fin 3,
        (∑ j : Fin N, ∑ b : Fin 3, v i a * hessianMatrix R y (i, a) (j, b) * v j b) =
        (∑ b : Fin 3, v i a * hessianMatrix R y (i, a) (i, b) * v i b) +
        ∑ j ∈ Finset.univ.erase i, ∑ b : Fin 3, v i a * hessianMatrix R y (i, a) (j, b) * v j b :=
      fun a => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    simp_rw [hswap, Finset.sum_add_distrib]
    have hdiag : ∑ a : Fin 3, ∑ b : Fin 3, v i a * hessianMatrix R y (i, a) (i, b) * v i b =
        (R ^ 3)⁻¹ * ‖v i‖ ^ 2 +
        ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3, ∑ b : Fin 3,
          v i a * dipoleBlock N (y i - y j) a b * v i b := by
      have h1 : ∀ a b : Fin 3,
          v i a * hessianMatrix R y (i, a) (i, b) * v i b =
          (∑ j ∈ Finset.univ.erase i, v i a * dipoleBlock N (y i - y j) a b * v i b) +
          if b = a then (R ^ 3)⁻¹ * (v i a * v i a) else 0 := by
        intro a b
        simp only [hessianMatrix, Matrix.of_apply, ↓reduceIte]
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        by_cases hab : a = b
        · subst hab; simp; ring
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [add_comm]
      congr 1
      · rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Real.norm_eq_abs, sq]
      · calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ j ∈ Finset.univ.erase i,
                v i a * dipoleBlock N (y i - y j) a b * v i b
            = ∑ a : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ b : Fin 3,
                v i a * dipoleBlock N (y i - y j) a b * v i b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3, ∑ b : Fin 3,
                v i a * dipoleBlock N (y i - y j) a b * v i b := Finset.sum_comm
    have hoff : ∑ a : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ b : Fin 3,
          v i a * hessianMatrix R y (i, a) (j, b) * v j b =
        -(∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3, ∑ b : Fin 3,
          v i a * dipoleBlock N (y i - y j) a b * v j b) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hessianMatrix, Matrix.of_apply, hji, ↓reduceIte]
      ring
    rw [hdiag, hoff, Finset.sum_sub_distrib]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  have hdouble :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ((∑ a : Fin 3, ∑ b : Fin 3, v i a * dipoleBlock N (y i - y j) a b * v i b) -
         (∑ a : Fin 3, ∑ b : Fin 3, v i a * dipoleBlock N (y i - y j) a b * v j b)) =
      (2 : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ∑ a : Fin 3, ∑ b : Fin 3,
          (v i a - v j a) * dipoleBlock N (y i - y j) a b * (v i b - v j b) := by
    let f : Fin N → Fin N → ℝ := fun i j =>
      (∑ a : Fin 3, ∑ b : Fin 3, v i a * dipoleBlock N (y i - y j) a b * v i b) -
      (∑ a : Fin 3, ∑ b : Fin 3, v i a * dipoleBlock N (y i - y j) a b * v j b)
    have hswap_sum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f j i =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j := by
      have h1 : ∀ g : Fin N → Fin N → ℝ,
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j =
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2), g p.1 p.2 := by
        intro g
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [eq_comm]
      rw [h1 (fun i j => f j i), h1 f]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Ne.symm hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Ne.symm hp
      · intro p _; rfl
    have hadd : ∀ i j : Fin N, f i j + f j i =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (v i a - v j a) * dipoleBlock N (y i - y j) a b * (v i b - v j b) := by
      intro i j
      rw [hdip_bilin (y i - y j) (v i) (v j)]
      have hneg : y j - y i = -(y i - y j) := by abel
      simp only [f, hneg, dipoleBlock_neg]
      ring
    have h2 : 2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (f i j + f j i) := by
      simp_rw [Finset.sum_add_distrib, hswap_sum]
      ring
    simp_rw [hadd] at h2
    change ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j = _
    linarith
  rw [hdouble]
  have hsym : ∀ i j : Fin N,
      (∑ a : Fin 3, ∑ b : Fin 3, (v i a - v j a) * dipoleBlock N (y i - y j) a b * (v i b - v j b)) =
      (∑ a : Fin 3, ∑ b : Fin 3, (v j a - v i a) * dipoleBlock N (y j - y i) a b * (v j b - v i b)) := by
    intro i j
    have hneg : y j - y i = -(y i - y j) := by abel
    rw [hneg, dipoleBlock_neg]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [← sum_orderedPairs_eq_half _ hsym, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsub : ∀ a : Fin 3, v p.1 a - v p.2 a = (v p.1 - v p.2) a := fun _ => rfl
  simp_rw [hsub]
  exact hdip_quad (y p.1 - y p.2) (v p.1 - v p.2)

/-- **Lemma 2.1, Eq. (2.4a)**: The Hessian `H_N = DF_N(y) + R⁻³ I` is positive semidefinite:
`0 ≤ vᵀ H_N v` for all `v : Fin N → R3`. -/
theorem IsGlobalMinimizer.hessian_nonneg {R : ℝ} {N : ℕ} (hN : 0 < N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) (v : Fin N → R3) :
    0 ≤ hessianQuadForm R y v := by
  have hinj := hy.injective
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let f : ℝ → ℝ := fun t => (N : ℝ) * energyN R (fun i => y i + t • v i)
  let f' : ℝ → ℝ := fun t =>
    (N : ℝ)⁻¹ * (∑ p ∈ orderedPairs N,
      -‖(y p.1 - y p.2) + t • (v p.1 - v p.2)‖ ^ (-3 : ℤ) *
        ⟪(y p.1 - y p.2) + t • (v p.1 - v p.2), v p.1 - v p.2⟫) +
    (R ^ 3)⁻¹ * ∑ i : Fin N, ⟪y i + t • v i, v i⟫
  have hnear_inj : ∀ᶠ t in nhds (0 : ℝ), Function.Injective (fun i => y i + t • v i) := by
    have hpair : ∀ p ∈ orderedPairs N,
        ∀ᶠ t in nhds (0 : ℝ), (y p.1 - y p.2) + t • (v p.1 - v p.2) ≠ 0 := by
      intro p hp
      have hp' : p.1 < p.2 := mem_orderedPairs.mp hp
      have hne : y p.1 - y p.2 ≠ 0 := sub_ne_zero.mpr fun h => ne_of_lt hp' (hinj h)
      have hcont : Continuous (fun t : ℝ => (y p.1 - y p.2) + t • (v p.1 - v p.2)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem_nhds : {z : R3 | z ≠ 0} ∈ nhds ((y p.1 - y p.2) + (0 : ℝ) • (v p.1 - v p.2)) := by
        simpa only [zero_smul, add_zero] using isOpen_ne.mem_nhds hne
      exact hcont.continuousAt.preimage_mem_nhds hmem_nhds
    have hall : ∀ᶠ t in nhds (0 : ℝ), ∀ p ∈ orderedPairs N,
        (y p.1 - y p.2) + t • (v p.1 - v p.2) ≠ 0 :=
      (Filter.eventually_all_finset (orderedPairs N)).mpr hpair
    filter_upwards [hall] with t ht a b hab
    by_contra hne
    dsimp only at hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := ht (a, b) (mem_orderedPairs.mpr hlt)
      apply h0
      have : (y a + t • v a) - (y b + t • v b) = (y a - y b) + t • (v a - v b) := by
        rw [smul_sub]; abel
      rw [← this, hab, sub_self]
    · have h0 := ht (b, a) (mem_orderedPairs.mpr hgt)
      apply h0
      have : (y b + t • v b) - (y a + t • v a) = (y b - y a) + t • (v b - v a) := by
        rw [smul_sub]; abel
      rw [← this, hab, sub_self]
  have hmin : IsLocalMin f 0 := by
    filter_upwards [hnear_inj] with t ht
    simp only [f, zero_smul, add_zero]
    exact mul_le_mul_of_nonneg_left (hy.le_energyN ht) hNpos.le
  have hderiv : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt f (f' t) t := by
    filter_upwards [hnear_inj] with t ht
    have hf_eq : f = fun s : ℝ =>
        (N : ℝ)⁻¹ * (∑ p ∈ orderedPairs N, coulombG ((y p.1 - y p.2) + s • (v p.1 - v p.2))) +
        (2 * R ^ 3)⁻¹ * ∑ i : Fin N, ‖y i + s • v i‖ ^ 2 := by
      ext s
      simp only [f, energyN]
      have h1 : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ := by field_simp [hNpos.ne']
      have h2 : (N : ℝ) * (2 * (N : ℝ) * R ^ 3)⁻¹ = (2 * R ^ 3)⁻¹ := by
        have : 2 * (N : ℝ) * R ^ 3 = (N : ℝ) * (2 * R ^ 3) := by ring
        rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
      congr 2
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      rw [smul_sub]; abel
    rw [hf_eq]
    have hpair_d : HasDerivAt
        (fun s : ℝ => (N : ℝ)⁻¹ * ∑ p ∈ orderedPairs N, coulombG ((y p.1 - y p.2) + s • (v p.1 - v p.2)))
        ((N : ℝ)⁻¹ * ∑ p ∈ orderedPairs N,
          -‖(y p.1 - y p.2) + t • (v p.1 - v p.2)‖ ^ (-3 : ℤ) *
            ⟪(y p.1 - y p.2) + t • (v p.1 - v p.2), v p.1 - v p.2⟫) t := by
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun p hp => ?_)
      have hp' : p.1 < p.2 := mem_orderedPairs.mp hp
      have hwt : (y p.1 - y p.2) + t • (v p.1 - v p.2) ≠ 0 := by
        intro h0
        have : y p.1 + t • v p.1 = y p.2 + t • v p.2 := by
          have hsub : (y p.1 + t • v p.1) - (y p.2 + t • v p.2) =
              (y p.1 - y p.2) + t • (v p.1 - v p.2) := by rw [smul_sub]; abel
          exact sub_eq_zero.mp (hsub.trans h0)
        exact ne_of_lt hp' (ht this)
      exact hasDerivAt_coulombG_line (y p.1 - y p.2) (v p.1 - v p.2) t hwt
    have hquad_d : HasDerivAt
        (fun s : ℝ => (2 * R ^ 3)⁻¹ * ∑ i : Fin N, ‖y i + s • v i‖ ^ 2)
        ((R ^ 3)⁻¹ * ∑ i : Fin N, ⟪y i + t • v i, v i⟫) t := by
      have hsum_d : HasDerivAt (fun s : ℝ => ∑ i : Fin N, ‖y i + s • v i‖ ^ 2)
          (∑ i : Fin N, 2 * ⟪y i + t • v i, v i⟫) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hq : (fun s : ℝ => ‖y i + s • v i‖ ^ 2) =
            (fun s : ℝ => ‖y i‖ ^ 2 + 2 * s * ⟪y i, v i⟫ + s ^ 2 * ‖v i‖ ^ 2) := by
          ext s
          rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        rw [hq]
        have h1 : HasDerivAt (fun s : ℝ => ‖y i‖ ^ 2 + 2 * s * ⟪y i, v i⟫ + s ^ 2 * ‖v i‖ ^ 2)
            (0 + 2 * 1 * ⟪y i, v i⟫ + (2 * t ^ 1) * ‖v i‖ ^ 2) t := by
          refine ((hasDerivAt_const t (‖y i‖ ^ 2)).fun_add
            (((hasDerivAt_id' t).const_mul 2).mul_const ⟪y i, v i⟫)).fun_add
            ((hasDerivAt_pow 2 t).mul_const (‖v i‖ ^ 2))
        convert h1 using 1
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        ring
      refine (hsum_d.const_mul (2 * R ^ 3)⁻¹).congr_deriv ?_
      rw [← Finset.mul_sum]
      ring
    exact hpair_d.fun_add hquad_d
  have hderiv2 : HasDerivAt f' (hessianQuadForm R y v) 0 := by
    rw [hessianQuadForm_eq_pairSum]
    refine (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun p hp => ?_)).fun_add
      (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_))
    · have hp' : p.1 < p.2 := mem_orderedPairs.mp hp
      have hne : y p.1 - y p.2 ≠ 0 := sub_ne_zero.mpr fun h => ne_of_lt hp' (hinj h)
      exact hasDerivAt_coulombG_line_deriv_zero (y p.1 - y p.2) (v p.1 - v p.2) hne
    · have hlin : (fun s : ℝ => ⟪y i + s • v i, v i⟫) =
          (fun s : ℝ => ⟪y i, v i⟫ + s * ‖v i‖ ^ 2) := by
        ext s
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      rw [hlin]
      have h1 := (hasDerivAt_const (0 : ℝ) ⟪y i, v i⟫).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (‖v i‖ ^ 2))
      convert h1 using 1
      ring
  exact second_deriv_nonneg_of_isLocalMin hmin hderiv hderiv2

/-- **Lemma 2.1, Eq. (2.4b)**: The Hessian satisfies the upper spectral bound `H_N ≤ 3 R⁻³ I`,
i.e. `vᵀ H_N v ≤ 3 R⁻³ ∑_i |v_i|²`, proved via the blockwise cross-product identity. -/
theorem IsGlobalMinimizer.hessian_le {R : ℝ} {N : ℕ} (hN : 0 < N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) (v : Fin N → R3) :
    hessianQuadForm R y v ≤ 3 * (R ^ 3)⁻¹ * ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hinj := hy.injective
  have hcross := block_cross_product_identity (hessianMatrix R y) (hessianMatrix_blockSymm R y)
  have hblock_trace : ∀ i j : Fin N,
      ∑ c : Fin 3, hessianMatrix R y (i, c) (j, c) = if i = j then 3 * (R ^ 3)⁻¹ else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [hessianMatrix, Matrix.of_apply, ↓reduceIte, Finset.sum_add_distrib]
      have h0 : ∑ c : Fin 3, ∑ k ∈ Finset.univ.erase i, dipoleBlock N (y i - y k) c c = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : y i - y k ≠ 0 := sub_ne_zero.mpr fun h =>
          (Finset.mem_erase.mp hk).1 (hinj h).symm
        exact dipoleBlock_trace N hne
      rw [h0, zero_add]
      simp
    · simp only [hessianMatrix, Matrix.of_apply, hij, ↓reduceIte, Finset.sum_neg_distrib]
      have hne : y i - y j ≠ 0 := sub_ne_zero.mpr fun h => hij (hinj h)
      rw [dipoleBlock_trace N hne, neg_zero]
  let Jv : Fin 3 → (Fin N → R3) := fun ℓ i =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a => ∑ b : Fin 3, crossMat ℓ a b * v i b
  have hident :
      3 * (R ^ 3)⁻¹ * (∑ i : Fin N, ‖v i‖ ^ 2) - hessianQuadForm R y v =
        ∑ ℓ : Fin 3, hessianQuadForm R y (Jv ℓ) := by
    have hrhs : ∀ ℓ : Fin 3,
        hessianQuadForm R y (Jv ℓ) =
          ∑ p : Fin N × Fin 3, ∑ q : Fin N × Fin 3,
            v p.1 p.2 * ((blockCrossMat N ℓ)ᵀ * hessianMatrix R y * blockCrossMat N ℓ) p q * v q.1 q.2 := by
      intro ℓ
      unfold hessianQuadForm
      have hJv : ∀ (i : Fin N) (a : Fin 3), Jv ℓ i a =
          ∑ q : Fin N × Fin 3, blockCrossMat N ℓ (i, a) q * v q.1 q.2 := by
        intro i a
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · simp [Jv, blockCrossMat]
        · intro k _ hki
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [blockCrossMat, Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      calc ∑ p : Fin N × Fin 3, ∑ q : Fin N × Fin 3,
              Jv ℓ p.1 p.2 * hessianMatrix R y p q * Jv ℓ q.1 q.2
          = ∑ p : Fin N × Fin 3, ∑ q : Fin N × Fin 3,
              (∑ r : Fin N × Fin 3, blockCrossMat N ℓ p r * v r.1 r.2) *
              hessianMatrix R y p q *
              (∑ s : Fin N × Fin 3, blockCrossMat N ℓ q s * v s.1 s.2) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [hJv p.1 p.2, hJv q.1 q.2]
        _ = ∑ r : Fin N × Fin 3, ∑ s : Fin N × Fin 3,
              v r.1 r.2 *
              (∑ p : Fin N × Fin 3, ∑ q : Fin N × Fin 3,
                blockCrossMat N ℓ p r * hessianMatrix R y p q * blockCrossMat N ℓ q s) *
              v s.1 s.2 := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            conv_lhs =>
              arg 2; ext q
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            conv_rhs =>
              rw [Finset.sum_mul]
              arg 2; ext p
              rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            ring
        _ = ∑ r : Fin N × Fin 3, ∑ s : Fin N × Fin 3,
              v r.1 r.2 * ((blockCrossMat N ℓ)ᵀ * hessianMatrix R y * blockCrossMat N ℓ) r s * v s.1 s.2 := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            congr 2
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
    simp_rw [hrhs]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 3))]
    have hcomb : ∀ p q : Fin N × Fin 3,
        ∑ ℓ : Fin 3,
          v p.1 p.2 * ((blockCrossMat N ℓ)ᵀ * hessianMatrix R y * blockCrossMat N ℓ) p q * v q.1 q.2 =
        v p.1 p.2 * ((∑ ℓ : Fin 3, (blockCrossMat N ℓ)ᵀ * hessianMatrix R y * blockCrossMat N ℓ) p q) *
          v q.1 q.2 := by
      intro p q
      simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hcomb, hcross]
    have hsimp : ∀ p q : Fin N × Fin 3,
        v p.1 p.2 *
          ((if p.2 = q.2 then ∑ c : Fin 3, hessianMatrix R y (p.1, c) (q.1, c) else 0) -
            hessianMatrix R y p q) *
          v q.1 q.2 =
        (if p = q then 3 * (R ^ 3)⁻¹ * (v p.1 p.2 * v p.1 p.2) else 0) -
        v p.1 p.2 * hessianMatrix R y p q * v q.1 q.2 := by
      intro ⟨i, a⟩ ⟨j, b⟩
      rw [hblock_trace i j]
      by_cases h1 : i = j <;> by_cases h2 : a = b
      · subst h1 h2; simp; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp only [Matrix.of_apply, hsimp, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    unfold hessianQuadForm
    congr 1
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Real.norm_eq_abs, sq]
  have hnonneg : 0 ≤ ∑ ℓ : Fin 3, hessianQuadForm R y (Jv ℓ) :=
    Finset.sum_nonneg fun ℓ _ => hy.hessian_nonneg hN (Jv ℓ)
  linarith

/-- **Lemma 2.1, Eq. (2.4c)**: Optimal minimum pair separation `|y_i - y_j| ≥ d₀ h`
for every global minimizer and every `i ≠ j`. -/
theorem IsGlobalMinimizer.min_separation {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) {i j : Fin N} (hij : i ≠ j) :
    d0 R * hScale N ≤ ‖y i - y j‖ := by
  have hinj := hy.injective
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hne : y i - y j ≠ 0 := sub_ne_zero.mpr fun h => hij (hinj h)
  have hdist_pos : 0 < ‖y i - y j‖ := norm_pos_iff.mpr hne
  let n : R3 := ‖y i - y j‖⁻¹ • (y i - y j)
  have hn_norm : ‖n‖ = 1 := by
    simp [n, norm_smul, inv_mul_cancel₀ hdist_pos.ne']
  let u₁ : Fin N → R3 := fun k => if k = i then n else 0
  let u₂ : Fin N → R3 := fun k => if k = j then n else 0
  let vPlus : Fin N → R3 := fun k => u₁ k + u₂ k
  let vMinus : Fin N → R3 := fun k => u₁ k - u₂ k
  have hQ_bound : ∀ v : Fin N → R3,
      |hessianQuadForm R y v - (3 / (2 * R ^ 3)) * ∑ k : Fin N, ‖v k‖ ^ 2| ≤
        (3 / (2 * R ^ 3)) * ∑ k : Fin N, ‖v k‖ ^ 2 := by
    intro v
    have h0 := hy.hessian_nonneg hN v
    have h1 := hy.hessian_le hN v
    have hcoef : 3 * (R ^ 3)⁻¹ = 2 * (3 / (2 * R ^ 3)) := by ring
    rw [hcoef] at h1
    rw [abs_le]
    constructor <;> linarith
  have hnorm_plus : ∑ k : Fin N, ‖vPlus k‖ ^ 2 = 2 := by
    have hpt : ∀ k : Fin N, ‖vPlus k‖ ^ 2 = (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp [vPlus, u₁, u₂, hij, hn_norm]
      · by_cases hkj : k = j
        · subst hkj
          simp [vPlus, u₁, u₂, hij.symm, hn_norm]
        · simp [vPlus, u₁, u₂, hki, hkj]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hnorm_minus : ∑ k : Fin N, ‖vMinus k‖ ^ 2 = 2 := by
    have hpt : ∀ k : Fin N, ‖vMinus k‖ ^ 2 = (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp [vMinus, u₁, u₂, hij, hn_norm]
      · by_cases hkj : k = j
        · subst hkj
          simp [vMinus, u₁, u₂, hij.symm, hn_norm]
        · simp [vMinus, u₁, u₂, hki, hkj]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hpol : hessianQuadForm R y vPlus - hessianQuadForm R y vMinus =
      -8 * ((N : ℝ) * ‖y i - y j‖ ^ 3)⁻¹ := by
    have hsym := hessianMatrix_isSymm R y
    have hsym' : ∀ p q : Fin N × Fin 3, hessianMatrix R y q p = hessianMatrix R y p q := fun p q => by
      have := congrFun (congrFun hsym p) q
      simpa [Matrix.transpose_apply] using this
    unfold hessianQuadForm
    have hexpand : ∀ p q : Fin N × Fin 3,
        vPlus p.1 p.2 * hessianMatrix R y p q * vPlus q.1 q.2 -
        vMinus p.1 p.2 * hessianMatrix R y p q * vMinus q.1 q.2 =
        2 * (u₁ p.1 p.2 * hessianMatrix R y p q * u₂ q.1 q.2 +
             u₂ p.1 p.2 * hessianMatrix R y p q * u₁ q.1 q.2) := by
      intro p q
      simp only [vPlus, vMinus, PiLp.add_apply, PiLp.sub_apply]
      ring
    simp_rw [← Finset.sum_sub_distrib, hexpand, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hswap : ∑ p : Fin N × Fin 3, ∑ q : Fin N × Fin 3,
          u₂ p.1 p.2 * hessianMatrix R y p q * u₁ q.1 q.2 =
        ∑ p : Fin N × Fin 3, ∑ q : Fin N × Fin 3,
          u₁ p.1 p.2 * hessianMatrix R y p q * u₂ q.1 q.2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hsym' q p]
      ring
    rw [hswap]
    have hcollapse : ∑ p : Fin N × Fin 3, ∑ q : Fin N × Fin 3,
          u₁ p.1 p.2 * hessianMatrix R y p q * u₂ q.1 q.2 =
        ∑ a : Fin 3, ∑ b : Fin 3, n a * (-dipoleBlock N (y i - y j) a b) * n b := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp only [u₁, u₂, ↓reduceIte, hessianMatrix, Matrix.of_apply, hij]
        · intro k _ hkj
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [u₂, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hki
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ => ?_
        simp [u₁, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hcollapse]
    have hn_inner : ∑ a : Fin 3, n a * ((y i - y j) a / ‖y i - y j‖) = 1 := by
      have : ∑ a : Fin 3, n a * ((y i - y j) a / ‖y i - y j‖) = ‖n‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [n, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
        ring
      rw [this, hn_norm, one_pow]
    have hn_sq : ∑ a : Fin 3, n a * n a = 1 := by
      have : ∑ a : Fin 3, n a * n a = ‖n‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Real.norm_eq_abs, sq]
      rw [this, hn_norm, one_pow]
    have heval : ∑ a : Fin 3, ∑ b : Fin 3, n a * (-dipoleBlock N (y i - y j) a b) * n b =
        -2 * ((N : ℝ) * ‖y i - y j‖ ^ 3)⁻¹ := by
      have h1 : ∀ a b : Fin 3,
          n a * (-dipoleBlock N (y i - y j) a b) * n b =
          -((N : ℝ) * ‖y i - y j‖ ^ 3)⁻¹ *
            (3 * (n a * ((y i - y j) a / ‖y i - y j‖)) * (n b * ((y i - y j) b / ‖y i - y j‖)) -
             if b = a then n a * n a else 0) := by
        intro a b
        simp only [dipoleBlock, Matrix.of_apply]
        by_cases hab : a = b
        · subst hab; simp; ring
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba]; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ a : Fin 3, ∑ b : Fin 3,
          3 * (n a * ((y i - y j) a / ‖y i - y j‖)) * (n b * ((y i - y j) b / ‖y i - y j‖)) = 3 := by
        have : ∀ a : Fin 3,
            ∑ b : Fin 3, 3 * (n a * ((y i - y j) a / ‖y i - y j‖)) * (n b * ((y i - y j) b / ‖y i - y j‖)) =
            3 * (n a * ((y i - y j) a / ‖y i - y j‖)) * ∑ b : Fin 3, n b * ((y i - y j) b / ‖y i - y j‖) :=
          fun a => (Finset.mul_sum _ _ _).symm
        simp_rw [this, hn_inner, mul_one, ← Finset.mul_sum, hn_inner, mul_one]
      rw [h2, hn_sq]
      ring
    rw [heval]
    ring
  have hbPlus := hQ_bound vPlus
  have hbMinus := hQ_bound vMinus
  rw [hnorm_plus] at hbPlus
  rw [hnorm_minus] at hbMinus
  rw [abs_le] at hbPlus hbMinus
  have h3 : (3 / (2 * R ^ 3)) * 2 = 3 / R ^ 3 := by ring
  rw [h3] at hbPlus hbMinus
  have hineq : 8 * ((N : ℝ) * ‖y i - y j‖ ^ 3)⁻¹ ≤ 6 / R ^ 3 := by
    have h6 : 6 / R ^ 3 = 2 * (3 / R ^ 3) := by ring
    have hneg : -(hessianQuadForm R y vPlus - hessianQuadForm R y vMinus) ≤ 6 / R ^ 3 := by
      linarith [hbPlus.1, hbMinus.2, h6]
    rw [hpol] at hneg
    linarith
  have hcube : (d0 R * hScale N) ^ 3 ≤ ‖y i - y j‖ ^ 3 := by
    rw [mul_pow, d0_cube R, hScale_cube hN]
    have hden1 : 0 < (N : ℝ) * ‖y i - y j‖ ^ 3 := by positivity
    have hden2 : 0 < R ^ 3 := by positivity
    have hcross : 8 * R ^ 3 ≤ 6 * ((N : ℝ) * ‖y i - y j‖ ^ 3) := by
      have h2 := mul_le_mul_of_nonneg_right hineq hden2.le
      rw [div_mul_cancel₀ _ hden2.ne'] at h2
      have h4 := mul_le_mul_of_nonneg_right h2 hden1.le
      have h5 : 8 * ((N : ℝ) * ‖y i - y j‖ ^ 3)⁻¹ * R ^ 3 * ((N : ℝ) * ‖y i - y j‖ ^ 3) =
          8 * R ^ 3 := by
        field_simp [hden1.ne']
      linarith
    have hdiv := div_le_div_of_nonneg_right hcross (by positivity : (0 : ℝ) ≤ 6 * (N : ℝ))
    have hlhs : 8 * R ^ 3 / (6 * (N : ℝ)) = 4 / 3 * R ^ 3 * (N : ℝ)⁻¹ := by
      field_simp [hNpos.ne']; ring
    have hrhs : 6 * ((N : ℝ) * ‖y i - y j‖ ^ 3) / (6 * (N : ℝ)) = ‖y i - y j‖ ^ 3 := by
      field_simp [hNpos.ne']
    linarith
  have hnn : 0 ≤ d0 R * hScale N := mul_nonneg (d0_pos hR).le (hScale_pos hN).le
  exact (pow_le_pow_iff_left₀ hnn hdist_pos.le (by norm_num : 3 ≠ 0)).mp hcube

/-! ### Part 5: Harmonic packing and logarithmic sum bound (Eq. 2.5) -/

/-- Sharp harmonic sum bound `∑_{k=1}^{n} 1/k ≤ 1 + log n` for every `n ≥ 1`. -/
lemma harmonic_sum_le_one_add_log_sharp (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hih := ih hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hdiv_pos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
        have hlog := Real.log_le_sub_one_of_pos hdiv_pos
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast
          field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
          ring
        linarith
      linarith

/-- Ball packing bound in `ℝ³`: if `k` points `z_1, ..., z_k` satisfy pairwise separation `≥ d`
and lie within distance `r` of `x₀` (with `0 < d ≤ r`), then `k ≤ 27 * (r / d) ^ 3`. -/
lemma ball_packing_count {ι : Type*} (s : Finset ι) (z : ι → R3) (x₀ : R3) {d r : ℝ}
    (hd : 0 < d) (hdr : d ≤ r)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → d ≤ ‖z a - z b‖)
    (hball : ∀ a ∈ s, ‖z a - x₀‖ ≤ r) :
    (s.card : ℝ) ≤ 27 * (r / d) ^ 3 := by
  have hdisj : Set.PairwiseDisjoint (s : Set ι) (fun a => Metric.ball (z a) (d / 2)) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro p hpa hpb
    rw [Metric.mem_ball, dist_eq_norm] at hpa hpb
    have htri : ‖z a - z b‖ ≤ ‖p - z a‖ + ‖p - z b‖ := by
      calc ‖z a - z b‖ = ‖(p - z b) - (p - z a)‖ := by congr 1; abel
        _ ≤ ‖p - z b‖ + ‖p - z a‖ := norm_sub_le _ _
        _ = ‖p - z a‖ + ‖p - z b‖ := add_comm _ _
    have hge := hsep a ha b hb hab
    linarith
  have hsub : (⋃ a ∈ s, Metric.ball (z a) (d / 2)) ⊆ Metric.ball x₀ (r + d / 2) := by
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨a, ha, hpa⟩ := hp
    rw [Metric.mem_ball, dist_eq_norm] at hpa ⊢
    calc ‖p - x₀‖ = ‖(p - z a) + (z a - x₀)‖ := by congr 1; abel
      _ ≤ ‖p - z a‖ + ‖z a - x₀‖ := norm_add_le _ _
      _ < d / 2 + r := add_lt_add_of_lt_of_le hpa (hball a ha)
      _ = r + d / 2 := add_comm _ _
  have hmeas : ∀ a ∈ s, MeasurableSet (Metric.ball (z a) (d / 2)) :=
    fun _ _ => Metric.isOpen_ball.measurableSet
  have hvol_le : ∑ a ∈ s, volume (Metric.ball (z a) (d / 2)) ≤
      volume (Metric.ball x₀ (r + d / 2)) := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono hsub
  have hvol_ball : ∀ (c : R3) {ρ : ℝ}, 0 < ρ →
      volume (Metric.ball c ρ) = ENNReal.ofReal ρ ^ 3 * volume (Metric.ball (0 : R3) 1) := by
    intro c ρ hρ
    rw [Measure.addHaar_ball volume c hρ.le, ENNReal.ofReal_pow hρ.le, finrank_euclideanSpace_fin]
  have hunit_pos : 0 < volume (Metric.ball (0 : R3) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hunit_ne_top : volume (Metric.ball (0 : R3) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hrd_pos : 0 < r + d / 2 := by linarith
  rw [Finset.sum_congr rfl fun a _ => hvol_ball (z a) (by positivity),
    hvol_ball x₀ hrd_pos] at hvol_le
  simp only [Finset.sum_const, nsmul_eq_mul] at hvol_le
  rw [← mul_assoc] at hvol_le
  have hreal : (s.card : ℝ) * (d / 2) ^ 3 ≤ (r + d / 2) ^ 3 := by
    have hcancel : (↑s.card : ℝ≥0∞) * ENNReal.ofReal (d / 2) ^ 3 ≤
        ENNReal.ofReal (r + d / 2) ^ 3 :=
      (ENNReal.mul_le_mul_iff_left hunit_pos.ne' hunit_ne_top).mp hvol_le
    have hlhs : (↑s.card : ℝ≥0∞) * ENNReal.ofReal (d / 2) ^ 3 =
        ENNReal.ofReal ((s.card : ℝ) * (d / 2) ^ 3) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast]
    have hrhs : ENNReal.ofReal (r + d / 2) ^ 3 = ENNReal.ofReal ((r + d / 2) ^ 3) :=
      (ENNReal.ofReal_pow hrd_pos.le 3).symm
    rw [hlhs, hrhs] at hcancel
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  have h1 : (s.card : ℝ) ≤ (2 * r / d + 1) ^ 3 := by
    have hpos : 0 < (d / 2) ^ 3 := by positivity
    calc (s.card : ℝ) ≤ (r + d / 2) ^ 3 / (d / 2) ^ 3 := (le_div_iff₀ hpos).mpr hreal
      _ = ((r + d / 2) / (d / 2)) ^ 3 := (div_pow _ _ 3).symm
      _ = (2 * r / d + 1) ^ 3 := by congr 1; field_simp [hd.ne']
  have h2 : 2 * r / d + 1 ≤ 3 * (r / d) := by
    have hge1 : 1 ≤ r / d := (one_le_div hd).mpr hdr
    have hmul : 2 * r / d = 2 * (r / d) := by ring
    linarith
  have hr_pos : 0 < r := lt_of_lt_of_le hd hdr
  calc (s.card : ℝ) ≤ (2 * r / d + 1) ^ 3 := h1
    _ ≤ (3 * (r / d)) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
    _ = 27 * (r / d) ^ 3 := by ring

/-- **Lemma 2.1, Eq. (2.5)**: Logarithmic inverse-cube neighbor sum bound for every global
minimizer:
`(1/N) ∑_{j ≠ i} |y_i - y_j|⁻³ ≤ (81/4) R⁻³ (1 + log N)`. -/
theorem IsGlobalMinimizer.inv_cube_sum_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 2 ≤ N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) (i : Fin N) :
    (N : ℝ)⁻¹ * (∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-3 : ℤ)) ≤
      (81 / 4 : ℝ) * (R ^ 3)⁻¹ * (1 + Real.log (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  let dN : ℝ := d0 R * hScale N
  have hdN_pos : 0 < dN := mul_pos (d0_pos hR) (hScale_pos hNpos)
  have hsep : ∀ a b : Fin N, a ≠ b → dN ≤ ‖y a - y b‖ :=
    fun a b hab => hy.min_separation hR hNpos hab
  let s : Finset (Fin N) := Finset.univ.erase i
  have hcard : s.card = N - 1 := by simp [s]
  let e : Fin s.card ≃ {j // j ∈ s} := s.equivFin.symm
  let dist_tuple : Fin s.card → ℝ := fun m => ‖y (e m).1 - y i‖
  let σ : Equiv.Perm (Fin s.card) := Tuple.sort dist_tuple
  have hmono : Monotone (dist_tuple ∘ σ) := Tuple.monotone_sort dist_tuple
  let idx : Fin s.card → Fin N := fun m => (e (σ m)).1
  have hidx_inj : Function.Injective idx := fun m₁ m₂ h =>
    σ.injective (e.injective (Subtype.ext h))
  have hidx_mem : ∀ m : Fin s.card, idx m ∈ s := fun m => (e (σ m)).2
  have hsum_eq : ∑ j ∈ s, ‖y i - y j‖ ^ (-3 : ℤ) =
      ∑ k : Fin s.card, ‖y (idx k) - y i‖ ^ (-3 : ℤ) := by
    rw [← Finset.sum_coe_sort s fun j => ‖y i - y j‖ ^ (-3 : ℤ)]
    rw [← Equiv.sum_comp (e.trans (Equiv.refl _))]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [idx, norm_sub_rev]
  rw [hsum_eq]
  have hterm_bound : ∀ k : Fin s.card,
      ‖y (idx k) - y i‖ ^ (-3 : ℤ) ≤ 27 * (dN ^ 3)⁻¹ * (((k : ℕ) + 1 : ℝ))⁻¹ := by
    intro k
    let pref : Finset (Fin N) := (Finset.Iic k).image idx
    have hpref_card : pref.card = (k : ℕ) + 1 := by
      rw [Finset.card_image_of_injective _ hidx_inj, Fin.card_Iic]
    have hrk_ge : dN ≤ ‖y (idx k) - y i‖ :=
      hsep (idx k) i (Finset.mem_erase.mp (hidx_mem k)).1
    have hpack := ball_packing_count pref y (y i) hdN_pos hrk_ge
      (fun a _ b _ hab => hsep a b hab)
      (fun a ha => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
        exact hmono (Finset.mem_Iic.mp hm))
    rw [hpref_card] at hpack
    have hrk_pos : 0 < ‖y (idx k) - y i‖ := lt_of_lt_of_le hdN_pos hrk_ge
    have hk1_pos : (0 : ℝ) < (k : ℕ) + 1 := by positivity
    rw [zpow_neg, zpow_ofNat]
    have hpack' : ((k : ℕ) + 1 : ℝ) * dN ^ 3 ≤ 27 * ‖y (idx k) - y i‖ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hpack (pow_nonneg hdN_pos.le 3)
      have hr : 27 * (‖y (idx k) - y i‖ / dN) ^ 3 * dN ^ 3 = 27 * ‖y (idx k) - y i‖ ^ 3 := by
        rw [div_pow]; field_simp [hdN_pos.ne']
      push_cast at this ⊢
      linarith
    have hdiv := div_le_div_of_nonneg_right hpack'
      (by positivity : 0 ≤ ((k : ℕ) + 1 : ℝ) * dN ^ 3 * ‖y (idx k) - y i‖ ^ 3)
    have hlhs : ((k : ℕ) + 1 : ℝ) * dN ^ 3 /
        (((k : ℕ) + 1 : ℝ) * dN ^ 3 * ‖y (idx k) - y i‖ ^ 3) =
        (‖y (idx k) - y i‖ ^ 3)⁻¹ := by
      field_simp [hk1_pos.ne', hdN_pos.ne', hrk_pos.ne']
    have hrhs : 27 * ‖y (idx k) - y i‖ ^ 3 /
        (((k : ℕ) + 1 : ℝ) * dN ^ 3 * ‖y (idx k) - y i‖ ^ 3) =
        27 * (dN ^ 3)⁻¹ * (((k : ℕ) + 1 : ℝ))⁻¹ := by
      field_simp [hk1_pos.ne', hdN_pos.ne', hrk_pos.ne']
    linarith
  have hsum_le : ∑ k : Fin s.card, ‖y (idx k) - y i‖ ^ (-3 : ℤ) ≤
      27 * (dN ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ))⁻¹ := by
    calc ∑ k : Fin s.card, ‖y (idx k) - y i‖ ^ (-3 : ℤ)
        ≤ ∑ k : Fin s.card, (27 * (dN ^ 3)⁻¹ * (((k : ℕ) + 1 : ℝ))⁻¹) :=
          Finset.sum_le_sum fun k _ => hterm_bound k
      _ = 27 * (dN ^ 3)⁻¹ * ∑ k : Fin s.card, (((k : ℕ) + 1 : ℝ))⁻¹ := by
          rw [← Finset.mul_sum]
      _ = 27 * (dN ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ))⁻¹ := by
          congr 1
          refine Finset.sum_bij (fun (k : Fin s.card) _ => (k : ℕ) + 1) ?_ ?_ ?_ ?_
          · intro k _
            rw [Finset.mem_Icc]
            have := k.isLt
            omega
          · intro k₁ _ k₂ _ h
            exact Fin.ext (by omega)
          · intro m hm
            rw [Finset.mem_Icc] at hm
            refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp
            omega
          · intro k _
            push_cast; rfl
  have hharm : ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ))⁻¹
        ≤ 1 + Real.log ((N - 1 : ℕ) : ℝ) := harmonic_sum_le_one_add_log_sharp (N - 1) (by omega)
      _ ≤ 1 + Real.log (N : ℝ) := by
          have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
          linarith [Real.log_le_log hpos hle]
  have hcoeff : (N : ℝ)⁻¹ * (27 * (dN ^ 3)⁻¹) = (81 / 4 : ℝ) * (R ^ 3)⁻¹ := by
    have hdN3 : dN ^ 3 = (4 / 3 : ℝ) * R ^ 3 * (N : ℝ)⁻¹ := by
      simp only [dN, mul_pow, d0_cube R, hScale_cube hNpos]
    rw [hdN3]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne, hR.ne']
    ring
  calc (N : ℝ)⁻¹ * ∑ k : Fin s.card, ‖y (idx k) - y i‖ ^ (-3 : ℤ)
      ≤ (N : ℝ)⁻¹ * (27 * (dN ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((N : ℝ)⁻¹ * (27 * (dN ^ 3)⁻¹)) * ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ))⁻¹ := by ring
    _ = (81 / 4 : ℝ) * (R ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ))⁻¹ := by rw [hcoeff]
    _ ≤ (81 / 4 : ℝ) * (R ^ 3)⁻¹ * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)

end ColdMeanField
