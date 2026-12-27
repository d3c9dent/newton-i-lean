import Mathlib

/-!
# Section 1.1: Definitions for Finite-Group Occupation Times

Core definitions for Section 1.1 ("Occupation times for a finite group") of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*.

This file defines:
- `R3`, the repulsive Coulomb kernel `coulombK`,
- `GroupSystem`, the modified finite-group system \eqref{eq:modified} on a compact interval `J`,
- `CoveredByIntervals`, the interval-covering predicate,
- `visitSet`, the close-encounter visit set \eqref{eq:visit},
- restriction to subintervals and splitting into subsystems by absorbing cross forces into `B`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Repulsive three-dimensional Coulomb force kernel `K(z) = z / |z|³` (with `K(0) = 0`). -/
noncomputable def coulombK (z : R3) : R3 :=
  (‖z‖ ^ 3)⁻¹ • z

lemma norm_coulombK (z : R3) : ‖coulombK z‖ = (‖z‖ ^ 2)⁻¹ := by
  unfold coulombK
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) 3))]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · field_simp [hz]

lemma coulombK_neg (z : R3) : coulombK (-z) = -coulombK z := by
  simp [coulombK, norm_neg, smul_neg]

lemma inner_coulombK_self (z : R3) : inner ℝ z (coulombK z) = ‖z‖⁻¹ := by
  unfold coulombK
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · field_simp [hz]

/-- A finite group of `k` particles evolving under the modified Coulomb system \eqref{eq:modified}
on a compact interval `J = [t₀, t₁]`.

Labels are partitioned into classes via `cls : Fin k → ℕ`; two labels satisfy `i ~ j` iff
`cls i = cls j ∧ i ≠ j`. The integral forms of `x_i' = v_i` and `u_i' = ...` simultaneously
capture `C¹` / absolutely continuous solutions on nondegenerate intervals and the differential-free
convention on singleton intervals (`t₀ = t₁`). -/
structure GroupSystem (k : ℕ) where
  t₀ : ℝ
  t₁ : ℝ
  ht : t₀ ≤ t₁
  N : ℝ
  hN : 0 < N
  L₀ : ℝ
  hL₀ : 0 ≤ L₀
  cls : Fin k → ℕ
  x : Fin k → ℝ → R3
  v : Fin k → ℝ → R3
  u : Fin k → ℝ → R3
  g : Fin k → ℝ → R3
  F : Fin k → ℝ → R3
  B : Fin k → ℝ → R3
  hx_cont : ∀ i, ContinuousOn (x i) (Icc t₀ t₁)
  hv_cont : ∀ i, ContinuousOn (v i) (Icc t₀ t₁)
  hx_int : ∀ i, ∀ a ∈ Icc t₀ t₁, ∀ b ∈ Icc t₀ t₁,
    x i b - x i a = ∫ t in a..b, v i t
  hv_eq : ∀ i, ∀ t ∈ Icc t₀ t₁, v i t = u i t + g i t
  hsep : ∀ i j, cls i = cls j → i ≠ j → ∀ t ∈ Icc t₀ t₁, 0 < ‖x i t - x j t‖
  hF_int : ∀ i, IntervalIntegrable (F i) volume t₀ t₁
  hB_int : ∀ i, IntervalIntegrable (B i) volume t₀ t₁
  hF_lip : ∀ i j, ∀ t ∈ Icc t₀ t₁, ‖F i t - F j t‖ ≤ L₀ * ‖x i t - x j t‖
  hu_int : ∀ i, ∀ a ∈ Icc t₀ t₁, ∀ b ∈ Icc t₀ t₁,
    u i b - u i a = ∫ t in a..b,
      (N⁻¹ • ∑ j ∈ Finset.univ.filter (fun j => cls i = cls j ∧ i ≠ j),
        coulombK (x i t - x j t) + F i t + B i t)

namespace GroupSystem

variable {k : ℕ} (S : GroupSystem k)

/-- The compact time interval `J = [t₀, t₁]`. -/
def J : Set ℝ := Icc S.t₀ S.t₁

/-- The relation `i ~ j`: distinct particles in the same interaction class. -/
def sim (i j : Fin k) : Prop := S.cls i = S.cls j ∧ i ≠ j

instance (i j : Fin k) : Decidable (S.sim i j) :=
  inferInstanceAs (Decidable (S.cls i = S.cls j ∧ i ≠ j))

/-- The set of interaction partners `{j | j ~ i}` of label `i`. -/
def partners (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => S.cls i = S.cls j ∧ i ≠ j)

lemma mem_partners {i j : Fin k} : j ∈ S.partners i ↔ S.sim i j := by
  simp [partners, sim]

/-- Pairwise distance `r_{ij}(t) = |x_i(t) - x_j(t)|`. -/
noncomputable def r (i j : Fin k) (t : ℝ) : ℝ := ‖S.x i t - S.x j t‖

/-- The right-hand side `u_i'(t)` of the velocity ODE \eqref{eq:modified}. -/
noncomputable def uDeriv (i : Fin k) (t : ℝ) : R3 :=
  S.N⁻¹ • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t) + S.F i t + S.B i t

lemma coulombK_continuousOn {i j : Fin k} (h : S.sim i j) :
    ContinuousOn (fun t => coulombK (S.x i t - S.x j t)) S.J := by
  unfold coulombK
  have hsub : ContinuousOn (fun t => S.x i t - S.x j t) S.J :=
    (S.hx_cont i).sub (S.hx_cont j)
  refine ContinuousOn.smul (M := ℝ) ?_ hsub
  refine ContinuousOn.inv₀ (hsub.norm.pow 3) ?_
  intro t ht
  exact pow_ne_zero 3 (ne_of_gt (S.hsep i j h.1 h.2 t ht))

lemma continuousOn_finset_sum_r3 {ι : Type*} (s : Finset ι) {f : ι → ℝ → R3} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h3 : ContinuousOn (fun x => f a x + ∑ i ∈ s, f i x) t := h1.add h2
    simpa only [Finset.sum_insert ha] using h3

lemma coulombSum_continuousOn (i : Fin k) :
    ContinuousOn (fun t => S.N⁻¹ • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t)) S.J := by
  refine ContinuousOn.const_smul ?_ S.N⁻¹
  exact continuousOn_finset_sum_r3 (S.partners i) fun j hj =>
    S.coulombK_continuousOn ((S.mem_partners).mp hj)

lemma uDeriv_intervalIntegrable (i : Fin k) :
    IntervalIntegrable (S.uDeriv i) volume S.t₀ S.t₁ := by
  have hc : IntervalIntegrable
      (fun t => S.N⁻¹ • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t)) volume S.t₀ S.t₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le S.ht]
    exact S.coulombSum_continuousOn i
  exact (hc.add (S.hF_int i)).add (S.hB_int i)

lemma hu_cont (i : Fin k) : ContinuousOn (S.u i) S.J := by
  have hbase : ContinuousOn (fun t => S.u i S.t₀ + ∫ s in S.t₀..t, S.uDeriv i s) S.J := by
    refine continuousOn_const.add ?_
    have hint : ∀ t ∈ uIcc S.t₀ S.t₁, IntervalIntegrable (S.uDeriv i) volume S.t₀ t := by
      intro t ht
      exact (S.uDeriv_intervalIntegrable i).mono_set (uIcc_subset_uIcc_left ht)
    have hcont := intervalIntegral.continuousOn_primitive_interval'
      (S.uDeriv_intervalIntegrable i) (left_mem_uIcc)
    rw [uIcc_of_le S.ht] at hcont
    exact hcont
  refine hbase.congr fun t ht => ?_
  have heq := S.hu_int i S.t₀ ⟨le_rfl, S.ht⟩ t ht
  simp only [uDeriv, partners] at *
  have : S.u i t = S.u i S.t₀ + (S.u i t - S.u i S.t₀) := by abel
  rw [this, heq]

/-- Restrict a `GroupSystem` to a compact subinterval `[a, b] ⊆ [t₀, t₁]`. -/
def restrict (a b : ℝ) (hab : a ≤ b) (ha : a ∈ S.J) (hb : b ∈ S.J) : GroupSystem k where
  t₀ := a
  t₁ := b
  ht := hab
  N := S.N
  hN := S.hN
  L₀ := S.L₀
  hL₀ := S.hL₀
  cls := S.cls
  x := S.x
  v := S.v
  u := S.u
  g := S.g
  F := S.F
  B := S.B
  hx_cont := fun i => (S.hx_cont i).mono (Icc_subset_Icc ha.1 hb.2)
  hv_cont := fun i => (S.hv_cont i).mono (Icc_subset_Icc ha.1 hb.2)
  hx_int := fun i c hc d hd =>
    S.hx_int i c (Icc_subset_Icc ha.1 hb.2 hc) d (Icc_subset_Icc ha.1 hb.2 hd)
  hv_eq := fun i t ht => S.hv_eq i t (Icc_subset_Icc ha.1 hb.2 ht)
  hsep := fun i j h1 h2 t ht => S.hsep i j h1 h2 t (Icc_subset_Icc ha.1 hb.2 ht)
  hF_int := fun i => (S.hF_int i).mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le S.ht]
    exact Icc_subset_Icc ha.1 hb.2)
  hB_int := fun i => (S.hB_int i).mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le S.ht]
    exact Icc_subset_Icc ha.1 hb.2)
  hF_lip := fun i j t ht => S.hF_lip i j t (Icc_subset_Icc ha.1 hb.2 ht)
  hu_int := fun i c hc d hd =>
    S.hu_int i c (Icc_subset_Icc ha.1 hb.2 hc) d (Icc_subset_Icc ha.1 hb.2 hd)

/-- Restrict a `GroupSystem` to a subset of labels given by an injective map `e : Fin m → Fin k`,
absorbing all cross-interactions with labels outside `range e` into `B`. -/
noncomputable def subSystem {m : ℕ} (e : Fin m → Fin k) (he : Function.Injective e) :
    GroupSystem m where
  t₀ := S.t₀
  t₁ := S.t₁
  ht := S.ht
  N := S.N
  hN := S.hN
  L₀ := S.L₀
  hL₀ := S.hL₀
  cls := fun i => S.cls (e i)
  x := fun i => S.x (e i)
  v := fun i => S.v (e i)
  u := fun i => S.u (e i)
  g := fun i => S.g (e i)
  F := fun i => S.F (e i)
  B := fun i t =>
    S.B (e i) t + S.N⁻¹ • ∑ j ∈ (S.partners (e i)).filter (fun j => j ∉ Finset.univ.image e),
      coulombK (S.x (e i) t - S.x j t)
  hx_cont := fun i => S.hx_cont (e i)
  hv_cont := fun i => S.hv_cont (e i)
  hx_int := fun i a ha b hb => S.hx_int (e i) a ha b hb
  hv_eq := fun i t ht => S.hv_eq (e i) t ht
  hsep := fun i j hcls hne t ht => S.hsep (e i) (e j) hcls (fun h => hne (he h)) t ht
  hF_int := fun i => S.hF_int (e i)
  hB_int := fun i => by
    refine (S.hB_int (e i)).add ?_
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le S.ht]
    refine ContinuousOn.const_smul ?_ S.N⁻¹
    exact continuousOn_finset_sum_r3 _ fun j hj =>
      S.coulombK_continuousOn ((S.mem_partners).mp (Finset.mem_of_mem_filter j hj))
  hF_lip := fun i j t ht => S.hF_lip (e i) (e j) t ht
  hu_int := fun i a ha b hb => by
    rw [S.hu_int (e i) a ha b hb]
    congr 1
    funext t
    -- Split `S.partners (e i)` into those in `image e` and those outside `image e`.
    have hsplit :
        ∑ j ∈ S.partners (e i), coulombK (S.x (e i) t - S.x j t) =
        (∑ j ∈ (S.partners (e i)).filter (fun j => j ∈ Finset.univ.image e),
          coulombK (S.x (e i) t - S.x j t)) +
        (∑ j ∈ (S.partners (e i)).filter (fun j => j ∉ Finset.univ.image e),
          coulombK (S.x (e i) t - S.x j t)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have himg :
        ∑ j ∈ (S.partners (e i)).filter (fun j => j ∈ Finset.univ.image e),
          coulombK (S.x (e i) t - S.x j t) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => S.cls (e i) = S.cls (e j) ∧ i ≠ j),
          coulombK (S.x (e i) t - S.x (e j) t) := by
      symm
      refine Finset.sum_nbij e ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_filter, partners, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨⟨hj.1, fun h => hj.2 (he h)⟩, j, rfl⟩
      · intro j₁ _ j₂ _ h
        exact he h
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        rcases hj with ⟨hj1, hj2⟩
        rw [Finset.mem_image] at hj2
        rcases hj2 with ⟨j', _, rfl⟩
        rw [S.mem_partners] at hj1
        exact ⟨j', by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hj1.1, fun h => hj1.2 (congrArg e h)⟩, rfl⟩
      · intro j _
        rfl
    change S.N⁻¹ • ∑ j ∈ S.partners (e i), coulombK (S.x (e i) t - S.x j t) + S.F (e i) t +
        S.B (e i) t = _
    rw [hsplit, himg, smul_add]
    abel

/-- The close-encounter visit set \eqref{eq:visit} for a pair `(i, j)`. -/
def visitSet (p Q : ℝ) (i j : Fin k) : Set ℝ :=
  {t ∈ S.J | ‖S.x i t - S.x j t‖ ≤ p ∧
    (‖S.v i t - S.v j t‖ ≥ Q ∨ (S.sim i j ∧ S.N * Q ^ 2 * ‖S.x i t - S.x j t‖ ≤ 1))}

end GroupSystem

/-- A set `E ⊆ ℝ` can be covered by at most `C` closed intervals of length at most `len`. -/
def CoveredByIntervals (E : Set ℝ) (C : ℕ) (len : ℝ) : Prop :=
  ∃ (m : ℕ) (I : Fin m → ℝ × ℝ),
    m ≤ C ∧
    (∀ r, (I r).1 ≤ (I r).2 ∧ (I r).2 - (I r).1 ≤ len) ∧
    E ⊆ ⋃ r, Icc (I r).1 (I r).2

namespace CoveredByIntervals

lemma mono_set {E₁ E₂ : Set ℝ} {C : ℕ} {len : ℝ} (hsub : E₁ ⊆ E₂)
    (h : CoveredByIntervals E₂ C len) : CoveredByIntervals E₁ C len := by
  rcases h with ⟨m, I, hm, hlen, hcov⟩
  exact ⟨m, I, hm, hlen, hsub.trans hcov⟩

lemma mono_card {E : Set ℝ} {C₁ C₂ : ℕ} {len : ℝ} (hC : C₁ ≤ C₂)
    (h : CoveredByIntervals E C₁ len) : CoveredByIntervals E C₂ len := by
  rcases h with ⟨m, I, hm, hlen, hcov⟩
  exact ⟨m, I, hm.trans hC, hlen, hcov⟩

lemma mono_len {E : Set ℝ} {C : ℕ} {len₁ len₂ : ℝ} (hlen : len₁ ≤ len₂)
    (h : CoveredByIntervals E C len₁) : CoveredByIntervals E C len₂ := by
  rcases h with ⟨m, I, hm, hI, hcov⟩
  exact ⟨m, I, hm, fun r => ⟨(hI r).1, (hI r).2.trans hlen⟩, hcov⟩

lemma empty (len : ℝ) : CoveredByIntervals ∅ 0 len :=
  ⟨0, Fin.elim0, le_rfl, fun r => r.elim0, by simp⟩

lemma union {E₁ E₂ : Set ℝ} {C₁ C₂ : ℕ} {len : ℝ}
    (h₁ : CoveredByIntervals E₁ C₁ len) (h₂ : CoveredByIntervals E₂ C₂ len) :
    CoveredByIntervals (E₁ ∪ E₂) (C₁ + C₂) len := by
  rcases h₁ with ⟨m₁, I₁, hm₁, hlen₁, hcov₁⟩
  rcases h₂ with ⟨m₂, I₂, hm₂, hlen₂, hcov₂⟩
  refine ⟨m₁ + m₂, Fin.append I₁ I₂, Nat.add_le_add hm₁ hm₂, ?_, ?_⟩
  · intro r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [Fin.append_left]; exact hlen₁ i
    · simp only [Fin.append_right]; exact hlen₂ j
  · intro x hx
    rcases hx with hx₁ | hx₂
    · rcases mem_iUnion.mp (hcov₁ hx₁) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨Fin.castAdd m₂ i, by simpa [Fin.append_left] using hi⟩
    · rcases mem_iUnion.mp (hcov₂ hx₂) with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨Fin.natAdd m₁ j, by simpa [Fin.append_right] using hj⟩

lemma biUnion_fin {n : ℕ} {E : Fin n → Set ℝ} {C : Fin n → ℕ} {len : ℝ}
    (h : ∀ i, CoveredByIntervals (E i) (C i) len) :
    CoveredByIntervals (⋃ i, E i) (∑ i, C i) len := by
  induction n with
  | zero =>
    simpa using empty len
  | succ n ih =>
    have h1 := h 0
    have h2 := ih (E := fun i => E i.succ) (C := fun i => C i.succ) (fun i => h i.succ)
    have hunion : (⋃ i : Fin (n + 1), E i) = E 0 ∪ ⋃ i : Fin n, E i.succ := by
      ext x
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
    rw [hunion, Fin.sum_univ_succ]
    exact union h1 h2

lemma biUnion_fin_const {n C : ℕ} {E : Fin n → Set ℝ} {len : ℝ}
    (h : ∀ i, CoveredByIntervals (E i) C len) :
    CoveredByIntervals (⋃ i, E i) (n * C) len := by
  have := biUnion_fin h
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this

/-- Any compact interval `[a, b]` with `a ≤ b` and `b - a ≤ K * len` (where `len > 0`) can be
covered by `Nat.ceil K + 1` intervals of length at most `len`. -/
lemma Icc_of_le_mul {a b len : ℝ} (hab : a ≤ b) (hlen : 0 < len) {K : ℝ}
    (hK : b - a ≤ K * len) :
    CoveredByIntervals (Icc a b) (Nat.ceil (max K 0) + 1) len := by
  set m : ℕ := Nat.ceil (max K 0) + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : b - a ≤ m * len := by
    have h1 : K ≤ max K 0 := le_max_left _ _
    have h2 : max K 0 ≤ Nat.ceil (max K 0) := Nat.le_ceil _
    have h3 : (Nat.ceil (max K 0) : ℝ) ≤ m := by exact_mod_cast Nat.le_succ _
    nlinarith
  let step : ℝ := (b - a) / m
  have hstep_nonneg : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hm_pos.le
  have hstep_le : step ≤ len := by
    rw [div_le_iff₀ hm_pos]
    linarith [hm_ge]
  refine ⟨m, fun r => (a + r * step, a + (r + 1 : ℕ) * step), le_rfl, ?_, ?_⟩
  · intro r
    constructor
    · have : (r : ℝ) * step ≤ ((r + 1 : ℕ) : ℝ) * step := by
        push_cast
        nlinarith
      linarith
    · push_cast
      linarith
  · intro x hx
    rcases hx with ⟨hax, hxb⟩
    by_cases hba : b = a
    · have hx' : x = a := le_antisymm (hba ▸ hxb) hax
      subst hx'
      refine mem_iUnion.mpr ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      simp [step, hba]
    · have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba))
      have hstep_pos : 0 < step := div_pos hba_pos hm_pos
      let idx : ℕ := min (m - 1) (Nat.floor ((x - a) / step))
      have hidx_lt : idx < m := by
        exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one)
      refine mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
      · have hle : (idx : ℝ) ≤ (x - a) / step := by
          have h1 : (idx : ℝ) ≤ Nat.floor ((x - a) / step) := by
            exact_mod_cast min_le_right _ _
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) hstep_pos.le))
        have := (le_div_iff₀ hstep_pos).mp hle
        linarith
      · by_cases hmin : Nat.floor ((x - a) / step) ≤ m - 1
        · have hidx_eq : idx = Nat.floor ((x - a) / step) := min_eq_right hmin
          have hlt : (x - a) / step < (idx : ℝ) + 1 := by
            rw [hidx_eq]
            exact Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hstep_pos).mp hlt
          push_cast
          linarith
        · have hidx_eq : idx = m - 1 := min_eq_left (le_of_not_ge hmin)
          have hsucc : ((idx + 1 : ℕ) : ℝ) = m := by
            rw [hidx_eq]
            have : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_pos _)
            exact_mod_cast this
          dsimp only
          rw [hsucc]
          have : (m : ℝ) * step = b - a := mul_div_cancel₀ (b - a) (ne_of_gt hm_pos)
          linarith

/-- If `E` is covered by `C` intervals of length at most `K * len` (with `len > 0`), then
`E` is covered by `C * (Nat.ceil (max K 0) + 1)` intervals of length at most `len`. -/
lemma rescale {E : Set ℝ} {C : ℕ} {K len : ℝ} (hlen : 0 < len)
    (h : CoveredByIntervals E C (K * len)) :
    CoveredByIntervals E (C * (Nat.ceil (max K 0) + 1)) len := by
  rcases h with ⟨m, I, hm, hI, hcov⟩
  have hpiece : ∀ r : Fin m,
      CoveredByIntervals (Icc (I r).1 (I r).2) (Nat.ceil (max K 0) + 1) len := fun r =>
    Icc_of_le_mul (hI r).1 hlen (hI r).2
  have hunion := biUnion_fin_const hpiece
  exact (hunion.mono_set hcov).mono_card (Nat.mul_le_mul_right _ hm)

end CoveredByIntervals

end Section1
end CoulombR3
