import CoulombR3.Section1.Bulk
import CoulombR3.Section1.BulkCombinatorics
import CoulombR3.Section1.GroupRelabel
import CoulombR3.Section1.ProbeMeasurable

/-!
# Proof of Proposition `p:bulk` (Section 1.4)

Work in progress.  The file collects the modular intermediate results of the proof of
`proposition_bulk`, starting with the deterministic/algebraic parts of Steps 1--4.
-/

open scoped BigOperators
open MeasureTheory Set
open Filter

namespace CoulombR3
namespace Section1

universe u

/-! ### Strong components: basic membership and partition lemmas -/

lemma mem_bulkStrongComponent {k : ℕ} (G : SimpleGraph (Fin k)) (i j : Fin k) :
    j ∈ bulkStrongComponent G i ↔ G.Reachable i j := by
  simp [bulkStrongComponent]

lemma self_mem_bulkStrongComponent {k : ℕ} (G : SimpleGraph (Fin k)) (i : Fin k) :
    i ∈ bulkStrongComponent G i := by
  simp [bulkStrongComponent]

lemma bulkStrongComponent_eq_of_reachable {k : ℕ} (G : SimpleGraph (Fin k)) {i j : Fin k}
    (h : G.Reachable i j) :
    bulkStrongComponent G i = bulkStrongComponent G j := by
  ext x
  rw [mem_bulkStrongComponent, mem_bulkStrongComponent]
  constructor
  · intro hx
    exact h.symm.trans hx
  · intro hx
    exact h.trans hx

lemma bulkStrongComponent_eq_of_mem {k : ℕ} (G : SimpleGraph (Fin k)) {i j : Fin k}
    (h : j ∈ bulkStrongComponent G i) :
    bulkStrongComponent G j = bulkStrongComponent G i := by
  rw [bulkStrongComponent_eq_of_reachable G ((mem_bulkStrongComponent G i j).mp h)]

lemma mem_of_mem_union {k : ℕ} {G : SimpleGraph (Fin k)} {a b : Fin k}
    {i : Fin k} (hi : i ∈ bulkStrongComponent G a ∪ bulkStrongComponent G b) :
    i ∈ bulkStrongComponent G a ∨ i ∈ bulkStrongComponent G b := by
  simpa using hi

lemma union_subset_of_components {k : ℕ} (G : SimpleGraph (Fin k)) (a b : Fin k) :
    bulkStrongComponent G a ⊆ bulkStrongComponent G a ∪ bulkStrongComponent G b :=
  Finset.subset_union_left

lemma erase_union_mem_admissible {k : ℕ} (G : SimpleGraph (Fin k))
    (K0 : ℕ) (a b : Fin k) {i : Fin k}
    (hi : i ∈ bulkStrongComponent G a ∪ bulkStrongComponent G b)
    (hcard : ∀ j : Fin k, (bulkStrongComponent G j).card ≤ K0) :
    IsBulkAdmissible G K0 i
      ((bulkStrongComponent G a ∪ bulkStrongComponent G b).erase i) := by
  classical
  set U : Finset (Fin k) := bulkStrongComponent G a ∪ bulkStrongComponent G b with hU
  have hiU : i ∈ U := hi
  refine ⟨Finset.notMem_erase i U, ?_, ?_⟩
  · intro j hj
    have hij : G.Reachable i j := SimpleGraph.Adj.reachable hj
    have hjU' : j ∈ bulkStrongComponent G a ∪ bulkStrongComponent G b := by
      rcases mem_of_mem_union hi with hia | hib
      · refine Finset.mem_union_left _ ?_
        exact (mem_bulkStrongComponent G a j).mpr
          (((mem_bulkStrongComponent G a i).mp hia).trans hij)
      · refine Finset.mem_union_right _ ?_
        exact (mem_bulkStrongComponent G b j).mpr
          (((mem_bulkStrongComponent G b i).mp hib).trans hij)
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hj).symm, by simpa [hU] using hjU'⟩
  · have hc : U.card ≤ 2 * K0 := by
      have h1 := hcard a
      have h2 := hcard b
      have hcard_union : U.card ≤ (bulkStrongComponent G a).card +
          (bulkStrongComponent G b).card := Finset.card_union_le _ _
      omega
    have hci : i ∈ U := hiU
    have hpos : 0 < U.card := Finset.card_pos.mpr ⟨i, hci⟩
    have := Finset.card_erase_of_mem hci
    omega

/-! ### Continuity and integrability of the remainder integrand -/

section Physical

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}

lemma isPhysical_facts (hP : IsPhysicalSystem B S ω s P) :
    0 ≤ s ∧ s ≤ B.T ∧ P.t₀ = 0 ∧ P.t₁ = s ∧ P.N = (N : ℝ) ∧
      P.cls = (fun _ => (0 : ℕ)) := by
  rcases hP with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h7⟩

lemma continuousOn_bulkPairForce (hP : IsPhysicalSystem B S ω s P) {i j : Fin N}
    (hij : i ≠ j) :
    ContinuousOn (fun t => bulkPairForce P i j t) (Icc (0 : ℝ) s) := by
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht₀, ht₁, hPN, hcls⟩
  have hsim : P.sim i j := ⟨by rw [hcls], hij⟩
  have hc := P.coulombK_continuousOn hsim
  have hc' : ContinuousOn (fun t => coulombK (P.x i t - P.x j t)) (Icc (0 : ℝ) s) := by
    simpa [GroupSystem.J, ht₀, ht₁] using hc
  exact ContinuousOn.const_smul hc' P.N⁻¹

lemma continuousOn_bulkE (hP : IsPhysicalSystem B S ω s P) (i : Fin N) :
    ContinuousOn (fun t => B.E t (P.x i t)) (Icc (0 : ℝ) s) := by
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht₀, ht₁, hPN, hcls⟩
  have hx : ContinuousOn (fun t => P.x i t) (Icc (0 : ℝ) s) := by
    simpa [GroupSystem.J, ht₀, ht₁] using P.hx_cont i
  have hpair : ContinuousOn (fun t : ℝ => (t, P.x i t)) (Icc (0 : ℝ) s) :=
    continuousOn_id.prodMk hx
  have hmap : MapsTo (fun t : ℝ => (t, P.x i t)) (Icc (0 : ℝ) s)
      (Icc (0 : ℝ) B.T ×ˢ (Set.univ : Set R3)) := by
    intro t ht
    exact ⟨⟨ht.1, ht.2.trans hsT⟩, Set.mem_univ _⟩
  simpa [Function.comp_def] using B.hE_cont.comp hpair hmap

lemma continuousOn_bulkRemainderIntegrand (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) (A : Finset (Fin N)) :
    ContinuousOn (bulkRemainderIntegrand B P i A) (Icc (0 : ℝ) s) := by
  classical
  unfold bulkRemainderIntegrand
  refine ContinuousOn.sub ?_ (continuousOn_bulkE hP i)
  refine GroupSystem.continuousOn_finset_sum_r3 _ fun j hj => ?_
  have hj' := Finset.mem_filter.mp hj
  exact continuousOn_bulkPairForce hP (Ne.symm hj'.2.2)

lemma intervalIntegrable_bulkRemainderIntegrand (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) (A : Finset (Fin N)) :
    IntervalIntegrable (bulkRemainderIntegrand B P i A) volume (0 : ℝ) s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (isPhysical_facts hP).1]
  exact continuousOn_bulkRemainderIntegrand hP i A

lemma intervalIntegrable_bulkPairForce (hP : IsPhysicalSystem B S ω s P)
    {i j : Fin N} (hij : i ≠ j) :
    IntervalIntegrable (fun t => bulkPairForce P i j t) volume (0 : ℝ) s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (isPhysical_facts hP).1]
  exact continuousOn_bulkPairForce hP hij

lemma integrableOn_inv_bulkR_Icc (hP : IsPhysicalSystem B S ω s P) {i j : Fin N}
    (hij : i ≠ j) {t : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) :
    IntegrableOn (fun u : ℝ => (P.r i j u ^ 2)⁻¹) (Icc (0 : ℝ) t) volume := by
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0P, hcls, hF, hB, hg, huv, hx0, hv0⟩
  have hr_cont : ContinuousOn (P.r i j) (Icc (0 : ℝ) t) := by
    have h := ((P.hx_cont i).sub (P.hx_cont j)).norm
    have h' : ContinuousOn (fun x => ‖P.x i x - P.x j x‖) (Icc (0 : ℝ) s) := by
      simpa [GroupSystem.J, ht0P, ht1P] using h
    have h'' := h'.mono (Icc_subset_Icc le_rfl hts)
    change ContinuousOn (fun x => ‖P.x i x - P.x j x‖) (Icc (0 : ℝ) t)
    exact h''
  have hr_pos : ∀ u ∈ Icc (0 : ℝ) t, 0 < P.r i j u := by
    intro u hu
    have hclsij : P.cls i = P.cls j := by rw [hcls]
    have hu' : u ∈ Icc P.t₀ P.t₁ := by
      rw [ht0P, ht1P]
      exact ⟨hu.1, hu.2.trans hts⟩
    exact P.hsep i j hclsij hij u hu'
  have hf_cont : ContinuousOn (fun u : ℝ => (P.r i j u ^ 2)⁻¹) (Icc (0 : ℝ) t) :=
    (hr_cont.pow 2).inv₀ fun u hu => pow_ne_zero 2 (ne_of_gt (hr_pos u hu))
  exact hf_cont.integrableOn_Icc

lemma intervalIntegrable_bulkE (hP : IsPhysicalSystem B S ω s P) (i : Fin N) :
    IntervalIntegrable (fun t => B.E t (P.x i t)) volume (0 : ℝ) s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (isPhysical_facts hP).1]
  exact continuousOn_bulkE hP i

lemma continuousOn_characteristicE {s : ℝ} (hst : s ≤ B.T) (i : Fin N) :
    ContinuousOn (fun t => B.E t (S.Y i t ω)) (Icc (0 : ℝ) s) := by
  have hY : ContinuousOn (fun t => S.Y i t ω) (Icc (0 : ℝ) s) :=
    (S.continuousOn_Y i ω).mono (Icc_subset_Icc le_rfl hst)
  have hpair : ContinuousOn (fun t : ℝ => (t, S.Y i t ω)) (Icc (0 : ℝ) s) :=
    continuousOn_id.prodMk hY
  have hmap : MapsTo (fun t : ℝ => (t, S.Y i t ω)) (Icc (0 : ℝ) s)
      (Icc (0 : ℝ) B.T ×ˢ (Set.univ : Set R3)) := by
    intro t ht
    exact ⟨⟨ht.1, ht.2.trans hst⟩, Set.mem_univ _⟩
  simpa [Function.comp_def] using B.hE_cont.comp hpair hmap

lemma intervalIntegrable_characteristicE {s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ B.T) (i : Fin N) :
    IntervalIntegrable (fun t => B.E t (S.Y i t ω)) volume (0 : ℝ) s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs0]
  exact continuousOn_characteristicE hst i

/-! ### Splitting a remainder into a remainder for a larger index set and force terms -/

lemma bulkRemainderIntegrand_eq_add_of_subset
    (B : VlasovBackground) {N : ℕ} (P : GroupSystem N) (i : Fin N)
    {A S : Finset (Fin N)} (hAS : A ⊆ S) (hiS : i ∉ S) (t : ℝ) :
    bulkRemainderIntegrand B P i A t =
      bulkRemainderIntegrand B P i S t +
        ∑ j ∈ S.filter (fun j => j ∉ A), bulkPairForce P i j t := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter (fun j => j ∉ S ∧ j ≠ i) with hT
  set R : Finset (Fin N) := S.filter (fun j => j ∉ A) with hR
  have hset : Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i) = T ∪ R := by
    ext j
    simp only [hT, hR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hjA, hji⟩
      by_cases hjS : j ∈ S
      · exact Or.inr ⟨hjS, hjA⟩
      · exact Or.inl ⟨hjS, hji⟩
    · rintro (⟨hjS, hji⟩ | ⟨hjS, hjA⟩)
      · exact ⟨fun hA => hjS (hAS hA), hji⟩
      · exact ⟨hjA, fun hji => hiS (hji ▸ hjS)⟩
  have hdisj : Disjoint T R := by
    rw [Finset.disjoint_left]
    intro j hjT hjR
    exact (Finset.mem_filter.mp hjT).2.1 (Finset.mem_filter.mp hjR).1
  unfold bulkRemainderIntegrand
  rw [hset, Finset.sum_union hdisj]
  have hS : Finset.univ.filter (fun j => j ∉ S ∧ j ≠ i) = T := rfl
  rw [hS]
  abel

lemma intervalIntegrable_bulkPairForce_sum (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) (S : Finset (Fin N)) (hiS : i ∉ S) :
    IntervalIntegrable (fun t => ∑ j ∈ S, bulkPairForce P i j t) volume (0 : ℝ) s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (isPhysical_facts hP).1]
  refine GroupSystem.continuousOn_finset_sum_r3 S fun j hj => ?_
  exact continuousOn_bulkPairForce hP (fun h => hiS (h ▸ hj))

lemma norm_bulkPairForce {N : ℕ} (P : GroupSystem N) (i j : Fin N) (t : ℝ) :
    ‖bulkPairForce P i j t‖ = P.N⁻¹ * (P.r i j t ^ 2)⁻¹ := by
  unfold bulkPairForce
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr P.hN.le), norm_coulombK]
  rfl

lemma norm_integral_bulkPairForce_sum_le (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) (A : Finset (Fin N)) (hiA : i ∉ A) {t : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) :
    ‖∫ u in (0 : ℝ)..t, ∑ j ∈ A, bulkPairForce P i j u‖ ≤
      ∑ j ∈ A, P.I_int i j (Icc (0 : ℝ) t) := by
  classical
  have hcont : ContinuousOn (fun u => ∑ j ∈ A, bulkPairForce P i j u)
      (Icc (0 : ℝ) s) := by
    refine GroupSystem.continuousOn_finset_sum_r3 A fun j hj => ?_
    exact continuousOn_bulkPairForce hP (fun h => hiA (h ▸ hj))
  have hint_s : IntervalIntegrable (fun u => ∑ j ∈ A, bulkPairForce P i j u)
      volume (0 : ℝ) s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (isPhysical_facts hP).1]
    exact hcont
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le (isPhysical_facts hP).1]
      exact ⟨ht0, hts⟩)
  have hint : IntervalIntegrable (fun u => ∑ j ∈ A, bulkPairForce P i j u)
      volume (0 : ℝ) t := hint_s.mono_set hsub
  have h1 : ‖∫ u in (0 : ℝ)..t, ∑ j ∈ A, bulkPairForce P i j u‖ ≤
      ∫ u in (0 : ℝ)..t, ‖∑ j ∈ A, bulkPairForce P i j u‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht0
  have h2 : (∫ u in (0 : ℝ)..t, ‖∑ j ∈ A, bulkPairForce P i j u‖) ≤
      ∫ u in (0 : ℝ)..t, ∑ j ∈ A, ‖bulkPairForce P i j u‖ := by
    refine intervalIntegral.integral_mono_on ht0 hint.norm ?_ ?_
    · have hnorm : ContinuousOn (fun u => ∑ j ∈ A, ‖bulkPairForce P i j u‖)
          (Icc (0 : ℝ) s) := by
        refine continuousOn_finset_sum_real A fun j hj => ?_
        have hij : i ≠ j := fun h => hiA (h ▸ hj)
        exact (continuousOn_bulkPairForce hP hij).norm
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht0]
      exact hnorm.mono (Icc_subset_Icc le_rfl hts)
    · intro u _
      exact norm_sum_le _ _
  have h3 : (∫ u in (0 : ℝ)..t, ∑ j ∈ A, ‖bulkPairForce P i j u‖) =
      ∑ j ∈ A, P.I_int i j (Icc (0 : ℝ) t) := by
    have hsumint : (∫ u in (0 : ℝ)..t, ∑ j ∈ A, ‖bulkPairForce P i j u‖) =
        ∑ j ∈ A, ∫ u in (0 : ℝ)..t, ‖bulkPairForce P i j u‖ := by
      refine integral_finset_sum_real A (f := fun j u => ‖bulkPairForce P i j u‖) ?_
      intro j hj
      have hij : i ≠ j := fun h => hiA (h ▸ hj)
      have hci : ContinuousOn (fun u => bulkPairForce P i j u) (Icc (0 : ℝ) s) :=
        continuousOn_bulkPairForce hP hij
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht0]
      exact hci.norm.mono (Icc_subset_Icc le_rfl hts)
    rw [hsumint]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      (∫ u in (0 : ℝ)..t, ‖bulkPairForce P i j u‖)
          = ∫ u in Ioc (0 : ℝ) t, ‖bulkPairForce P i j u‖ :=
            intervalIntegral.integral_of_le ht0
      _ = ∫ u in Icc (0 : ℝ) t, ‖bulkPairForce P i j u‖ :=
            (integral_Icc_eq_integral_Ioc).symm
      _ = ∫ u in Icc (0 : ℝ) t, P.N⁻¹ * (P.r i j u ^ 2)⁻¹ := by
            refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
            rw [norm_bulkPairForce]
      _ = P.N⁻¹ * ∫ u in Icc (0 : ℝ) t, (P.r i j u ^ 2)⁻¹ := by
            rw [integral_const_mul]
      _ = P.I_int i j (Icc (0 : ℝ) t) := rfl
  linarith

lemma bulkRemainderIntegral_eq_add_of_subset (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) {A S' : Finset (Fin N)} (hAS : A ⊆ S') (hiS : i ∉ S')
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) s) :
    bulkRemainderIntegral B P i A t =
      bulkRemainderIntegral B P i S' t +
        ∫ u in (0 : ℝ)..t,
          ∑ j ∈ S'.filter (fun j => j ∉ A), bulkPairForce P i j u := by
  unfold bulkRemainderIntegral
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le (isPhysical_facts hP).1]
      exact ht)
  have hcongr : EqOn (bulkRemainderIntegrand B P i A)
      (fun u => bulkRemainderIntegrand B P i S' u +
        ∑ j ∈ S'.filter (fun j => j ∉ A), bulkPairForce P i j u) (uIcc (0 : ℝ) t) := by
    intro u _
    exact bulkRemainderIntegrand_eq_add_of_subset B P i hAS hiS u
  have hf : IntervalIntegrable (bulkRemainderIntegrand B P i S') volume (0 : ℝ) t :=
    (intervalIntegrable_bulkRemainderIntegrand hP i S').mono_set hsub
  have hg : IntervalIntegrable
      (fun u => ∑ j ∈ S'.filter (fun j => j ∉ A), bulkPairForce P i j u)
      volume (0 : ℝ) t :=
    (intervalIntegrable_bulkPairForce_sum hP i (S'.filter (fun j => j ∉ A))
      (by
        intro hi
        exact hiS (Finset.mem_filter.mp hi).1)).mono_set hsub
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hf hg]

end Physical

/-! ### An abstract geometric bootstrap -/

/-- If `f 0 = 0` and `f` changes by at most `C A exp (b / h)` over every interval
`[a, b] ⊆ [0, ∞)` of length at most `h`, then `|f t| ≤ C A exp (t / h) / (1 - exp (-1))`. -/
lemma geometric_bootstrap {h A C T : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hlocal : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ h →
      |f b - f a| ≤ C * (A * Real.exp (b / h))) :
    ∀ t : ℝ, 0 ≤ t → t ≤ T →
      |f t| ≤ C * (A * Real.exp (t / h)) * (1 - Real.exp (-1))⁻¹ := by
  intro t ht htT
  by_cases ht0 : t = 0
  · subst t
    simp [hf0]
    positivity
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hth : 0 < t / h := div_pos htpos hh
  set n : ℕ := Nat.ceil (t / h) with hn
  have hnpos : 0 < n := Nat.ceil_pos.mpr hth
  have ht_le : t ≤ (n : ℝ) * h := by
    have h1 : t / h ≤ (n : ℝ) := Nat.le_ceil (t / h)
    exact (div_le_iff₀ hh).mp h1
  let g : ℕ → ℝ := fun k => max (t - (k : ℝ) * h) 0
  have hg0 : g 0 = t := by simp [g, ht]
  have hgn : g n = 0 := by
    have h : t - (n : ℝ) * h ≤ 0 := by linarith
    simp [g, h]
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k => le_max_right _ _
  have hg_anti : ∀ k, g (k + 1) ≤ g k := by
    intro k
    have h : t - ((k + 1 : ℕ) : ℝ) * h ≤ t - (k : ℝ) * h := by
      push_cast
      nlinarith [hh]
    exact max_le_max h le_rfl
  have hg_step : ∀ k, g k - g (k + 1) ≤ h := by
    intro k
    unfold g
    have hle : t - ((k + 1 : ℕ) : ℝ) * h = (t - (k : ℝ) * h) - h := by
      push_cast
      ring
    rw [hle]
    by_cases hpos : 0 < t - (k : ℝ) * h
    · rcases le_or_gt 0 (t - (k : ℝ) * h - h) with hcase | hcase
      · rw [max_eq_left (le_of_lt hpos), max_eq_left hcase]
        ring_nf
        exact le_rfl
      · rw [max_eq_left (le_of_lt hpos), max_eq_right (le_of_lt hcase)]
        linarith
    · push Not at hpos
      have h1 : max (t - (k : ℝ) * h) 0 = 0 := max_eq_right hpos
      have h2 : max (t - (k : ℝ) * h - h) 0 = 0 :=
        max_eq_right (by linarith)
      rw [h1, h2, sub_zero]
      exact hh.le
  -- telescoping
  have htel : f t = ∑ k ∈ Finset.range n, (f (g k) - f (g (k + 1))) := by
    have hsum := Finset.sum_range_sub (fun k => f (g k)) n
    have hneg : ∑ k ∈ Finset.range n, (f (g k) - f (g (k + 1))) =
        -(∑ k ∈ Finset.range n, (f (g (k + 1)) - f (g k))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have htel' : ∑ k ∈ Finset.range n, (f (g k) - f (g (k + 1))) =
        f (g 0) - f (g n) := by
      rw [hneg, hsum]
      ring
    calc
      f t = f (g 0) := by rw [← hg0]
      _ = f (g 0) - f (g n) := by rw [hgn, hf0, sub_zero]
      _ = ∑ k ∈ Finset.range n, (f (g k) - f (g (k + 1))) := htel'.symm
  have hpt : ∀ k ∈ Finset.range n,
      |f (g k) - f (g (k + 1))| ≤ C * (A * Real.exp (g k / h)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hklt : (k : ℝ) < t / h := by
      have : k < Nat.ceil (t / h) := by simpa [hn] using hkn
      exact Nat.lt_ceil.mp this
    have hgt : (k : ℝ) * h < t := (lt_div_iff₀ hh).mp hklt
    have hgk : g k = t - (k : ℝ) * h := max_eq_left (by linarith)
    have hgkT : g k ≤ T := by
      have hle : g k ≤ t := by
        unfold g
        refine max_le ?_ ht
        nlinarith [mul_nonneg (Nat.cast_nonneg k) hh.le]
      linarith
    have hlocal' := hlocal (g (k + 1)) (g k) (hg_nonneg (k + 1)) (hg_anti k) hgkT (hg_step k)
    simpa [hgk] using hlocal'
  have hexp : ∀ k : ℕ, k < n →
      Real.exp (g k / h) = Real.exp (t / h) * (Real.exp (-1)) ^ k := by
    intro k
    intro hkn
    have hgk : g k = t - (k : ℝ) * h := by
      have hklt : (k : ℝ) < t / h := by
        have : k < Nat.ceil (t / h) := by simpa [hn] using hkn
        exact Nat.lt_ceil.mp this
      have hgt : (k : ℝ) * h < t := (lt_div_iff₀ hh).mp hklt
      exact max_eq_left (by linarith)
    rw [hgk]
    have hdiv : (t - (k : ℝ) * h) / h = t / h - (k : ℝ) := by
      field_simp [ne_of_gt hh]
    rw [hdiv, Real.exp_sub]
    have hexpneg' : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
      calc
        Real.exp (-(k : ℝ)) = Real.exp (-1 * (k : ℝ)) := by ring_nf
        _ = Real.exp ((k : ℝ) * (-1)) := by ring_nf
        _ = Real.exp (-1) ^ k := by rw [Real.exp_natCast_mul]
    rw [div_eq_mul_inv, ← Real.exp_neg, hexpneg']
  have hstepsum : ∑ k ∈ Finset.range n, |f (g k) - f (g (k + 1))| ≤
      C * (A * Real.exp (t / h)) * ∑ k ∈ Finset.range n, (Real.exp (-1)) ^ k := by
    calc
      ∑ k ∈ Finset.range n, |f (g k) - f (g (k + 1))|
          ≤ ∑ k ∈ Finset.range n, C * (A * Real.exp (g k / h)) :=
            Finset.sum_le_sum hpt
      _ = ∑ k ∈ Finset.range n, C * (A * (Real.exp (t / h) * (Real.exp (-1)) ^ k)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [hexp k (Finset.mem_range.mp hk)]
      _ = C * (A * Real.exp (t / h)) * ∑ k ∈ Finset.range n, (Real.exp (-1)) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
  have hgeom : ∑ k ∈ Finset.range n, (Real.exp (-1)) ^ k ≤ (1 - Real.exp (-1))⁻¹ := by
    have h1 : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have hgeom' := geom_sum_Ico_le_of_lt_one (x := Real.exp (-1)) (m := 0) (n := n)
      (le_of_lt (Real.exp_pos (-1))) h1
    simpa using hgeom'
  calc
    |f t| = |∑ k ∈ Finset.range n, (f (g k) - f (g (k + 1)))| := by rw [htel]
    _ ≤ ∑ k ∈ Finset.range n, |f (g k) - f (g (k + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ C * (A * Real.exp (t / h)) * ∑ k ∈ Finset.range n, (Real.exp (-1)) ^ k := hstepsum
    _ ≤ C * (A * Real.exp (t / h)) * (1 - Real.exp (-1))⁻¹ := by
        refine mul_le_mul_of_nonneg_left hgeom ?_
        positivity

/-! ### Gronwall estimate for the trajectory shift -/

/-- If a nonnegative continuous `Z` satisfies
`Z t ≤ A t + L0 * ∫_0^t (∫_0^u Z)`, with `A ≥ 0` nondecreasing and continuous, then
`Z t ≤ (1 + L0 e^{L0}) A t` on `[0, s']` (for `s' ≤ 1`). -/
lemma gronwall_shift_bound {s' L0 : ℝ} (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1)
    (hL0 : 0 ≤ L0) {Z A : ℝ → ℝ}
    (hZ_cont : ContinuousOn Z (Icc (0 : ℝ) s'))
    (hZ_nn : ∀ t ∈ Icc (0 : ℝ) s', 0 ≤ Z t)
    (hA_cont : ContinuousOn A (Icc (0 : ℝ) s'))
    (hA_nn : ∀ t ∈ Icc (0 : ℝ) s', 0 ≤ A t)
    (hA_mono : ∀ t ∈ Icc (0 : ℝ) s', ∀ u ∈ Icc (0 : ℝ) s', t ≤ u → A t ≤ A u)
    (hZ_bound : ∀ t ∈ Icc (0 : ℝ) s',
      Z t ≤ A t + L0 * ∫ u in (0 : ℝ)..t, (∫ v in (0 : ℝ)..u, Z v)) :
    ∀ t ∈ Icc (0 : ℝ) s', Z t ≤ (1 + L0 * Real.exp L0) * A t := by
  intro t0 ht0
  have ht0_le : t0 ≤ s' := ht0.2
  have hZ_full : IntervalIntegrable Z volume (0 : ℝ) s' := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs'0]
    exact hZ_cont
  let F : ℝ → ℝ := fun t => ∫ v in (0 : ℝ)..t, Z v
  have hF_cont_full : ContinuousOn F (Icc (0 : ℝ) s') := by
    have h := intervalIntegral.continuousOn_primitive_interval' hZ_full left_mem_uIcc
    rwa [uIcc_of_le hs'0] at h
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) t0) :=
    hF_cont_full.mono (Icc_subset_Icc le_rfl ht0_le)
  have hF_int : IntervalIntegrable F volume (0 : ℝ) t0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht0.1]
    exact hF_cont
  have hF_mono : ∀ a ∈ Icc (0 : ℝ) s', ∀ b ∈ Icc (0 : ℝ) s', a ≤ b → F a ≤ F b := by
    intro a ha b hb hab
    have hsub : uIcc a b ⊆ uIcc (0 : ℝ) s' :=
      uIcc_subset_uIcc (by rw [uIcc_of_le hs'0]; exact ha)
        (by rw [uIcc_of_le hs'0]; exact hb)
    have hZ_ab : IntervalIntegrable Z volume a b := hZ_full.mono_set hsub
    have h0a : IntervalIntegrable Z volume (0 : ℝ) a :=
      hZ_full.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs'0]; exact ha))
    have hnonneg : 0 ≤ ∫ v in a..b, Z v :=
      intervalIntegral.integral_nonneg hab fun v hv =>
        hZ_nn v ⟨le_trans ha.1 hv.1, le_trans hv.2 hb.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hZ_ab
    have hFeq : F b = F a + ∫ v in a..b, Z v := by
      change (∫ v in (0 : ℝ)..b, Z v) =
        (∫ v in (0 : ℝ)..a, Z v) + ∫ v in a..b, Z v
      rw [← hadd]
    linarith
  have hF_nn : ∀ u ∈ Icc (0 : ℝ) t0, 0 ≤ F u := by
    intro u hu
    have h := hF_mono 0 ⟨le_rfl, hs'0⟩ u ⟨hu.1, hu.2.trans ht0_le⟩ hu.1
    simpa [F] using h
  -- bound `Z` on `[0,t0]` in terms of `F`
  have hZ_inner : ∀ u ∈ Icc (0 : ℝ) t0,
      Z u ≤ A u + (L0 * t0) * F u := by
    intro u hu
    have hz := hZ_bound u ⟨hu.1, hu.2.trans ht0_le⟩
    have hF_int_u : IntervalIntegrable F volume (0 : ℝ) u := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu.1]
      exact hF_cont.mono (Icc_subset_Icc le_rfl hu.2)
    have hF_le : ∀ v ∈ Icc (0 : ℝ) u, F v ≤ F u := fun v hv =>
      hF_mono v ⟨hv.1, le_trans hv.2 (le_trans hu.2 ht0_le)⟩ u
        ⟨hu.1, hu.2.trans ht0_le⟩ hv.2
    have hH_le : (∫ v in (0 : ℝ)..u, F v) ≤ t0 * F u := by
      have h1 : (∫ v in (0 : ℝ)..u, F v) ≤ ∫ v in (0 : ℝ)..u, F u :=
        intervalIntegral.integral_mono_on hu.1 hF_int_u intervalIntegrable_const hF_le
      have h2 : (∫ v in (0 : ℝ)..u, F u) = u * F u := by
        rw [intervalIntegral.integral_const]
        simp
      have h3 : u * F u ≤ t0 * F u :=
        mul_le_mul_of_nonneg_right hu.2 (hF_nn u hu)
      linarith
    have hscaled : L0 * (∫ v in (0 : ℝ)..u, F v) ≤ L0 * (t0 * F u) :=
      mul_le_mul_of_nonneg_left hH_le hL0
    nlinarith [hz, hscaled]
  -- Gronwall for `F` with weight `L0 * t0`
  have hF_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) t0, F t ≤ M := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hZ_cont.mono (Icc_subset_Icc le_rfl ht0_le))
    have hB_nn : 0 ≤ B := by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) t0 := ⟨le_rfl, ht0.1⟩
      have h := hB 0 h0
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn 0 ⟨le_rfl, hs'0⟩)] at h
      exact le_trans (hZ_nn 0 ⟨le_rfl, hs'0⟩) h
    refine ⟨t0 * B, mul_nonneg ht0.1 hB_nn, ?_⟩
    intro t ht
    have hZ_t : IntervalIntegrable Z volume (0 : ℝ) t :=
      hZ_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs'0]; exact ⟨le_rfl, hs'0⟩)
        (by rw [uIcc_of_le hs'0]; exact ⟨ht.1, le_trans ht.2 ht0_le⟩))
    have hmono : (∫ v in (0 : ℝ)..t, Z v) ≤ ∫ v in (0 : ℝ)..t, B := by
      refine intervalIntegral.integral_mono_on ht.1 hZ_t intervalIntegrable_const ?_
      intro v hv
      have h := hB v ⟨hv.1, le_trans hv.2 ht.2⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (hZ_nn v ⟨hv.1, le_trans hv.2 (le_trans ht.2 ht0_le)⟩)] at h
    have hconst : (∫ v in (0 : ℝ)..t, B) = t * B := by
      rw [intervalIntegral.integral_const]
      simp
    have : t * B ≤ t0 * B := mul_le_mul_of_nonneg_right ht.2 hB_nn
    change F t ≤ t0 * B
    calc
      F t = ∫ v in (0 : ℝ)..t, Z v := rfl
      _ ≤ ∫ v in (0 : ℝ)..t, B := hmono
      _ = t * B := hconst
      _ ≤ t0 * B := this
  have hF_gron : ∀ t ∈ Icc (0 : ℝ) t0,
      F t ≤ A t0 + ∫ s in (0 : ℝ)..t, (L0 * t0) * F s := by
    intro t ht
    have hZ_t : IntervalIntegrable Z volume (0 : ℝ) t :=
      hZ_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs'0]; exact ⟨le_rfl, hs'0⟩)
        (by rw [uIcc_of_le hs'0]; exact ⟨ht.1, le_trans ht.2 ht0_le⟩))
    have hA_t : IntervalIntegrable A volume (0 : ℝ) t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hA_cont.mono (Icc_subset_Icc le_rfl (le_trans ht.2 ht0_le))
    have hF_t : IntervalIntegrable F volume (0 : ℝ) t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hF_cont.mono (Icc_subset_Icc le_rfl ht.2)
    have hscale_int : IntervalIntegrable (fun s => (L0 * t0) * F s) volume (0 : ℝ) t :=
      hF_t.const_mul (L0 * t0)
    have hmono : (∫ u in (0 : ℝ)..t, Z u) ≤
        ∫ u in (0 : ℝ)..t, (A u + (L0 * t0) * F u) := by
      refine intervalIntegral.integral_mono_on ht.1 hZ_t (hA_t.add hscale_int) ?_
      intro u hu
      exact hZ_inner u ⟨hu.1, le_trans hu.2 ht.2⟩
    have hsplit : (∫ u in (0 : ℝ)..t, (A u + (L0 * t0) * F u)) =
        (∫ u in (0 : ℝ)..t, A u) + (L0 * t0) * ∫ u in (0 : ℝ)..t, F u := by
      rw [intervalIntegral.integral_add hA_t hscale_int, intervalIntegral.integral_const_mul]
    have hA_le : (∫ u in (0 : ℝ)..t, A u) ≤ A t0 := by
      have h1 : (∫ u in (0 : ℝ)..t, A u) ≤ ∫ u in (0 : ℝ)..t, A t0 := by
        refine intervalIntegral.integral_mono_on ht.1 hA_t intervalIntegrable_const ?_
        intro u hu
        exact hA_mono u ⟨hu.1, le_trans hu.2 (le_trans ht.2 ht0_le)⟩ t0 ht0
          (le_trans hu.2 ht.2)
      have h2 : (∫ u in (0 : ℝ)..t, A t0) = t * A t0 := by
        rw [intervalIntegral.integral_const]
        simp
      have hA0 := hA_nn t0 ht0
      have ht1 : t ≤ 1 := le_trans ht.2 (le_trans ht0_le hs'1)
      have h3 : t * A t0 ≤ A t0 := by nlinarith [ht.1, ht1, hA0]
      linarith
    calc
      F t = ∫ u in (0 : ℝ)..t, Z u := rfl
      _ ≤ ∫ u in (0 : ℝ)..t, (A u + (L0 * t0) * F u) := hmono
      _ = (∫ u in (0 : ℝ)..t, A u) + (L0 * t0) * ∫ u in (0 : ℝ)..t, F u := hsplit
      _ ≤ A t0 + ∫ s in (0 : ℝ)..t, (L0 * t0) * F s := by
          rw [intervalIntegral.integral_const_mul]
          linarith
  have hG := integral_gronwall ht0.1 (hA_nn t0 ht0)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => L0 * t0) volume (0 : ℝ) t0)
    (fun s _ => mul_nonneg hL0 ht0.1)
    hF_bdd (hF_int.const_mul (L0 * t0)) hF_gron
  have hFt0 := hG t0 ⟨ht0.1, le_rfl⟩
  have hExp_le : Real.exp (∫ s in (0 : ℝ)..t0, (L0 * t0)) ≤ Real.exp L0 := by
    apply Real.exp_le_exp.mpr
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    have ht01 : t0 ≤ 1 := le_trans ht0.2 hs'1
    have hsq : t0 * t0 ≤ 1 := by nlinarith [ht0.1, ht01]
    nlinarith [hsq, hL0]
  have hFt0_le : F t0 ≤ A t0 * Real.exp L0 :=
    le_trans hFt0 (mul_le_mul_of_nonneg_left hExp_le (hA_nn t0 ht0))
  have hF_int_t0 : IntervalIntegrable F volume (0 : ℝ) t0 := hF_int
  have hF_le : ∀ v ∈ Icc (0 : ℝ) t0, F v ≤ F t0 := fun v hv =>
    hF_mono v ⟨hv.1, le_trans hv.2 ht0_le⟩ t0 ht0 hv.2
  have hH_le : (∫ v in (0 : ℝ)..t0, F v) ≤ t0 * F t0 := by
    have h1 : (∫ v in (0 : ℝ)..t0, F v) ≤ ∫ v in (0 : ℝ)..t0, F t0 :=
      intervalIntegral.integral_mono_on ht0.1 hF_int_t0 intervalIntegrable_const hF_le
    have h2 : (∫ v in (0 : ℝ)..t0, F t0) = t0 * F t0 := by
      rw [intervalIntegral.integral_const]
      simp
    linarith
  have hZt0 := hZ_bound t0 ht0
  have hA0 := hA_nn t0 ht0
  have hExp0 : 0 ≤ Real.exp L0 := (Real.exp_pos L0).le
  have hcoef : 0 ≤ L0 * Real.exp L0 := by positivity
  have hprod : t0 * A t0 ≤ A t0 := by nlinarith [ht0.1, ht0.2, hs'1, hA0]
  have hstep : L0 * (t0 * (A t0 * Real.exp L0)) ≤ (L0 * Real.exp L0) * A t0 := by
    have hEq : L0 * (t0 * (A t0 * Real.exp L0)) = (L0 * Real.exp L0) * (t0 * A t0) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hprod hcoef
  calc
    Z t0 ≤ A t0 + L0 * (∫ v in (0 : ℝ)..t0, F v) := hZt0
    _ ≤ A t0 + L0 * (t0 * F t0) := by linarith [mul_le_mul_of_nonneg_left hH_le hL0]
    _ ≤ A t0 + L0 * (t0 * (A t0 * Real.exp L0)) := by
        have h := mul_le_mul_of_nonneg_left hFt0_le (mul_nonneg hL0 ht0.1)
        have h' : L0 * (t0 * F t0) ≤ L0 * (t0 * (A t0 * Real.exp L0)) := by
          refine mul_le_mul_of_nonneg_left ?_ hL0
          exact mul_le_mul_of_nonneg_left hFt0_le ht0.1
        linarith
    _ ≤ (1 + L0 * Real.exp L0) * A t0 := by linarith [hstep]


/-! ### From a short-interval remainder bound to the global remainder bound -/

section Bootstrap

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}

lemma bulkRho_nonneg {N : ℕ} {γ t : ℝ} (hN : 0 < N) : 0 ≤ bulkRho N γ t := by
  unfold bulkRho
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.exp_pos _).le

lemma bulkRho_le_of_le {N : ℕ} {γ t T : ℝ} (hN : 1 < N) (htT : t ≤ T) :
    bulkRho N γ t ≤ bulkRho N γ T := by
  unfold bulkRho
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN)
  have hA : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := (Real.rpow_pos_of_pos hNpos _).le
  refine mul_le_mul_of_nonneg_left ?_ hA
  refine Real.exp_le_exp.mpr ?_
  exact div_le_div_of_nonneg_right htT (probeH_pos hN).le

lemma continuous_bulkRho (N : ℕ) (γ : ℝ) :
    Continuous (fun t : ℝ => bulkRho N γ t) := by
  unfold bulkRho
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_id.div_const (probeH N)))

lemma integral_exp_div {h t : ℝ} (hh : 0 < h) :
    ∫ u in (0 : ℝ)..t, Real.exp (u / h) = h * (Real.exp (t / h) - 1) := by
  have hc : (1 / h) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := Real.exp) (a := (0 : ℝ)) (b := t) (c := 1 / h) hc
  have h' : (∫ x in (0 : ℝ)..t, Real.exp ((1 / h) * x)) =
      (1 / h)⁻¹ * ∫ x in (1 / h) * (0 : ℝ)..(1 / h) * t, Real.exp x := by
    simpa using hcomp
  have h1 : (∫ x in (0 : ℝ)..t, Real.exp ((1 / h) * x)) =
      ∫ x in (0 : ℝ)..t, Real.exp (x / h) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1
    ring
  rw [h1] at h'
  rw [h']
  have h2 : (1 / h) * (0 : ℝ) = 0 := by ring
  have h3 : (1 / h) * t = t / h := by ring
  rw [h2, h3, integral_exp]
  simp [Real.exp_zero]

lemma integral_bulkRho_le {N : ℕ} {γ : ℝ} (hN : 1 < N) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, bulkRho N γ u ≤ probeH N * bulkRho N γ t := by
  set h : ℝ := probeH N with hhdef
  set A : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) with hAdef
  have hh : 0 < h := by rw [hhdef]; exact probeH_pos hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN)
  have hA : 0 ≤ A := by rw [hAdef]; exact (Real.rpow_pos_of_pos hNpos _).le
  have hEq : (fun u : ℝ => bulkRho N γ u) = fun u => A * Real.exp (u / h) := by
    funext u
    rw [hAdef, hhdef]
    rfl
  rw [hEq, intervalIntegral.integral_const_mul, integral_exp_div hh]
  have h1 : A * (h * (Real.exp (t / h) - 1)) ≤ A * (h * Real.exp (t / h)) := by
    refine mul_le_mul_of_nonneg_left ?_ hA
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    linarith [Real.exp_pos (t / h)]
  have h2 : A * (h * Real.exp (t / h)) = h * bulkRho N γ t := by
    rw [hhdef, hAdef]
    unfold bulkRho
    ring
  linarith

/-- The conclusion of Step 3: on every interval `[a, b] ⊆ [0, s]` of length at most `h`,
the remainder increases by at most `C₂ L √h ρ(b)`. -/
def bulkLocalRemainderBound (B : VlasovBackground) {N : ℕ} (P : GroupSystem N)
    (s β A₀ γ C₂ : ℝ) : Prop :=
  ∀ (i : Fin N) (A : Finset (Fin N)),
    IsBulkAdmissible (bulkStrongGraph P B.T A₀ β) (bulkK0 β) i A →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ probeH N →
        ‖bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a‖ ≤
          C₂ * (probeLog N * Real.sqrt (probeH N)) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N)

/-- **Step 4 (bootstrap).**  A short-interval bound on the remainder implies the global
remainder bound `(eq:remainder)` with constant `C₂ / (1 - e⁻¹)`. -/
theorem bulkRemainderBound_of_local (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C₂ : ℝ} (hN : 1 < N) (hC₂ : 0 ≤ C₂)
    (hloc : bulkLocalRemainderBound B P s β A₀ γ C₂) :
    ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible (bulkStrongGraph P B.T A₀ β) (bulkK0 β) i A →
        ∀ t : ℝ, 0 ≤ t → t ≤ s →
          ‖bulkRemainderIntegral B P i A t‖ ≤
            (C₂ / (1 - Real.exp (-1))) * (probeLog N * Real.sqrt (probeH N)) *
              bulkRho N γ t := by
  intro i A hA t ht hts
  have hh : 0 < probeH N := probeH_pos hN
  have hL : 0 < probeLog N := probeLog_pos hN
  have hsqrt : 0 < Real.sqrt (probeH N) := Real.sqrt_pos.mpr hh
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN)
  have hA0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) :=
    (Real.rpow_pos_of_pos hNpos _).le
  have hC : 0 ≤ C₂ * (probeLog N * Real.sqrt (probeH N)) := by positivity
  have hlocal' : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s → b - a ≤ probeH N →
      |‖bulkRemainderIntegral B P i A b‖ - ‖bulkRemainderIntegral B P i A a‖| ≤
        (C₂ * (probeLog N * Real.sqrt (probeH N))) *
          (((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N)) := by
    intro a b ha hab hbs hlen
    have hloc' := hloc i A hA a b ha hab hbs hlen
    calc
      |‖bulkRemainderIntegral B P i A b‖ - ‖bulkRemainderIntegral B P i A a‖|
          ≤ ‖bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a‖ :=
            abs_norm_sub_norm_le _ _
      _ ≤ C₂ * (probeLog N * Real.sqrt (probeH N)) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N) := hloc'
      _ = (C₂ * (probeLog N * Real.sqrt (probeH N))) *
            (((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N)) := by ring
  -- apply the abstract geometric bootstrap to `t ↦ ‖R(t)‖`
  have hmain := geometric_bootstrap (h := probeH N)
    (A := (N : ℝ) ^ (-(1 / 2 : ℝ) + γ))
    (C := C₂ * (probeLog N * Real.sqrt (probeH N))) hh hA0 hC
    (f := fun t => ‖bulkRemainderIntegral B P i A t‖)
    (by simp [bulkRemainderIntegral]) hlocal'
  calc
    ‖bulkRemainderIntegral B P i A t‖
        = |‖bulkRemainderIntegral B P i A t‖| :=
            (abs_of_nonneg (norm_nonneg _)).symm
    _ ≤ (C₂ * (probeLog N * Real.sqrt (probeH N))) *
          (((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (t / probeH N)) *
          (1 - Real.exp (-1))⁻¹ := hmain t ht hts
    _ = (C₂ / (1 - Real.exp (-1))) * (probeLog N * Real.sqrt (probeH N)) *
            bulkRho N γ t := by
          unfold bulkRho
          field_simp [show (1 - Real.exp (-1)) ≠ 0 by
            have h := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
            linarith]

lemma bulkRemainderIntegral_zero (B : VlasovBackground) {N : ℕ}
    (P : GroupSystem N) (i : Fin N) (A : Finset (Fin N)) :
    bulkRemainderIntegral B P i A 0 = 0 := by
  simp [bulkRemainderIntegral]

lemma continuousOn_bulkRemainderIntegral (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) (A : Finset (Fin N)) :
    ContinuousOn (fun t => bulkRemainderIntegral B P i A t) (Icc (0 : ℝ) s) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_bulkRemainderIntegrand hP i A) left_mem_uIcc
  rwa [uIcc_of_le (isPhysical_facts hP).1] at h

lemma bulkRemainderIntegral_sub_eq (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) (A : Finset (Fin N)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s) :
    bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a =
      ∫ t in a..b, bulkRemainderIntegrand B P i A t := by
  have hs0 : 0 ≤ s := (isPhysical_facts hP).1
  have hi := intervalIntegrable_bulkRemainderIntegrand hP i A
  have hsub0 : uIcc (0 : ℝ) a ⊆ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le hs0]
      exact ⟨ha, le_trans hab hb⟩)
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc (by
      rw [uIcc_of_le hs0]
      exact ⟨ha, le_trans hab hb⟩)
      (by
        rw [uIcc_of_le hs0]
        exact ⟨le_trans ha hab, hb⟩)
  have h0a : IntervalIntegrable (bulkRemainderIntegrand B P i A) volume (0 : ℝ) a :=
    hi.mono_set hsub0
  have hab' : IntervalIntegrable (bulkRemainderIntegrand B P i A) volume a b :=
    hi.mono_set hsub
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab'
  unfold bulkRemainderIntegral
  rw [← hadd]
  abel

lemma norm_bulkRemainderIntegral_le_integral_norm (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) (A : Finset (Fin N)) {t : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) :
    ‖bulkRemainderIntegral B P i A t‖ ≤
      ∫ u in (0 : ℝ)..t, ‖bulkRemainderIntegrand B P i A u‖ := by
  unfold bulkRemainderIntegral
  exact intervalIntegral.norm_integral_le_integral_norm ht0

/-! ### The exact-system velocity equation in terms of the pair forces -/

lemma physical_v_sub_eq (hP : IsPhysicalSystem B S ω s P) (i : Fin N) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) s) (hb : b ∈ Icc (0 : ℝ) s) :
    P.v i b - P.v i a =
      ∫ t in a..b, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≠ i),
        bulkPairForce P i j t := by
  rcases hP with ⟨hs0, hsT, ht0, ht1, hPN, hL0, hcls, hF, hB, hg, huv, hx0, hv0⟩
  have hpart : P.partners i = Finset.univ.filter (fun j : Fin N => j ≠ i) := by
    ext j
    simp [GroupSystem.partners, GroupSystem.sim, hcls, eq_comm]
  have ha' : a ∈ Icc P.t₀ P.t₁ := by rw [ht0, ht1]; exact ha
  have hb' : b ∈ Icc P.t₀ P.t₁ := by rw [ht0, ht1]; exact hb
  calc
    P.v i b - P.v i a = P.u i b - P.u i a := by rw [huv]
    _ = ∫ t in a..b, (P.N⁻¹ • ∑ j ∈ P.partners i,
          coulombK (P.x i t - P.x j t) + P.F i t + P.B i t) :=
        P.hu_int i a ha' b hb'
    _ = ∫ t in a..b, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≠ i),
          bulkPairForce P i j t := by
        refine intervalIntegral.integral_congr fun t _ht => ?_
        rw [hF i t, hB i t, add_zero, add_zero, hpart]
        simp only [bulkPairForce]
        rw [Finset.smul_sum]

/-! ### Monotonicity of the pair weights in the time horizon -/

lemma GroupSystem.qScale_continuousOn {k : ℕ} (S : GroupSystem k) {i j : Fin k}
    (hsim : S.sim i j) : ContinuousOn (S.qScale i j) S.J := by
  unfold GroupSystem.qScale GroupSystem.vRel
  refine continuousOn_const.inf ?_
  have hr_cont : ContinuousOn (S.r i j) S.J := ((S.hx_cont i).sub (S.hx_cont j)).norm
  have hv_cont : ContinuousOn (fun t => ‖S.v i t - S.v j t‖) S.J :=
    ((S.hv_cont i).sub (S.hv_cont j)).norm
  have hsqrt_cont : ContinuousOn (fun t => (Real.sqrt (S.N * S.r i j t))⁻¹) S.J := by
    refine ((continuousOn_const.mul hr_cont).sqrt).inv₀ fun t ht => ?_
    exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos S.hN (S.hsep i j hsim.1 hsim.2 t ht)))
  exact (hr_cont.add hv_cont).add hsqrt_cont

lemma GroupSystem.continuousOn_W_integrand {k : ℕ} (S : GroupSystem k)
    {i j : Fin k} (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) S.t₁, 0 < S.r i j t) :
    ContinuousOn (fun t : ℝ =>
      (1 + |Real.log (S.qScale i j t)|) ^ 2 /
        (S.r i j t ^ 3 * S.qScale i j t)) (Icc (0 : ℝ) S.t₁) := by
  have hr_cont : ContinuousOn (S.r i j) (Icc (0 : ℝ) S.t₁) := by
    have h := ((S.hx_cont i).sub (S.hx_cont j)).norm
    have h' : ContinuousOn (fun x => ‖S.x i x - S.x j x‖) S.J := h
    rw [GroupSystem.J, h0] at h'
    change ContinuousOn (fun x => ‖S.x i x - S.x j x‖) (Icc (0 : ℝ) S.t₁)
    exact h'
  have hq_cont : ContinuousOn (S.qScale i j) (Icc (0 : ℝ) S.t₁) := by
    have h := S.qScale_continuousOn hsim
    rwa [GroupSystem.J, h0] at h
  refine ContinuousOn.div ?_ ((hr_cont.pow 3).mul hq_cont) ?_
  · refine (continuousOn_const.add ((hq_cont.log fun t ht => ?_).abs)).pow 2
    have htJ : t ∈ S.J := by rw [GroupSystem.J, h0]; exact ht
    exact ne_of_gt (S.qScale_pos_of_r_pos (S.hsep i j hsim.1 hsim.2 t htJ))
  · intro t ht
    have hrt : 0 < S.r i j t := hsep t ht
    have hqt : 0 < S.qScale i j t := S.qScale_pos_of_r_pos hrt
    exact ne_of_gt (mul_pos (pow_pos hrt 3) hqt)

lemma GroupSystem.D_int_le_W_int_Icc {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) S.t₁, 0 < S.r i j t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S.t₁) :
    S.D_int i j (Icc a b) ≤ S.W_int i j (Icc a b) := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) S.t₁ :=
    Icc_subset_Icc ha hb
  have hD_cont : ContinuousOn (fun t : ℝ => (S.r i j t ^ 3)⁻¹) (Icc a b) := by
    have hr : ContinuousOn (S.r i j) (Icc a b) := by
      have h := ((S.hx_cont i).sub (S.hx_cont j)).norm
      have h' : ContinuousOn (fun x => ‖S.x i x - S.x j x‖) S.J := h
      rw [GroupSystem.J, h0] at h'
      exact h'.mono hsub
    refine (hr.pow 3).inv₀ fun t ht => pow_ne_zero 3 (ne_of_gt (hsep t (hsub ht)))
  have hW_cont : ContinuousOn (fun t : ℝ =>
      (1 + |Real.log (S.qScale i j t)|) ^ 2 /
        (S.r i j t ^ 3 * S.qScale i j t)) (Icc a b) :=
    (S.continuousOn_W_integrand h0 hsim hsep).mono hsub
  have hD_int : IntegrableOn (fun t : ℝ => (S.r i j t ^ 3)⁻¹) (Icc a b) volume :=
    hD_cont.integrableOn_Icc
  have hW_int : IntegrableOn (fun t : ℝ =>
      (1 + |Real.log (S.qScale i j t)|) ^ 2 /
        (S.r i j t ^ 3 * S.qScale i j t)) (Icc a b) volume :=
    hW_cont.integrableOn_Icc
  have hpoint : ∀ t ∈ Icc a b,
      (S.r i j t ^ 3)⁻¹ ≤
        (1 + |Real.log (S.qScale i j t)|) ^ 2 /
          (S.r i j t ^ 3 * S.qScale i j t) := by
    intro t ht
    have hrt : 0 < S.r i j t := hsep t (hsub ht)
    have hqt : 0 < S.qScale i j t := S.qScale_pos_of_r_pos hrt
    have hqle : S.qScale i j t ≤ 1 := by
      unfold GroupSystem.qScale
      exact min_le_left _ _
    have hinv : 1 ≤ (S.qScale i j t)⁻¹ := (one_le_inv₀ hqt).mpr hqle
    have hnum : 1 ≤ (1 + |Real.log (S.qScale i j t)|) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + |Real.log (S.qScale i j t)| := by
        have := abs_nonneg (Real.log (S.qScale i j t))
        linarith
      nlinarith [sq_nonneg (1 + |Real.log (S.qScale i j t)|)]
    have hprod : 1 ≤ (1 + |Real.log (S.qScale i j t)|) ^ 2 * (S.qScale i j t)⁻¹ :=
      one_le_mul_of_one_le_of_one_le hnum hinv
    have hprod' : (S.r i j t ^ 3)⁻¹ ≤
        (S.r i j t ^ 3)⁻¹ * ((1 + |Real.log (S.qScale i j t)|) ^ 2 *
          (S.qScale i j t)⁻¹) := by
      have hpos : 0 ≤ (S.r i j t ^ 3)⁻¹ := by positivity
      nlinarith
    calc
      (S.r i j t ^ 3)⁻¹
          ≤ (S.r i j t ^ 3)⁻¹ * ((1 + |Real.log (S.qScale i j t)|) ^ 2 *
              (S.qScale i j t)⁻¹) := hprod'
      _ = (1 + |Real.log (S.qScale i j t)|) ^ 2 /
            (S.r i j t ^ 3 * S.qScale i j t) := by field_simp
  have hmono := setIntegral_mono_on hD_int hW_int measurableSet_Icc hpoint
  unfold GroupSystem.D_int GroupSystem.W_int
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr S.hN.le)

lemma GroupSystem.W_int_le_log_totalWeight_Icc {k : ℕ} (S : GroupSystem k)
    (i j : Fin k) (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) S.t₁, 0 < S.r i j t)
    {T A₀ : ℝ} (hT : 0 < T) (hN3 : 3 ≤ S.N) (hA₀ : 0 < A₀)
    (hsT : S.t₁ ≤ T) :
    S.W_int i j (Icc (0 : ℝ) S.t₁) ≤
      A₀ * Real.log S.N * S.totalWeight i j T A₀ := by
  have hL_pos : 0 < Real.log S.N := log_pos_of_three_le hN3
  have h0le : 0 ≤ S.t₁ := by
    rw [← h0]
    exact S.ht
  have hf_cont := S.continuousOn_W_integrand h0 hsim hsep
  have hsum_W : S.W_int i j (Icc (0 : ℝ) S.t₁) =
      ∑ l ∈ Finset.Icc 1 (blockCount S.N),
        S.W_int i j (blockTrunc T S.N S.t₁ l) := by
    unfold GroupSystem.W_int
    rw [setIntegral_Icc_eq_sum_blockTrunc hT hN3 h0le hsT hf_cont, Finset.mul_sum]
  rw [hsum_W]
  unfold GroupSystem.totalWeight
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl0 : l ≠ 0 := by
    have := (Finset.mem_Icc.mp hl).1
    omega
  unfold GroupSystem.blockWeight
  rw [if_neg hl0, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (mul_pos hA₀ hL_pos)), one_mul]
  have hℓ_pos : 0 < blockLen T S.N := blockLen_pos hT hN3
  have hI_nn : 0 ≤ (blockLen T S.N)⁻¹ *
      S.I_int i j (blockTrunc T S.N S.t₁ l) :=
    mul_nonneg (inv_nonneg.mpr hℓ_pos.le) (S.I_int_nonneg i j _)
  have hW_nn : 0 ≤ S.W_int i j (blockTrunc T S.N S.t₁ l) :=
    S.W_int_nonneg hsep (blockTrunc_measurableSet _ _ _ _) (blockTrunc_subset_Icc _ _ _ _)
  have hinit_nn : 0 ≤ (if l = 1 then
      (S.N * S.r i j 0 ^ 2 * S.qScale i j 0 ^ 2)⁻¹ else 0) := by
    split_ifs
    · have hr0 : 0 < S.r i j 0 := hsep 0 ⟨le_rfl, h0le⟩
      have hq0 : 0 < S.qScale i j 0 := S.qScale_pos_of_r_pos hr0
      positivity
    · exact le_rfl
  linarith

lemma GroupSystem.W_int_mono_Icc {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) S.t₁, 0 < S.r i j t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ S.t₁) :
    S.W_int i j (Icc a b) ≤ S.W_int i j (Icc (0 : ℝ) S.t₁) := by
  let f : ℝ → ℝ := fun t =>
    (1 + |Real.log (S.qScale i j t)|) ^ 2 / (S.r i j t ^ 3 * S.qScale i j t)
  have h0le : 0 ≤ S.t₁ := by
    rw [← h0]
    exact S.ht
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) S.t₁) :=
    S.continuousOn_W_integrand h0 hsim hsep
  have hint : IntegrableOn f (Icc (0 : ℝ) S.t₁) volume := hf_cont.integrableOn_Icc
  have hsub : Icc a b ⊆ Icc (0 : ℝ) S.t₁ := by
    intro t ht
    exact ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) S.t₁)] f := by
    refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro t ht
    have hrt : 0 < S.r i j t := hsep t ht
    have hqt : 0 < S.qScale i j t := S.qScale_pos_of_r_pos hrt
    dsimp [f]
    positivity
  have hmono := setIntegral_mono_set hint hnonneg hsub.eventuallySubset
  unfold GroupSystem.W_int
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr S.hN.le)

lemma bulk_D_int_le_bulkWeight (hP : IsPhysicalSystem B S ω s P)
    (hN3 : 3 ≤ N) {A₀ : ℝ} (hA₀ : 0 < A₀) (i j : Fin N) (hij : i ≠ j)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s) :
    P.D_int i j (Icc a b) ≤
      A₀ * probeLog N * bulkWeight P B.T A₀ i j := by
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht0P, ht1P, hPN, hcls⟩
  have hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t := by
    intro t ht
    have htJ : t ∈ P.J := by
      simpa [GroupSystem.J, ht0P, ht1P] using ht
    exact P.hsep i j (by simp [hcls]) hij t htJ
  have hsim : P.sim i j := ⟨by simp [hcls], hij⟩
  have hb' : b ≤ P.t₁ := by simpa [ht1P] using hb
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN3P : 3 ≤ P.N := by simpa [hPN] using hN3r
  have h1 := P.D_int_le_W_int_Icc i j ht0P hsim hsep ha hab hb'
  have h2 := P.W_int_mono_Icc i j ht0P hsim hsep ha hb'
  have h3 := P.W_int_le_log_totalWeight_Icc i j (T := B.T) ht0P hsim hsep
    B.hT hN3P hA₀ (by simpa [ht1P] using hsT)
  have h4 : P.W_int i j (Icc (0 : ℝ) P.t₁) ≤
      A₀ * Real.log P.N * bulkWeight P B.T A₀ i j := by
    simpa [bulkWeight] using h3
  have h5 : A₀ * Real.log P.N * bulkWeight P B.T A₀ i j =
      A₀ * probeLog N * bulkWeight P B.T A₀ i j := by
    rw [hPN, probeLog]
  exact le_trans h1 (le_trans h2 (h5 ▸ h4))

lemma GroupSystem.I_int_blockTrunc_le {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    (h0 : S.t₀ = 0) (hsep : ∀ t ∈ Icc (0 : ℝ) S.t₁, 0 < S.r i j t)
    (T : ℝ) {s : ℝ} (hs : s ≤ S.t₁) (l : ℕ) :
    S.I_int i j (blockTrunc T S.N s l) ≤
      S.I_int i j (blockTrunc T S.N S.t₁ l) := by
  unfold GroupSystem.I_int
  have hsub : blockTrunc T S.N s l ⊆ blockTrunc T S.N S.t₁ l := by
    intro t ht
    rcases ht with ⟨ht1, ht2⟩
    exact ⟨ht1, ht2.1, le_trans ht2.2 hs⟩
  have hr_cont : ContinuousOn (S.r i j) (Icc (0 : ℝ) S.t₁) := by
    have h := ((S.hx_cont i).sub (S.hx_cont j)).norm
    have h' : ContinuousOn (fun x => ‖S.x i x - S.x j x‖) (Icc (0 : ℝ) S.t₁) := by
      simpa [GroupSystem.J, h0] using h
    change ContinuousOn (fun x => ‖S.x i x - S.x j x‖) (Icc (0 : ℝ) S.t₁)
    exact h'
  have hf_cont : ContinuousOn (fun t => (S.r i j t ^ 2)⁻¹) (Icc (0 : ℝ) S.t₁) :=
    (hr_cont.pow 2).inv₀ fun t ht => pow_ne_zero 2 (ne_of_gt (hsep t ht))
  have hfi : IntegrableOn (fun t => (S.r i j t ^ 2)⁻¹)
      (blockTrunc T S.N S.t₁ l) volume :=
    (hf_cont.integrableOn_Icc).mono_set (blockTrunc_subset_Icc _ _ _ _)
  have hf_nn : 0 ≤ᵐ[volume.restrict (blockTrunc T S.N S.t₁ l)]
      (fun t => (S.r i j t ^ 2)⁻¹) := by
    refine ae_restrict_of_forall_mem (blockTrunc_measurableSet _ _ _ _) ?_
    intro t _
    exact inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2)
  have hst : blockTrunc T S.N s l ≤ᵐ[volume] blockTrunc T S.N S.t₁ l :=
    Filter.Eventually.of_forall (fun x hx => hsub hx)
  have hI := setIntegral_mono_set hfi hf_nn hst
  exact mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr S.hN.le)

lemma GroupSystem.I_int_Icc_le_J {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    (h0 : S.t₀ = 0) (hsep : ∀ t ∈ Icc (0 : ℝ) S.t₁, 0 < S.r i j t)
    {t : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ S.t₁) :
    S.I_int i j (Icc (0 : ℝ) t) ≤ S.I_int i j S.J := by
  unfold GroupSystem.I_int
  rw [GroupSystem.J, h0]
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) S.t₁ := Icc_subset_Icc le_rfl hts
  have hr_cont : ContinuousOn (S.r i j) (Icc (0 : ℝ) S.t₁) := by
    have h := ((S.hx_cont i).sub (S.hx_cont j)).norm
    have h' : ContinuousOn (fun x => ‖S.x i x - S.x j x‖) (Icc (0 : ℝ) S.t₁) := by
      simpa [GroupSystem.J, h0] using h
    change ContinuousOn (fun x => ‖S.x i x - S.x j x‖) (Icc (0 : ℝ) S.t₁)
    exact h'
  have hf_cont : ContinuousOn (fun t => (S.r i j t ^ 2)⁻¹) (Icc (0 : ℝ) S.t₁) :=
    (hr_cont.pow 2).inv₀ fun t ht => pow_ne_zero 2 (ne_of_gt (hsep t ht))
  have hfi : IntegrableOn (fun t => (S.r i j t ^ 2)⁻¹) (Icc (0 : ℝ) S.t₁) volume :=
    hf_cont.integrableOn_Icc
  have hf_nn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) S.t₁)]
      (fun t => (S.r i j t ^ 2)⁻¹) := by
    refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro t _
    exact inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2)
  have hst : Icc (0 : ℝ) t ≤ᵐ[volume] Icc (0 : ℝ) S.t₁ :=
    Filter.Eventually.of_forall (fun x hx => hsub hx)
  have hI := setIntegral_mono_set hfi hf_nn hst
  exact mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr S.hN.le)

lemma GroupSystem.I_int_mono_of_subset {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    {J₁ J₂ : Set ℝ} (hsub : J₁ ⊆ J₂)
    (hint : IntegrableOn (fun t : ℝ => (S.r i j t ^ 2)⁻¹) J₂ volume) :
    S.I_int i j J₁ ≤ S.I_int i j J₂ := by
  unfold GroupSystem.I_int
  have hnn : 0 ≤ᵐ[volume.restrict J₂] (fun t : ℝ => (S.r i j t ^ 2)⁻¹) :=
    Filter.Eventually.of_forall fun t =>
      inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2)
  have hmono := setIntegral_mono_set hint hnn hsub.eventuallySubset
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr S.hN.le)

lemma GroupSystem.W_int_blockTrunc_le {k : ℕ} (S : GroupSystem k) (i j : Fin k)
    (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) S.t₁, 0 < S.r i j t)
    (T : ℝ) {s : ℝ} (hs : s ≤ S.t₁) (l : ℕ) :
    S.W_int i j (blockTrunc T S.N s l) ≤
      S.W_int i j (blockTrunc T S.N S.t₁ l) := by
  unfold GroupSystem.W_int
  have hsub : blockTrunc T S.N s l ⊆ blockTrunc T S.N S.t₁ l := by
    intro t ht
    rcases ht with ⟨ht1, ht2⟩
    exact ⟨ht1, ht2.1, le_trans ht2.2 hs⟩
  have hr_cont : ContinuousOn (S.r i j) (Icc (0 : ℝ) S.t₁) := by
    have h := ((S.hx_cont i).sub (S.hx_cont j)).norm
    have h' : ContinuousOn (fun x => ‖S.x i x - S.x j x‖) (Icc (0 : ℝ) S.t₁) := by
      simpa [GroupSystem.J, h0] using h
    change ContinuousOn (fun x => ‖S.x i x - S.x j x‖) (Icc (0 : ℝ) S.t₁)
    exact h'
  have hq_cont : ContinuousOn (S.qScale i j) (Icc (0 : ℝ) S.t₁) := by
    have h := S.qScale_continuousOn hsim
    simpa [GroupSystem.J, h0] using h
  have hq_pos : ∀ t ∈ Icc (0 : ℝ) S.t₁, 0 < S.qScale i j t := fun t ht =>
    S.qScale_pos_of_r_pos (hsep t ht)
  have hf_cont : ContinuousOn
      (fun t => (1 + |Real.log (S.qScale i j t)|) ^ 2 /
        (S.r i j t ^ 3 * S.qScale i j t)) (Icc (0 : ℝ) S.t₁) := by
    refine ContinuousOn.div ?_ ((hr_cont.pow 3).mul hq_cont) ?_
    · refine (continuousOn_const.add ((hq_cont.log ?_).abs)).pow 2
      intro t ht
      exact ne_of_gt (hq_pos t ht)
    · intro t ht
      exact ne_of_gt (mul_pos (pow_pos (hsep t ht) 3) (hq_pos t ht))
  have hfi : IntegrableOn
      (fun t => (1 + |Real.log (S.qScale i j t)|) ^ 2 /
        (S.r i j t ^ 3 * S.qScale i j t))
      (blockTrunc T S.N S.t₁ l) volume :=
    (hf_cont.integrableOn_Icc).mono_set (blockTrunc_subset_Icc _ _ _ _)
  have hf_nn : 0 ≤ᵐ[volume.restrict (blockTrunc T S.N S.t₁ l)]
      (fun t => (1 + |Real.log (S.qScale i j t)|) ^ 2 /
        (S.r i j t ^ 3 * S.qScale i j t)) := by
    refine ae_restrict_of_forall_mem (blockTrunc_measurableSet _ _ _ _) ?_
    intro t ht
    have hrt : 0 < S.r i j t := hsep t (blockTrunc_subset_Icc _ _ _ _ ht)
    have hqt : 0 < S.qScale i j t := S.qScale_pos_of_r_pos hrt
    positivity
  have hst : blockTrunc T S.N s l ≤ᵐ[volume] blockTrunc T S.N S.t₁ l :=
    Filter.Eventually.of_forall (fun x hx => hsub hx)
  have hW := setIntegral_mono_set hfi hf_nn hst
  exact mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr S.hN.le)

lemma GroupSystem.totalWeight_le_of_agree {k₁ k₂ : ℕ} (S₁ : GroupSystem k₁)
    (S₂ : GroupSystem k₂) (i₁ j₁ : Fin k₁) (i₂ j₂ : Fin k₂)
    (hN : S₁.N = S₂.N)
    (hx₁ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.x i₁ t = S₂.x i₂ t)
    (hx₂ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.x j₁ t = S₂.x j₂ t)
    (hv₁ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.v i₁ t = S₂.v i₂ t)
    (hv₂ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.v j₁ t = S₂.v j₂ t)
    (h0₁ : S₁.t₀ = 0) (h0₂ : S₂.t₀ = 0)
    (hts : S₁.t₁ ≤ S₂.t₁) (hN3 : 3 ≤ S₁.N)
    (T A₀ : ℝ) (hT : 0 < T) (hA : 0 < A₀)
    (hsim₁ : S₁.sim i₁ j₁) (hsim₂ : S₂.sim i₂ j₂)
    (hsep₂ : ∀ t ∈ Icc (0 : ℝ) S₂.t₁, 0 < S₂.r i₂ j₂ t) :
    S₁.totalWeight i₁ j₁ T A₀ ≤ S₂.totalWeight i₂ j₂ T A₀ := by
  classical
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) S₁.t₁ := by
    refine ⟨le_rfl, ?_⟩
    rw [← h0₁]
    exact S₁.ht
  have hr_eq : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.r i₁ j₁ t = S₂.r i₂ j₂ t := by
    intro t ht
    unfold GroupSystem.r
    rw [hx₁ t ht, hx₂ t ht]
  have hq_eq : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, S₁.qScale i₁ j₁ t = S₂.qScale i₂ j₂ t := by
    intro t ht
    unfold GroupSystem.qScale GroupSystem.vRel
    rw [hr_eq t ht, hN, hv₁ t ht, hv₂ t ht]
  have hIeq : ∀ J, MeasurableSet J → J ⊆ Icc (0 : ℝ) S₁.t₁ →
      S₁.I_int i₁ j₁ J = S₂.I_int i₂ j₂ J := by
    intro J hJmeas hJsub
    unfold GroupSystem.I_int
    rw [hN]
    congr 1
    refine setIntegral_congr_fun hJmeas ?_
    intro t ht
    dsimp only
    rw [hr_eq t (hJsub ht)]
  have hWeq : ∀ J, MeasurableSet J → J ⊆ Icc (0 : ℝ) S₁.t₁ →
      S₁.W_int i₁ j₁ J = S₂.W_int i₂ j₂ J := by
    intro J hJmeas hJsub
    unfold GroupSystem.W_int
    rw [hN]
    congr 1
    refine setIntegral_congr_fun hJmeas ?_
    intro t ht
    dsimp only
    rw [hr_eq t (hJsub ht), hq_eq t (hJsub ht)]
  have hsep₁ : ∀ t ∈ Icc (0 : ℝ) S₁.t₁, 0 < S₁.r i₁ j₁ t := by
    intro t ht
    rw [hr_eq t ht]
    exact hsep₂ t ⟨ht.1, le_trans ht.2 hts⟩
  have hN3₂ : 3 ≤ S₂.N := by simpa [hN] using hN3
  have hApos : 0 < (A₀ * Real.log S₂.N)⁻¹ := by
    have hL : 0 < Real.log S₂.N := log_pos_of_three_le hN3₂
    positivity
  have hbl_pos : 0 < (blockLen T S₂.N)⁻¹ := by
    have hℓ : 0 < blockLen T S₂.N := blockLen_pos hT hN3₂
    positivity
  have hbw : ∀ l : ℕ,
      S₁.blockWeight i₁ j₁ T A₀ l ≤ S₂.blockWeight i₂ j₂ T A₀ l := by
    intro l
    by_cases hl : l = 0
    · subst l
      simp [GroupSystem.blockWeight]
    · have hIle' : S₂.I_int i₂ j₂ (blockTrunc T S₂.N S₁.t₁ l) ≤
          S₂.I_int i₂ j₂ (blockTrunc T S₂.N S₂.t₁ l) :=
        GroupSystem.I_int_blockTrunc_le S₂ i₂ j₂ h0₂ hsep₂ T hts l
      have hWle' : S₂.W_int i₂ j₂ (blockTrunc T S₂.N S₁.t₁ l) ≤
          S₂.W_int i₂ j₂ (blockTrunc T S₂.N S₂.t₁ l) :=
        GroupSystem.W_int_blockTrunc_le S₂ i₂ j₂ h0₂ hsim₂ hsep₂ T hts l
      have hinit' : (if l = 1 then
            (S₂.N * S₁.r i₁ j₁ 0 ^ 2 * S₁.qScale i₁ j₁ 0 ^ 2)⁻¹ else 0) =
          (if l = 1 then
            (S₂.N * S₂.r i₂ j₂ 0 ^ 2 * S₂.qScale i₂ j₂ 0 ^ 2)⁻¹ else 0) := by
        rw [hr_eq 0 h0mem, hq_eq 0 h0mem]
      unfold GroupSystem.blockWeight
      simp only [hl, ite_false]
      rw [hN]
      have hIeq_b : S₁.I_int i₁ j₁ (blockTrunc T S₂.N S₁.t₁ l) =
          S₂.I_int i₂ j₂ (blockTrunc T S₂.N S₁.t₁ l) :=
        hIeq _ (blockTrunc_measurableSet _ _ _ _) (blockTrunc_subset_Icc _ _ _ _)
      have hWeq_b : S₁.W_int i₁ j₁ (blockTrunc T S₂.N S₁.t₁ l) =
          S₂.W_int i₂ j₂ (blockTrunc T S₂.N S₁.t₁ l) :=
        hWeq _ (blockTrunc_measurableSet _ _ _ _) (blockTrunc_subset_Icc _ _ _ _)
      rw [hinit', hIeq_b, hWeq_b]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hApos)
      have hbl_nonneg : 0 ≤ (blockLen T S₂.N)⁻¹ := le_of_lt hbl_pos
      have h1 := mul_le_mul_of_nonneg_left hIle' hbl_nonneg
      linarith [h1, hWle']
  have hbc : blockCount S₁.N = blockCount S₂.N := by rw [hN]
  unfold GroupSystem.totalWeight
  rw [hbc]
  exact Finset.sum_le_sum fun l _ => hbw l

lemma force_sum_sub_EY_eq (i : Fin N) (A : Finset (Fin N)) (hiA : i ∉ A) (t : ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≠ i), bulkPairForce P i j t) -
        B.E t (S.Y i t ω)
      = bulkRemainderIntegrand B P i A t +
          (∑ j ∈ A, bulkPairForce P i j t) +
          (B.E t (P.x i t) - B.E t (S.Y i t ω)) := by
  classical
  set Sset := Finset.univ.filter (fun j : Fin N => j ≠ i) with hSset
  set f : Fin N → R3 := fun j => bulkPairForce P i j t with hf
  have hAsub : A ⊆ Sset := by
    intro j hj
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hiA (h ▸ hj)
  have hfilter : Finset.univ.filter (fun j : Fin N => j ∉ A ∧ j ≠ i) = Sset \ A := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hSset]
    constructor
    · rintro ⟨hA, hne⟩
      exact ⟨hne, hA⟩
    · rintro ⟨hne, hA⟩
      exact ⟨hA, hne⟩
  have hsum := Finset.sum_sdiff (f := f) hAsub
  unfold bulkRemainderIntegrand
  rw [hfilter]
  rw [← hsum]
  abel

lemma physical_v_sub_background_eq (hP : IsPhysicalSystem B S ω s P) (i : Fin N)
    (A : Finset (Fin N)) (hiA : i ∉ A) {t : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) :
    P.v i t - S.U i t ω =
      bulkRemainderIntegral B P i A t +
        (∫ u in (0 : ℝ)..t, ∑ j ∈ A, bulkPairForce P i j u) +
        (∫ u in (0 : ℝ)..t, (B.E u (P.x i u) - B.E u (S.Y i u ω))) := by
  classical
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  have htB : t ∈ Icc (0 : ℝ) B.T := ⟨ht0, hts.trans hsT⟩
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le hs0]
      exact ⟨ht0, hts⟩)
  have hv := physical_v_sub_eq hP i (a := 0) (b := t) ⟨le_rfl, hs0⟩ ⟨ht0, hts⟩
  have hE := S.U_sub i ω htB
  have hL : P.v i t - S.U i t ω =
      (P.v i t - P.v i 0) - (S.U i t ω - (S.Z i ω).2) := by
    rw [hv0 i]
    abel
  rw [hL, hv, hE]
  set Sset := Finset.univ.filter (fun j : Fin N => j ≠ i) with hSset
  have hSset_i : i ∉ Sset := by simp [Sset]
  have hI1 : IntervalIntegrable (fun u => ∑ j ∈ Sset, bulkPairForce P i j u)
      volume (0 : ℝ) t :=
    (intervalIntegrable_bulkPairForce_sum hP i Sset hSset_i).mono_set hsub
  have hIEY : IntervalIntegrable (fun u => B.E u (S.Y i u ω)) volume (0 : ℝ) t :=
    (intervalIntegrable_characteristicE hs0 hsT i).mono_set hsub
  have hIEX : IntervalIntegrable (fun u => B.E u (P.x i u)) volume (0 : ℝ) t :=
    (intervalIntegrable_bulkE hP i).mono_set hsub
  have hIg : IntervalIntegrable (bulkRemainderIntegrand B P i A) volume (0 : ℝ) t :=
    (intervalIntegrable_bulkRemainderIntegrand hP i A).mono_set hsub
  have hIA : IntervalIntegrable (fun u => ∑ j ∈ A, bulkPairForce P i j u)
      volume (0 : ℝ) t :=
    (intervalIntegrable_bulkPairForce_sum hP i A hiA).mono_set hsub
  have hsubI : (∫ u in (0 : ℝ)..t, ∑ j ∈ Sset, bulkPairForce P i j u) -
      ∫ u in (0 : ℝ)..t, B.E u (S.Y i u ω)
      = ∫ u in (0 : ℝ)..t, ((∑ j ∈ Sset, bulkPairForce P i j u) -
          B.E u (S.Y i u ω)) :=
    (intervalIntegral.integral_sub hI1 hIEY).symm
  rw [hsubI]
  have hcongr : ∫ u in (0 : ℝ)..t, ((∑ j ∈ Sset, bulkPairForce P i j u) -
        B.E u (S.Y i u ω))
      = ∫ u in (0 : ℝ)..t, (bulkRemainderIntegrand B P i A u +
          (∑ j ∈ A, bulkPairForce P i j u) +
          (B.E u (P.x i u) - B.E u (S.Y i u ω))) := by
    refine intervalIntegral.integral_congr fun u _hu => ?_
    exact force_sum_sub_EY_eq (B := B) (S := S) (P := P) i A hiA u
  rw [hcongr]
  have hgA : IntervalIntegrable
      (fun u => bulkRemainderIntegrand B P i A u +
        ∑ j ∈ A, bulkPairForce P i j u) volume (0 : ℝ) t := hIg.add hIA
  have hdE : IntervalIntegrable
      (fun u => B.E u (P.x i u) - B.E u (S.Y i u ω)) volume (0 : ℝ) t :=
    hIEX.sub hIEY
  rw [intervalIntegral.integral_add hgA hdE,
    intervalIntegral.integral_add hIg hIA,
    intervalIntegral.integral_sub hIEX hIEY]
  rfl

lemma physical_x_sub_background_eq (hP : IsPhysicalSystem B S ω s P) (i : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) :
    P.x i t - S.Y i t ω =
      ∫ u in (0 : ℝ)..t, (P.v i u - S.U i u ω) := by
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  have htB : t ∈ Icc (0 : ℝ) B.T := ⟨ht0, hts.trans hsT⟩
  have h0P : (0 : ℝ) ∈ Icc P.t₀ P.t₁ := by rw [ht0P, ht1P]; exact ⟨le_rfl, hs0⟩
  have htP : t ∈ Icc P.t₀ P.t₁ := by rw [ht0P, ht1P]; exact ⟨ht0, hts⟩
  have hx := P.hx_int i 0 h0P t htP
  have hY := S.Y_sub i ω htB
  have hP0 : P.x i 0 = (S.Z i ω).1 := hx0 i
  have hY0 : S.Y i 0 ω = (S.Z i ω).1 := by
    simp [CharacteristicSample.Y, B.Phi_zero]
  have hL : P.x i t - S.Y i t ω =
      (P.x i t - P.x i 0) - (S.Y i t ω - S.Y i 0 ω) := by
    rw [hP0, hY0]
    abel
  rw [hL, hx, hY0, hY]
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le hs0]
      exact ⟨ht0, hts⟩)
  have hPv_full : IntervalIntegrable (P.v i) volume (0 : ℝ) s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs0]
    have h := P.hv_cont i
    simpa [GroupSystem.J, ht0P, ht1P] using h
  have hSU_full : IntervalIntegrable (fun u => S.U i u ω) volume (0 : ℝ) s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs0]
    exact (S.continuousOn_U i ω).mono (Icc_subset_Icc le_rfl hsT)
  have hPv : IntervalIntegrable (P.v i) volume (0 : ℝ) t := hPv_full.mono_set hsub
  have hSU : IntervalIntegrable (fun u => S.U i u ω) volume (0 : ℝ) t :=
    hSU_full.mono_set hsub
  exact (intervalIntegral.integral_sub hPv hSU).symm

lemma intervalIntegrable_physical_v_sub_background (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) :
    IntervalIntegrable (fun u => P.v i u - S.U i u ω) volume (0 : ℝ) s := by
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  have hPv : ContinuousOn (fun u => P.v i u) (Icc (0 : ℝ) s) := by
    have h := P.hv_cont i
    simpa [GroupSystem.J, ht0P, ht1P] using h
  have hSU : ContinuousOn (fun u => S.U i u ω) (Icc (0 : ℝ) s) :=
    (S.continuousOn_U i ω).mono (Icc_subset_Icc le_rfl hsT)
  exact ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hs0]
    exact hPv.sub hSU)

lemma physical_x_sub_background_sub (hP : IsPhysicalSystem B S ω s P) (i : Fin N)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) s) (hb : b ∈ Icc (0 : ℝ) s) (hab : a ≤ b) :
    (P.x i b - S.Y i b ω) - (P.x i a - S.Y i a ω) =
      ∫ u in a..b, (P.v i u - S.U i u ω) := by
  have hxa := physical_x_sub_background_eq hP i ha.1 ha.2
  have hxb := physical_x_sub_background_eq hP i hb.1 hb.2
  have hs0 : 0 ≤ s := (isPhysical_facts hP).1
  have hsub0a : uIcc (0 : ℝ) a ⊆ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le hs0]
      exact ha)
  have hsubab : uIcc a b ⊆ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc (by
      rw [uIcc_of_le hs0]
      exact ha)
      (by
        rw [uIcc_of_le hs0]
        exact hb)
  have hv := intervalIntegrable_physical_v_sub_background hP i
  have h0a : IntervalIntegrable (fun u => P.v i u - S.U i u ω) volume (0 : ℝ) a :=
    hv.mono_set hsub0a
  have habI : IntervalIntegrable (fun u => P.v i u - S.U i u ω) volume a b :=
    hv.mono_set hsubab
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a habI
  calc
    (P.x i b - S.Y i b ω) - (P.x i a - S.Y i a ω)
        = (∫ u in (0 : ℝ)..b, (P.v i u - S.U i u ω)) -
            (∫ u in (0 : ℝ)..a, (P.v i u - S.U i u ω)) := by rw [hxb, hxa]
    _ = ∫ u in a..b, (P.v i u - S.U i u ω) := by
        rw [← hadd]
        abel

end Bootstrap

/-! ### The shift estimate from a remainder bound and a strong-impulse bound -/

section ShiftEstimate

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}

/-- Step 2, conditional on a remainder bound and a bound for the strong impulse integral:
for `i ∉ A`, on `[0, s']`,
`|X_i - Y_i| ≤ (1 + L₀ e^{L₀}) (C_g h ρ + Δ)`, where `C_g` bounds the remainder and
`Δ` bounds the strong impulse integral. -/
lemma bulk_shift_bound_of_remainder_and_impulse
    (hP : IsPhysicalSystem B S ω s P) (i : Fin N) (A : Finset (Fin N))
    (hiA : i ∉ A) {γ s' Cg Δ : ℝ} (hN1 : 1 < N)
    (hs'0 : 0 ≤ s') (hs's : s' ≤ s) (hs'1 : s' ≤ 1)
    (hCg : 0 ≤ Cg) (hΔ : 0 ≤ Δ)
    (hrem : ∀ t ∈ Icc (0 : ℝ) s',
      ‖bulkRemainderIntegral B P i A t‖ ≤ Cg * bulkRho N γ t)
    (himp : ∀ t ∈ Icc (0 : ℝ) s',
      ‖∫ u in (0 : ℝ)..t, ∑ j ∈ A, bulkPairForce P i j u‖ ≤ Δ) :
    ∀ t ∈ Icc (0 : ℝ) s',
      ‖P.x i t - S.Y i t ω‖ ≤
        (1 + B.L0 * Real.exp B.L0) *
          (Cg * probeH N * bulkRho N γ t + Δ) := by
  classical
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht0P, ht1P, hPN, hcls⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1)
  let Z : ℝ → ℝ := fun t => ‖P.x i t - S.Y i t ω‖
  let G : ℝ → R3 := fun t => bulkRemainderIntegral B P i A t
  let Sfun : ℝ → R3 := fun t => ∫ u in (0 : ℝ)..t, ∑ j ∈ A, bulkPairForce P i j u
  let F : ℝ → ℝ := fun t => ∫ v in (0 : ℝ)..t, Z v
  let Ab : ℝ → ℝ := fun t => Cg * probeH N * bulkRho N γ t + Δ
  -- continuity of Z on [0,s]
  have hPx_cont : ContinuousOn (fun t => P.x i t) (Icc (0 : ℝ) s) := by
    have h := P.hx_cont i
    simpa [GroupSystem.J, ht0P, ht1P] using h
  have hY_cont : ContinuousOn (fun t => S.Y i t ω) (Icc (0 : ℝ) s) :=
    (S.continuousOn_Y i ω).mono (Icc_subset_Icc le_rfl hsT)
  have hZ_cont_s : ContinuousOn Z (Icc (0 : ℝ) s) := by
    exact (hPx_cont.sub hY_cont).norm
  have hZ_cont : ContinuousOn Z (Icc (0 : ℝ) s') :=
    hZ_cont_s.mono (Icc_subset_Icc le_rfl hs's)
  have hZ_nn : ∀ t ∈ Icc (0 : ℝ) s', 0 ≤ Z t := fun t _ => norm_nonneg _
  have hZ_int_s : IntervalIntegrable Z volume (0 : ℝ) s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs0]
    exact hZ_cont_s
  -- continuity of the strong-force primitive on [0,s]
  have hforce_cont : ContinuousOn (fun v => ∑ j ∈ A, bulkPairForce P i j v)
      (Icc (0 : ℝ) s) := by
    refine GroupSystem.continuousOn_finset_sum_r3 A fun j hj => ?_
    exact continuousOn_bulkPairForce hP (fun h => hiA (h ▸ hj))
  have hforce_int : IntervalIntegrable (fun v => ∑ j ∈ A, bulkPairForce P i j v)
      volume (0 : ℝ) s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs0]
    exact hforce_cont
  have hS_cont_s : ContinuousOn Sfun (Icc (0 : ℝ) s) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hforce_int left_mem_uIcc
    rwa [uIcc_of_le hs0] at h
  have hS_cont : ContinuousOn Sfun (Icc (0 : ℝ) s') :=
    hS_cont_s.mono (Icc_subset_Icc le_rfl hs's)
  -- continuity of the remainder primitive
  have hG_cont_s : ContinuousOn G (Icc (0 : ℝ) s) := by
    exact continuousOn_bulkRemainderIntegral hP i A
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) s') :=
    hG_cont_s.mono (Icc_subset_Icc le_rfl hs's)
  -- integrability of the two background fields on [0,s]
  have hEX_s : IntervalIntegrable (fun v => B.E v (P.x i v)) volume (0 : ℝ) s :=
    intervalIntegrable_bulkE hP i
  have hEY_s : IntervalIntegrable (fun v => B.E v (S.Y i v ω)) volume (0 : ℝ) s :=
    intervalIntegrable_characteristicE hs0 hsT i
  -- the integrated version: `Z t` is bounded by the integral of `‖V-U‖`
  have hZ_le_integral : ∀ t ∈ Icc (0 : ℝ) s',
      Z t ≤ ∫ u in (0 : ℝ)..t, ‖P.v i u - S.U i u ω‖ := by
    intro t ht
    have h := physical_x_sub_background_eq hP i ht.1 (le_trans ht.2 hs's)
    have hnorm : Z t ≤ ‖∫ u in (0 : ℝ)..t, (P.v i u - S.U i u ω)‖ := by
      change ‖P.x i t - S.Y i t ω‖ ≤ _
      rw [h]
    calc
      Z t ≤ ‖∫ u in (0 : ℝ)..t, (P.v i u - S.U i u ω)‖ := hnorm
      _ ≤ ∫ u in (0 : ℝ)..t, ‖P.v i u - S.U i u ω‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
  -- pointwise bound on `‖V-U‖` by `‖g‖ + ‖S‖ + L0 F`
  have hW_point : ∀ t ∈ Icc (0 : ℝ) s', ∀ u ∈ Icc (0 : ℝ) t,
      ‖P.v i u - S.U i u ω‖ ≤
        ‖G u‖ + ‖Sfun u‖ + B.L0 * F u := by
    intro t ht u hu
    have hu_s' : u ∈ Icc (0 : ℝ) s' := ⟨hu.1, le_trans hu.2 ht.2⟩
    have hu_s : u ∈ Icc (0 : ℝ) s := ⟨hu.1, le_trans hu_s'.2 hs's⟩
    have hv := physical_v_sub_background_eq hP i A hiA hu.1 (le_trans hu.2 (le_trans ht.2 hs's))
    have hsub0u : uIcc (0 : ℝ) u ⊆ uIcc (0 : ℝ) s :=
      uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hs0]; exact hu_s)
    have hEX_u : IntervalIntegrable (fun v => B.E v (P.x i v)) volume (0 : ℝ) u :=
      hEX_s.mono_set hsub0u
    have hEY_u : IntervalIntegrable (fun v => B.E v (S.Y i v ω)) volume (0 : ℝ) u :=
      hEY_s.mono_set hsub0u
    have hZ_u : IntervalIntegrable Z volume (0 : ℝ) u :=
      hZ_int_s.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hs0]; exact hu_s))
    have hlip : (∫ v in (0 : ℝ)..u, ‖B.E v (P.x i v) - B.E v (S.Y i v ω)‖) ≤
        B.L0 * F u := by
      have h1 : (∫ v in (0 : ℝ)..u, ‖B.E v (P.x i v) - B.E v (S.Y i v ω)‖) ≤
          ∫ v in (0 : ℝ)..u, B.L0 * Z v := by
        refine intervalIntegral.integral_mono_on hu.1 (hEX_u.sub hEY_u).norm
          (hZ_u.const_mul B.L0) ?_
        intro v hv
        have hvB : v ∈ Icc (0 : ℝ) B.T :=
          ⟨hv.1, le_trans (le_trans hv.2 hu_s.2) hsT⟩
        exact B.hE_lip v hvB (P.x i v) (S.Y i v ω)
      have h2 : (∫ v in (0 : ℝ)..u, B.L0 * Z v) = B.L0 * F u := by
        rw [intervalIntegral.integral_const_mul]
      linarith
    have hR : ‖∫ v in (0 : ℝ)..u, (B.E v (P.x i v) - B.E v (S.Y i v ω))‖ ≤
        ∫ v in (0 : ℝ)..u, ‖B.E v (P.x i v) - B.E v (S.Y i v ω)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu.1
    have htriangle : ‖P.v i u - S.U i u ω‖ ≤
        ‖G u‖ + ‖Sfun u‖ +
          ‖∫ v in (0 : ℝ)..u, (B.E v (P.x i v) - B.E v (S.Y i v ω))‖ := by
      rw [hv]
      have hadd : G u + Sfun u +
          ∫ v in (0 : ℝ)..u, (B.E v (P.x i v) - B.E v (S.Y i v ω))
          = (G u + Sfun u) + ∫ v in (0 : ℝ)..u, (B.E v (P.x i v) - B.E v (S.Y i v ω)) := rfl
      have h1 : ‖G u + Sfun u‖ ≤ ‖G u‖ + ‖Sfun u‖ := norm_add_le _ _
      calc
        ‖G u + Sfun u + ∫ v in (0 : ℝ)..u, (B.E v (P.x i v) - B.E v (S.Y i v ω))‖
            ≤ ‖G u + Sfun u‖ +
                ‖∫ v in (0 : ℝ)..u, (B.E v (P.x i v) - B.E v (S.Y i v ω))‖ :=
              norm_add_le _ _
        _ ≤ ‖G u‖ + ‖Sfun u‖ +
                ‖∫ v in (0 : ℝ)..u, (B.E v (P.x i v) - B.E v (S.Y i v ω))‖ := by
              linarith
    linarith
  -- integrate the pointwise bound
  have hZ_integrated : ∀ t ∈ Icc (0 : ℝ) s',
      Z t ≤ (∫ u in (0 : ℝ)..t, ‖G u‖) + (∫ u in (0 : ℝ)..t, ‖Sfun u‖) +
        B.L0 * (∫ u in (0 : ℝ)..t, F u) := by
    intro t ht
    have hW_int : IntervalIntegrable (fun u => P.v i u - S.U i u ω) volume (0 : ℝ) t :=
      (intervalIntegrable_physical_v_sub_background hP i).mono_set
        (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact ⟨le_rfl, hs0⟩)
          (by rw [uIcc_of_le hs0]; exact ⟨ht.1, le_trans ht.2 hs's⟩))
    have hG_norm_int : IntervalIntegrable (fun u => ‖G u‖) volume (0 : ℝ) t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (hG_cont_s.mono (Icc_subset_Icc le_rfl (le_trans ht.2 hs's))).norm
    have hS_norm_int : IntervalIntegrable (fun u => ‖Sfun u‖) volume (0 : ℝ) t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (hS_cont_s.mono (Icc_subset_Icc le_rfl (le_trans ht.2 hs's))).norm
    have hZ_full_t : IntervalIntegrable Z volume (0 : ℝ) s' := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs'0]
      exact hZ_cont
    have hF_cont : ContinuousOn F (Icc (0 : ℝ) s') := by
      have h := intervalIntegral.continuousOn_primitive_interval' hZ_full_t left_mem_uIcc
      rwa [uIcc_of_le hs'0] at h
    have hF_int : IntervalIntegrable F volume (0 : ℝ) t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hF_cont.mono (Icc_subset_Icc le_rfl ht.2)
    have hscale_int : IntervalIntegrable (fun u => B.L0 * F u) volume (0 : ℝ) t :=
      hF_int.const_mul B.L0
    have hW_bound : ∀ u ∈ Icc (0 : ℝ) t,
        ‖P.v i u - S.U i u ω‖ ≤ ‖G u‖ + ‖Sfun u‖ + B.L0 * F u :=
      fun u hu => hW_point t ht u hu
    have h1 : (∫ u in (0 : ℝ)..t, ‖P.v i u - S.U i u ω‖) ≤
        ∫ u in (0 : ℝ)..t, (‖G u‖ + ‖Sfun u‖ + B.L0 * F u) :=
      intervalIntegral.integral_mono_on ht.1 hW_int.norm (hG_norm_int.add hS_norm_int |>.add hscale_int)
        hW_bound
    have hsplit : (∫ u in (0 : ℝ)..t, (‖G u‖ + ‖Sfun u‖ + B.L0 * F u)) =
        (∫ u in (0 : ℝ)..t, ‖G u‖) + (∫ u in (0 : ℝ)..t, ‖Sfun u‖) +
          B.L0 * (∫ u in (0 : ℝ)..t, F u) := by
      rw [intervalIntegral.integral_add (hG_norm_int.add hS_norm_int) hscale_int,
        intervalIntegral.integral_add hG_norm_int hS_norm_int,
        intervalIntegral.integral_const_mul]
    calc
      Z t ≤ ∫ u in (0 : ℝ)..t, ‖P.v i u - S.U i u ω‖ := hZ_le_integral t ht
      _ ≤ ∫ u in (0 : ℝ)..t, (‖G u‖ + ‖Sfun u‖ + B.L0 * F u) := h1
      _ = (∫ u in (0 : ℝ)..t, ‖G u‖) + (∫ u in (0 : ℝ)..t, ‖Sfun u‖) +
          B.L0 * (∫ u in (0 : ℝ)..t, F u) := hsplit
  -- bound the two explicit integrals
  have hG_integral : ∀ t ∈ Icc (0 : ℝ) s',
      (∫ u in (0 : ℝ)..t, ‖G u‖) ≤ Cg * probeH N * bulkRho N γ t := by
    intro t ht
    have hGnorm_int : IntervalIntegrable (fun u => ‖G u‖) volume (0 : ℝ) t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (hG_cont.mono (Icc_subset_Icc le_rfl ht.2)).norm
    have hrho_int : IntervalIntegrable (fun u => Cg * bulkRho N γ u) volume (0 : ℝ) t :=
      ((continuous_bulkRho N γ).const_mul Cg).continuousOn.intervalIntegrable
    have h1 : (∫ u in (0 : ℝ)..t, ‖G u‖) ≤ ∫ u in (0 : ℝ)..t, Cg * bulkRho N γ u := by
      refine intervalIntegral.integral_mono_on ht.1 hGnorm_int hrho_int ?_
      intro u hu
      have := hrem u ⟨hu.1, le_trans hu.2 ht.2⟩
      exact this
    have h2 : (∫ u in (0 : ℝ)..t, Cg * bulkRho N γ u) =
        Cg * ∫ u in (0 : ℝ)..t, bulkRho N γ u := by
      rw [intervalIntegral.integral_const_mul]
    have h3 := integral_bulkRho_le (N := N) (γ := γ) hN1 ht.1
    have h4 : Cg * ∫ u in (0 : ℝ)..t, bulkRho N γ u ≤
        Cg * (probeH N * bulkRho N γ t) := mul_le_mul_of_nonneg_left h3 hCg
    have h5 : Cg * (probeH N * bulkRho N γ t) = Cg * probeH N * bulkRho N γ t := by ring
    linarith
  have hS_integral : ∀ t ∈ Icc (0 : ℝ) s',
      (∫ u in (0 : ℝ)..t, ‖Sfun u‖) ≤ Δ := by
    intro t ht
    have hSnorm_int : IntervalIntegrable (fun u => ‖Sfun u‖) volume (0 : ℝ) t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (hS_cont.mono (Icc_subset_Icc le_rfl ht.2)).norm
    have h1 : (∫ u in (0 : ℝ)..t, ‖Sfun u‖) ≤ ∫ u in (0 : ℝ)..t, Δ := by
      refine intervalIntegral.integral_mono_on ht.1 hSnorm_int intervalIntegrable_const ?_
      intro u hu
      exact himp u ⟨hu.1, le_trans hu.2 ht.2⟩
    have h2 : (∫ u in (0 : ℝ)..t, Δ) = t * Δ := by
      rw [intervalIntegral.integral_const]
      simp
    have ht1 : t ≤ 1 := le_trans ht.2 hs'1
    have h3 : t * Δ ≤ Δ := by nlinarith [ht.1, ht1, hΔ]
    linarith
  -- assemble the hypothesis of `gronwall_shift_bound`
  have hZ_bound : ∀ t ∈ Icc (0 : ℝ) s',
      Z t ≤ Ab t + B.L0 * ∫ u in (0 : ℝ)..t, F u := by
    intro t ht
    have h := hZ_integrated t ht
    have hg := hG_integral t ht
    have hs := hS_integral t ht
    -- We do not need equality; bound the RHS by `Ab t`.
    have hbound : (∫ u in (0 : ℝ)..t, ‖G u‖) + (∫ u in (0 : ℝ)..t, ‖Sfun u‖) ≤ Ab t := by
      unfold Ab
      linarith
    calc
      Z t ≤ (∫ u in (0 : ℝ)..t, ‖G u‖) + (∫ u in (0 : ℝ)..t, ‖Sfun u‖) +
          B.L0 * (∫ u in (0 : ℝ)..t, F u) := h
      _ ≤ Ab t + B.L0 * ∫ u in (0 : ℝ)..t, F u := by linarith
  -- verify the regularity and monotonicity hypotheses for `Ab`
  have hAb_cont : ContinuousOn Ab (Icc (0 : ℝ) s') := by
    unfold Ab
    exact (((continuous_const.mul (continuous_bulkRho N γ)).continuousOn).add
      continuousOn_const)
  have hAb_nn : ∀ t ∈ Icc (0 : ℝ) s', 0 ≤ Ab t := by
    intro t ht
    unfold Ab
    have hrho : 0 ≤ bulkRho N γ t :=
      bulkRho_nonneg (lt_trans Nat.zero_lt_one hN1)
    have hh : 0 ≤ probeH N := (probeH_pos hN1).le
    have h1 : 0 ≤ Cg * probeH N := mul_nonneg hCg hh
    nlinarith
  have hAb_mono : ∀ t ∈ Icc (0 : ℝ) s', ∀ u ∈ Icc (0 : ℝ) s', t ≤ u → Ab t ≤ Ab u := by
    intro t ht u hu htu
    unfold Ab
    have hrho : bulkRho N γ t ≤ bulkRho N γ u := bulkRho_le_of_le hN1 htu
    have hh : 0 ≤ probeH N := (probeH_pos hN1).le
    have hcoef : 0 ≤ Cg * probeH N := mul_nonneg hCg hh
    have h1 : Cg * probeH N * bulkRho N γ t ≤ Cg * probeH N * bulkRho N γ u :=
      mul_le_mul_of_nonneg_left hrho hcoef
    linarith
  have hmain := gronwall_shift_bound hs'0 hs'1 B.hL0 (Z := Z) (A := Ab)
    hZ_cont hZ_nn hAb_cont hAb_nn hAb_mono hZ_bound
  simpa [Ab, Z] using hmain

end ShiftEstimate


/-! ### Cardinality bounds for the exceptional sets of Step 3 -/

section Exceptional

/-! ### Enumerating a finite set of labels -/

/-- The canonical enumeration of a finite set `U ⊆ Fin N` by `Fin U.card`. -/
noncomputable def bulkEnum {N : ℕ} (U : Finset (Fin N)) : Fin U.card → Fin N :=
  fun i => ((Finset.equivFin U).symm i).val

lemma bulkEnum_injective {N : ℕ} (U : Finset (Fin N)) :
    Function.Injective (bulkEnum U) := by
  intro i j hij
  have h : (Finset.equivFin U).symm i = (Finset.equivFin U).symm j := Subtype.ext hij
  exact (Finset.equivFin U).symm.injective h

lemma bulkEnum_mem {N : ℕ} (U : Finset (Fin N)) (i : Fin U.card) :
    bulkEnum U i ∈ U :=
  ((Finset.equivFin U).symm i).2

lemma bulkEnum_range {N : ℕ} (U : Finset (Fin N)) :
    Finset.univ.image (bulkEnum U) = U := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact bulkEnum_mem U i
  · intro hx
    refine ⟨(Finset.equivFin U) ⟨x, hx⟩, ?_⟩
    simp [bulkEnum]

lemma bulkEnum_mem_iff {N : ℕ} (U : Finset (Fin N)) (x : Fin N) :
    x ∈ U ↔ ∃ i : Fin U.card, bulkEnum U i = x := by
  constructor
  · intro hx
    refine ⟨(Finset.equivFin U) ⟨x, hx⟩, ?_⟩
    simp [bulkEnum]
  · rintro ⟨i, rfl⟩
    exact bulkEnum_mem U i

/-! ### The subsystem on a finite set of labels -/

lemma subSystem_B_eq_cross {B : VlasovBackground} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P) {m : ℕ}
    (e : Fin m → Fin N) (he : Function.Injective e)
    (U : Finset (Fin N)) (himage : Finset.univ.image e = U)
    (i : Fin m) (t : ℝ) :
    (P.subSystem e he).B i t =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ U ∧ j ≠ e i),
        bulkPairForce P (e i) j t := by
  classical
  rcases hP with ⟨hs0, hsT, ht0, ht1, hPN, hL0, hcls, hF, hB, hg, huv, hx0, hv0⟩
  have hpart : P.partners (e i) = Finset.univ.filter (fun j : Fin N => j ≠ e i) := by
    ext j
    simp [GroupSystem.partners, hcls, eq_comm]
  have hB0 : P.B (e i) t = 0 := hB (e i) t
  simp only [GroupSystem.subSystem, hB0, zero_add, himage, hpart, Finset.filter_filter,
    and_comm]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _hj => ?_
  simp [bulkPairForce]

lemma bulkRemainderIntegrand_eq_subSystemB {B : VlasovBackground} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P) {m : ℕ}
    (e : Fin m → Fin N) (he : Function.Injective e)
    (U : Finset (Fin N)) (himage : Finset.univ.image e = U)
    (i : Fin m) (hiU : e i ∈ U) (t : ℝ) :
    bulkRemainderIntegrand B P (e i) (U.erase (e i)) t =
      (P.subSystem e he).B i t - B.E t (P.x (e i) t) := by
  classical
  rw [subSystem_B_eq_cross hP e he U himage i t]
  unfold bulkRemainderIntegrand
  have hfilter : Finset.univ.filter (fun j : Fin N => j ∉ U.erase (e i) ∧ j ≠ e i) =
      Finset.univ.filter (fun j : Fin N => j ∉ U) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hnoterase, hne⟩
      by_contra hjU
      exact hnoterase (Finset.mem_erase.mpr ⟨hne, hjU⟩)
    · intro hnotU
      refine ⟨?_, ?_⟩
      · intro hmem
        exact hnotU (Finset.mem_of_mem_erase hmem)
      · intro hje
        exact hnotU (hje ▸ hiU)
  have hfilter2 : Finset.univ.filter (fun j : Fin N => j ∉ U ∧ j ≠ e i) =
      Finset.univ.filter (fun j : Fin N => j ∉ U) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fun hje => h (hje ▸ hiU)⟩
  rw [hfilter, hfilter2]

lemma subSystem_u_recompose {B : VlasovBackground} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P) {m : ℕ}
    (e : Fin m → Fin N) (he : Function.Injective e)
    (U : Finset (Fin N)) (himage : Finset.univ.image e = U)
    (i : Fin m) (hiU : e i ∈ U) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) s) (hb : b ∈ Icc (0 : ℝ) s) (hab : a ≤ b) :
    ((P.subSystem e he).u i b - bulkRemainderIntegral B P (e i) (U.erase (e i)) b) -
        ((P.subSystem e he).u i a - bulkRemainderIntegral B P (e i) (U.erase (e i)) a)
      = ∫ t in a..b,
          ((P.subSystem e he).N⁻¹ • ∑ j ∈ (P.subSystem e he).partners i,
              coulombK ((P.subSystem e he).x i t - (P.subSystem e he).x j t) +
            B.E t (P.x (e i) t)) := by
  classical
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0, ht1, hPN, hL0, hcls, hF, hB, hg0, huv, hx0, hv0⟩
  set Ssub : GroupSystem m := P.subSystem e he with hSsub
  have ha' : a ∈ Icc Ssub.t₀ Ssub.t₁ := by
    change a ∈ Icc P.t₀ P.t₁
    rw [ht0, ht1]
    exact ha
  have hb' : b ∈ Icc Ssub.t₀ Ssub.t₁ := by
    change b ∈ Icc P.t₀ P.t₁
    rw [ht0, ht1]
    exact hb
  have ha_u : a ∈ uIcc Ssub.t₀ Ssub.t₁ := by
    rwa [uIcc_of_le Ssub.ht]
  have hb_u : b ∈ uIcc Ssub.t₀ Ssub.t₁ := by
    rwa [uIcc_of_le Ssub.ht]
  have hsub : uIcc a b ⊆ uIcc Ssub.t₀ Ssub.t₁ := uIcc_subset_uIcc ha_u hb_u
  have hNcont : ContinuousOn (fun t => Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
      coulombK (Ssub.x i t - Ssub.x j t)) Ssub.J := Ssub.coulombSum_continuousOn i
  have hNfull : IntervalIntegrable (fun t => Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
      coulombK (Ssub.x i t - Ssub.x j t)) volume Ssub.t₀ Ssub.t₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Ssub.ht]
    exact hNcont
  have hNu : IntervalIntegrable (fun t => Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
      coulombK (Ssub.x i t - Ssub.x j t)) volume a b := hNfull.mono_set hsub
  have hBu : IntervalIntegrable (Ssub.B i) volume a b :=
    (Ssub.hB_int i).mono_set hsub
  have hEu : IntervalIntegrable (fun t => B.E t (Ssub.x i t)) volume a b := by
    have hfull : IntervalIntegrable (fun t => B.E t (P.x (e i) t)) volume (0 : ℝ) s :=
      intervalIntegrable_bulkE hP (e i)
    have hsub2 : uIcc a b ⊆ uIcc (0 : ℝ) s :=
      uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact ha)
        (by rw [uIcc_of_le hs0]; exact hb)
    have := hfull.mono_set hsub2
    simpa [Ssub, GroupSystem.subSystem] using this
  -- velocity difference of the subsystem
  have hu := Ssub.hu_int i a ha' b hb'
  have hF0 : ∀ t, Ssub.F i t = 0 := by
    intro t
    change P.F (e i) t = 0
    exact hF (e i) t
  have hu' : Ssub.u i b - Ssub.u i a =
      ∫ t in a..b, ((fun t => Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
        coulombK (Ssub.x i t - Ssub.x j t)) t + Ssub.B i t) := by
    calc
      Ssub.u i b - Ssub.u i a =
          ∫ t in a..b, (Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
            coulombK (Ssub.x i t - Ssub.x j t) + Ssub.F i t + Ssub.B i t) := hu
      _ = ∫ t in a..b, ((fun t => Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
            coulombK (Ssub.x i t - Ssub.x j t)) t + Ssub.B i t) := by
          refine intervalIntegral.integral_congr fun t _ht => ?_
          rw [hF0 t, add_zero]
  have hu'' : Ssub.u i b - Ssub.u i a =
      (∫ t in a..b, (Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
          coulombK (Ssub.x i t - Ssub.x j t))) + ∫ t in a..b, Ssub.B i t := by
    rw [hu', intervalIntegral.integral_add hNu hBu]
  -- remainder difference
  have hg : bulkRemainderIntegral B P (e i) (U.erase (e i)) b -
      bulkRemainderIntegral B P (e i) (U.erase (e i)) a =
      ∫ t in a..b, (Ssub.B i t - B.E t (Ssub.x i t)) := by
    rw [bulkRemainderIntegral_sub_eq hP (e i) (U.erase (e i)) ha.1 hab hb.2]
    refine intervalIntegral.integral_congr fun t _ht => ?_
    have h := bulkRemainderIntegrand_eq_subSystemB hP e he U himage i hiU t
    simpa [Ssub, GroupSystem.subSystem] using h
  have hg' : bulkRemainderIntegral B P (e i) (U.erase (e i)) b -
      bulkRemainderIntegral B P (e i) (U.erase (e i)) a =
      (∫ t in a..b, Ssub.B i t) - ∫ t in a..b, B.E t (Ssub.x i t) := by
    rw [hg, intervalIntegral.integral_sub hBu hEu]
  have htarget : ∫ t in a..b,
      ((Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i, coulombK (Ssub.x i t - Ssub.x j t)) +
        B.E t (Ssub.x i t)) =
      (∫ t in a..b, (Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
        coulombK (Ssub.x i t - Ssub.x j t))) + ∫ t in a..b, B.E t (Ssub.x i t) := by
    rw [intervalIntegral.integral_add hNu hEu]
  calc
    (Ssub.u i b - bulkRemainderIntegral B P (e i) (U.erase (e i)) b) -
        (Ssub.u i a - bulkRemainderIntegral B P (e i) (U.erase (e i)) a)
        = (Ssub.u i b - Ssub.u i a) -
            (bulkRemainderIntegral B P (e i) (U.erase (e i)) b -
              bulkRemainderIntegral B P (e i) (U.erase (e i)) a) := by abel
    _ = ((∫ t in a..b, (Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
            coulombK (Ssub.x i t - Ssub.x j t))) + ∫ t in a..b, Ssub.B i t) -
          ((∫ t in a..b, Ssub.B i t) - ∫ t in a..b, B.E t (Ssub.x i t)) := by
          rw [hu'', hg']
    _ = (∫ t in a..b, (Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
            coulombK (Ssub.x i t - Ssub.x j t))) + ∫ t in a..b, B.E t (Ssub.x i t) := by
          abel
    _ = ∫ t in a..b, ((Ssub.N⁻¹ • ∑ j ∈ Ssub.partners i,
            coulombK (Ssub.x i t - Ssub.x j t)) +
          B.E t (Ssub.x i t)) := htarget.symm

lemma subSystem_u_recompose_any {B : VlasovBackground} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P) {m : ℕ}
    (e : Fin m → Fin N) (he : Function.Injective e)
    (U : Finset (Fin N)) (himage : Finset.univ.image e = U)
    (i : Fin m) (hiU : e i ∈ U) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) s) (hb : b ∈ Icc (0 : ℝ) s) :
    ((P.subSystem e he).u i b - bulkRemainderIntegral B P (e i) (U.erase (e i)) b) -
        ((P.subSystem e he).u i a - bulkRemainderIntegral B P (e i) (U.erase (e i)) a)
      = ∫ t in a..b,
          ((P.subSystem e he).N⁻¹ • ∑ j ∈ (P.subSystem e he).partners i,
              coulombK ((P.subSystem e he).x i t - (P.subSystem e he).x j t) +
            B.E t (P.x (e i) t)) := by
  rcases le_total a b with hab | hba
  · exact subSystem_u_recompose hP e he U himage i hiU ha hb hab
  · have h := subSystem_u_recompose hP e he U himage i hiU hb ha hba
    calc
      ((P.subSystem e he).u i b - bulkRemainderIntegral B P (e i) (U.erase (e i)) b) -
          ((P.subSystem e he).u i a - bulkRemainderIntegral B P (e i) (U.erase (e i)) a)
          = -(((P.subSystem e he).u i a -
                bulkRemainderIntegral B P (e i) (U.erase (e i)) a) -
              ((P.subSystem e he).u i b -
                bulkRemainderIntegral B P (e i) (U.erase (e i)) b)) := by abel
      _ = -(∫ t in b..a,
            ((P.subSystem e he).N⁻¹ • ∑ j ∈ (P.subSystem e he).partners i,
                coulombK ((P.subSystem e he).x i t - (P.subSystem e he).x j t) +
              B.E t (P.x (e i) t))) := by rw [h]
      _ = ∫ t in a..b,
            ((P.subSystem e he).N⁻¹ • ∑ j ∈ (P.subSystem e he).partners i,
                coulombK ((P.subSystem e he).x i t - (P.subSystem e he).x j t) +
              B.E t (P.x (e i) t)) := by
          rw [intervalIntegral.integral_symm a b]
          abel

/-- The `O(L)` set of indices `j ≠ i` with `w_{ij} ≥ 1`. -/
lemma card_strongSet_le {N : ℕ} (P : GroupSystem N) (T A₀ Cstar : ℝ)
    (hCstar : 0 ≤ Cstar) (hPN : P.N = (N : ℝ)) (hL : 2 ≤ probeLog N)
    (i : Fin N)
    (harm : bulkArmCondition P T A₀ (Nat.floor (probeLog N)) Cstar)
    (hw0 : ∀ a b, a ≠ b → 0 ≤ bulkWeight P T A₀ a b) :
    ((Finset.univ.filter (fun j : Fin N =>
        j ≠ i ∧ 1 ≤ bulkWeight P T A₀ i j)).card : ℝ)
      ≤ Real.exp (2 * Cstar) * probeLog N := by
  classical
  set Tset : Finset (Fin N) :=
    Finset.univ.filter (fun j : Fin N => j ≠ i ∧ 1 ≤ bulkWeight P T A₀ i j) with hT
  have hsubset : Tset ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_erase]
    exact ⟨(Finset.mem_filter.mp hj).2.1, Finset.mem_univ j⟩
  have hrow := bulkRowSum_bound P T A₀ Cstar hCstar hPN hL i harm hw0
  calc
    ((Tset.card : ℕ) : ℝ) = ∑ j ∈ Tset, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ j ∈ Tset, min 1 (bulkWeight P T A₀ i j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (min_eq_left (Finset.mem_filter.mp hj).2.2).symm
    _ ≤ ∑ j ∈ Finset.univ.erase i, min 1 (bulkWeight P T A₀ i j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
      intro j hj _hjT
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact le_min zero_le_one (hw0 i j (Ne.symm hji))
    _ ≤ Real.exp (2 * Cstar) * probeLog N := hrow

/-- The `O(L^5)` set of indices `j` appearing in `(eq:row2)` with
`w_{ij} W_j ≥ L^{-4}`, where `W_j = w_{j, k(j)}`. -/
lemma card_rowTwoHeavy_le {N : ℕ} (P : GroupSystem N) (T A₀ β Cstar : ℝ)
    (hCstar : 0 ≤ Cstar) (hPN : P.N = (N : ℝ)) (hL : 2 ≤ probeLog N)
    (hβ : 0 < β) (i : Fin N) (k : Fin N → Fin N)
    (hk_ne : ∀ j, k j ≠ j)
    (hk_max : ∀ j l, l ≠ j →
      bulkWeight P T A₀ j l ≤ bulkWeight P T A₀ j (k j))
    (htree : bulkTreeCondition P T A₀ (bulkK0 β))
    (harm : bulkArmCondition P T A₀ (Nat.floor (probeLog N)) Cstar)
    (hw0 : ∀ a b, a ≠ b → 0 ≤ bulkWeight P T A₀ a b) :
    ((Finset.univ.filter (fun j : Fin N =>
        j ≠ i ∧ P.N ^ β < bulkWeight P T A₀ j (k j) ∧ k j ≠ i ∧
          (probeLog N) ^ (-4 : ℝ) ≤
            bulkWeight P T A₀ i j * bulkWeight P T A₀ j (k j))).card : ℝ)
      ≤ (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 := by
  classical
  set L : ℝ := probeLog N with hLdef
  set W : Fin N → ℝ := fun j => bulkWeight P T A₀ j (k j) with hW
  set Tset : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
    j ≠ i ∧ P.N ^ β < W j ∧ k j ≠ i ∧ L ^ (-4 : ℝ) ≤
      bulkWeight P T A₀ i j * W j) with hT
  set Rset : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
    j ≠ i ∧ P.N ^ β < W j ∧ k j ≠ i) with hR
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLm4_le_one : L ^ (-4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hsubset : Tset ⊆ Rset := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ j, ⟨hj'.1, hj'.2.1, hj'.2.2.1⟩⟩
  have hterm : ∀ j ∈ Tset, L ^ (-4 : ℝ) ≤
      min 1 (bulkWeight P T A₀ i j * W j) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact le_min hLm4_le_one hj'.2.2.2
  have hRle : ∑ j ∈ Tset, min 1 (bulkWeight P T A₀ i j * W j) ≤
      ∑ j ∈ Rset, min 1 (bulkWeight P T A₀ i j * W j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
    intro j hjR _hjT
    have hj' := (Finset.mem_filter.mp hjR).2
    have hw1 : 0 ≤ bulkWeight P T A₀ i j := hw0 i j (Ne.symm hj'.1)
    have hw2 : 0 ≤ bulkWeight P T A₀ j (k j) := by
      have : bulkWeight P T A₀ j (k j) = W j := rfl
      rw [this]
      exact hw0 j (k j) (Ne.symm (hk_ne j))
    exact le_min zero_le_one (mul_nonneg hw1 hw2)
  have hrow2 := bulkTwoEdgeRowSum_bound P T A₀ β Cstar hCstar hPN hL hβ
    i k hk_ne hk_max htree harm hw0
  have hsum_const : ∑ j ∈ Tset, L ^ (-4 : ℝ) = (Tset.card : ℝ) * L ^ (-4 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hkey : (Tset.card : ℝ) * L ^ (-4 : ℝ) ≤
      (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * L := by
    calc
      (Tset.card : ℝ) * L ^ (-4 : ℝ) = ∑ j ∈ Tset, L ^ (-4 : ℝ) := hsum_const.symm
      _ ≤ ∑ j ∈ Tset, min 1 (bulkWeight P T A₀ i j * W j) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Rset, min 1 (bulkWeight P T A₀ i j * W j) := hRle
      _ ≤ (bulkK0 β : ℝ) * (Real.exp (2 * Cstar) * probeLog N) := hrow2
      _ = (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * L := by
          rw [← hLdef]; ring
  have hL4 : L ^ (4 : ℕ) * L ^ (-4 : ℝ) = 1 := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_add hLpos]
    norm_num
  calc
    (Tset.card : ℝ) = (Tset.card : ℝ) * (L ^ (4 : ℕ) * L ^ (-4 : ℝ)) := by
      rw [hL4, mul_one]
    _ = ((Tset.card : ℝ) * L ^ (-4 : ℝ)) * L ^ (4 : ℕ) := by ring
    _ ≤ ((bulkK0 β : ℝ) * Real.exp (2 * Cstar) * L) * L ^ (4 : ℕ) := by
      exact mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * L ^ 5 := by ring

end Exceptional

/-! ### Step 2: unions of one or two strong components are test groups -/

section TestGroupConstruction

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}

theorem formsBulkTestGroupOn_prefix_of_remainderBound
    (hP : IsPhysicalSystem B S ω s P)
    {β γ C1 : ℝ} {U : Finset (Fin N)} {s' : ℝ}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (G : SimpleGraph (Fin N))
    (hU : IsUnionOfOneOrTwoStrongComponents G U)
    (hcomp : ∀ j : Fin N,
      (bulkStrongComponent G j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s' →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s' ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) :
    FormsBulkTestGroupOn B P s' (bulkKStar β) U := by
  classical
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0, ht1, hPN, hL0, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  let e : Fin U.card → Fin N := bulkEnum U
  have he : Function.Injective e := bulkEnum_injective U
  have himage : Finset.univ.image e = U := bulkEnum_range U
  have hmem : ∀ i : Fin U.card, e i ∈ U := fun i => bulkEnum_mem U i
  have hm_le : U.card ≤ bulkKStar β := by
    rcases hU with ⟨a, b, hUeq⟩
    have hcard : U.card ≤ 2 * bulkK0 β := by
      rw [hUeq]
      calc
        (bulkStrongComponent G a ∪ bulkStrongComponent G b).card
            ≤ (bulkStrongComponent G a).card + (bulkStrongComponent G b).card :=
              Finset.card_union_le _ _
        _ ≤ bulkK0 β + bulkK0 β := add_le_add (hcomp a) (hcomp b)
        _ = 2 * bulkK0 β := by ring
    simpa [bulkKStar] using hcard
  have hadm : ∀ i : Fin U.card,
      IsBulkAdmissible G (bulkK0 β) (e i) (U.erase (e i)) := by
    intro i
    rcases hU with ⟨a, b, hUeq⟩
    have hiU : e i ∈ bulkStrongComponent G a ∪ bulkStrongComponent G b := by
      rw [← hUeq]
      exact hmem i
    have h := erase_union_mem_admissible G (bulkK0 β) a b hiU hcomp
    simpa [hUeq] using h
  let Ssub : GroupSystem U.card := P.subSystem e he
  let gfun : Fin U.card → ℝ → R3 :=
    fun i t => bulkRemainderIntegral B P (e i) (U.erase (e i)) t
  let ufun : Fin U.card → ℝ → R3 := fun i t => Ssub.u i t - gfun i t
  have hN1 : 1 < N := by omega
  have hN3' : (3 : ℝ) ≤ P.N := by
    rw [hPN]
    exact_mod_cast hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1)
  have hpart_eq : ∀ i : Fin U.card,
      Ssub.partners i =
        Finset.univ.filter (fun j : Fin U.card => Ssub.cls i = Ssub.cls j ∧ i ≠ j) :=
    fun _ => rfl
  let GS : GroupSystem U.card :=
    { t₀ := 0
      t₁ := s'
      ht := hs'0
      N := P.N
      hN := P.hN
      L₀ := B.L0
      hL₀ := B.hL0
      cls := fun i => Ssub.cls i
      x := fun i => Ssub.x i
      v := fun i => Ssub.v i
      u := ufun
      g := gfun
      F := fun i t => B.E t (Ssub.x i t)
      B := fun _ _ => 0
      hx_cont := fun i => by
        have h := Ssub.hx_cont i
        have h' : ContinuousOn (Ssub.x i) (Icc (0 : ℝ) s) := by
          simpa [Ssub, GroupSystem.subSystem, GroupSystem.J, ht0, ht1] using h
        exact h'.mono (Icc_subset_Icc le_rfl hs's)
      hv_cont := fun i => by
        have h := Ssub.hv_cont i
        have h' : ContinuousOn (Ssub.v i) (Icc (0 : ℝ) s) := by
          simpa [Ssub, GroupSystem.subSystem, GroupSystem.J, ht0, ht1] using h
        exact h'.mono (Icc_subset_Icc le_rfl hs's)
      hx_int := fun i a ha b hb => by
        have ha' : a ∈ Icc P.t₀ P.t₁ := by
          rw [ht0, ht1]; exact ⟨ha.1, ha.2.trans hs's⟩
        have hb' : b ∈ Icc P.t₀ P.t₁ := by
          rw [ht0, ht1]; exact ⟨hb.1, hb.2.trans hs's⟩
        exact Ssub.hx_int i a ha' b hb'
      hv_eq := fun i t _ht => by
        change P.v (e i) t = (P.u (e i) t - gfun i t) + gfun i t
        rw [huv]
        abel
      hsep := fun i j hij hne t ht => by
        have ht' : t ∈ Icc P.t₀ P.t₁ := by
          rw [ht0, ht1]; exact ⟨ht.1, ht.2.trans hs's⟩
        exact Ssub.hsep i j hij hne t ht'
      hF_int := fun i => by
        have h := intervalIntegrable_bulkE (B := B) (S := S) (ω := ω) (s := s)
          (P := P) hP (e i)
        have hsub : uIcc (0 : ℝ) s' ⊆ uIcc (0 : ℝ) s :=
          uIcc_subset_uIcc left_mem_uIcc (by
            rw [uIcc_of_le hs0]
            exact ⟨hs'0, hs's⟩)
        simpa [Ssub, GroupSystem.subSystem] using h.mono_set hsub
      hB_int := fun i => by
        simpa using (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := s')
          (c := (0 : R3)))
      hF_lip := fun i j t ht => by
        exact B.hE_lip t ⟨ht.1, ht.2.trans (le_trans hs's hsT)⟩
          (Ssub.x i t) (Ssub.x j t)
      hu_int := by
        intro i a ha b hb
        have haI : a ∈ Icc (0 : ℝ) s := ⟨ha.1, ha.2.trans hs's⟩
        have hbI : b ∈ Icc (0 : ℝ) s := ⟨hb.1, hb.2.trans hs's⟩
        have h := subSystem_u_recompose_any hP e he U himage i (hmem i) haI hbI
        simpa [Ssub, GroupSystem.subSystem, GroupSystem.partners, ufun, gfun] using h }
  let TG0 : TestGroup U.card :=
    { toGroupSystem := GS
      ht₀ := rfl
      s_le_one := le_trans hs's (le_trans hsT B.hT_le_one)
      hN3 := hN3'
      G := 1
      hG := zero_le_one
      C₀ := B.C0
      hC₀ := lt_of_lt_of_le zero_lt_one B.hC0
      Emax := B.Emax
      hEmax := B.hEmax
      hB_zero := fun i t => rfl
      hF_bound := fun i t ht => by
        exact B.hE_bound t ⟨ht.1, ht.2.trans (le_trans hs's hsT)⟩ (Ssub.x i t)
      hg_bound := fun i t ht => by
        have hb := hrem (e i) (U.erase (e i)) (hadm i) t ht.1 ht.2
        have hmono : bulkRho N γ t ≤ bulkRho N γ s' := bulkRho_le_of_le hN1 ht.2
        have hcoef : 0 ≤ C1 * probeLog N * Real.sqrt (probeH N) := by
          have hL : 0 ≤ probeLog N := (probeLog_pos hN1).le
          have hh : 0 ≤ Real.sqrt (probeH N) := Real.sqrt_nonneg _
          positivity
        have hle : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t ≤
            C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s' :=
          mul_le_mul_of_nonneg_left hmono hcoef
        have hfin := le_trans hle hsmall
        have hb' : ‖gfun i t‖ ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
          le_trans hb hfin
        simpa [GS, gfun, hPN] using hb'
      hinit_xv := fun i => by
        have hx : GS.x i 0 = (S.Z (e i) ω).1 := by
          simp [GS, Ssub, GroupSystem.subSystem, hx0]
        have hv : GS.v i 0 = (S.Z (e i) ω).2 := by
          simp [GS, Ssub, GroupSystem.subSystem, hv0]
        rw [hx, hv]
        exact hSupport (e i)
      hinit_sep := fun i j _hcls hij => by
        have heij : e i ≠ e j := fun h => hij (he h)
        have hdist := hSep0 (e i) (e j) heij
        have hx : GS.x i 0 = (S.Z (e i) ω).1 := by
          simp [GS, Ssub, GroupSystem.subSystem, hx0]
        have hx' : GS.x j 0 = (S.Z (e j) ω).1 := by
          simp [GS, Ssub, GroupSystem.subSystem, hx0]
        rw [hx, hx']
        refine le_trans ?_ hdist
        have hC0 : (1 : ℝ) ≤ B.C0 := B.hC0
        have : (B.C0 * (N : ℝ))⁻¹ ≤ ((N : ℝ))⁻¹ := by
          exact inv_anti₀ hNpos (by nlinarith [hC0, hNpos])
        simpa [GS, one_div, hPN] using this }
  let TG : TestGroup U.card :=
    TG0.relabel (fun _ => 0) (by
      intro i j
      simp [TG0, GS, Ssub, GroupSystem.subSystem, hcls])
  refine ⟨U.card, e, TG, he, hm_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := (bulkEnum_mem_iff U x).mp hx
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (bulkEnum_mem_iff U (e i)).mpr ⟨i, rfl⟩
  · simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]
  · simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]
  · simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]
  · simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]
  · simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]
  · simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]
  · simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]
  · simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]
  · intro i t _ht
    simp [TG, TG0, GS, Ssub, GroupSystem.subSystem, gfun]
  · intro i t _ht
    simp [TG, TG0, GS, Ssub, GroupSystem.subSystem, gfun]
  · intro i t _ht
    simp [TG, TG0, GS, Ssub, GroupSystem.subSystem, gfun]
  · intro i t
    simp [TG, TG0, GS, Ssub, GroupSystem.subSystem]

/-- The special case of `formsBulkTestGroupOn_prefix_of_remainderBound` with the full
horizon `s` and the strong graph computed from `P`. -/
theorem formsBulkTestGroupOn_of_remainderBound
    (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C1 : ℝ} {U : Finset (Fin N)}
    (hN3 : 3 ≤ N)
    (hU : IsUnionOfOneOrTwoStrongComponents
      (bulkStrongGraph P B.T A₀ β) U)
    (hcomp : ∀ j : Fin N,
      (bulkStrongComponent (bulkStrongGraph P B.T A₀ β) j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible (bulkStrongGraph P B.T A₀ β) (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) :
    FormsBulkTestGroupOn B P s (bulkKStar β) U :=
  formsBulkTestGroupOn_prefix_of_remainderBound (s' := s)
    hP hN3 (isPhysical_facts hP).1 le_rfl (bulkStrongGraph P B.T A₀ β) hU hcomp hC1 hrem hsmall
    hSupport hSep0

end TestGroupConstruction

/-! ### Step 2: the strong-impulse bound from the trace bounds -/

section StrongImpulse

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}

/-- The strong neighbours of `j` in a graph `G`. -/
noncomputable def bulkStrongNeighbors {N : ℕ} (G : SimpleGraph (Fin N)) (j : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun l => G.Adj j l)

/-- Uniform trace-bound constant depending only on `(B, β)`. -/
noncomputable def bulkTraceConst (B : VlasovBackground) (β : ℝ) : ℝ :=
  Classical.choose (trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)

lemma bulkTraceConst_pos (B : VlasovBackground) (β : ℝ) : 0 < bulkTraceConst B β :=
  (Classical.choose_spec (trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)).1

/-- Step 2: for every `j`, the norm of the accumulated strong force has a bound
`C √(A₀ L W_j / N)`, where `W_j` is the maximal pair weight incident to `j`. -/
theorem exists_bulkStrongImpulseBound
    (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C1 : ℝ} {G : SimpleGraph (Fin N)} {s' : ℝ}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s' →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s' ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hβ : 0 < β) (hA₀ : 0 < A₀)
    (kmax : Fin N → Fin N) (hk_ne : ∀ j, kmax j ≠ j)
    (hk_max : ∀ j l, l ≠ j →
      bulkWeight P B.T A₀ j l ≤ bulkWeight P B.T A₀ j (kmax j)) :
    ∀ (j : Fin N) (t : ℝ), t ∈ Icc (0 : ℝ) s' →
      ‖∫ u in (0 : ℝ)..t, ∑ l ∈ bulkStrongNeighbors G j,
          bulkPairForce P j l u‖ ≤
        ((bulkK0 β : ℝ) * bulkTraceConst B β) * Real.sqrt (A₀ * probeLog N *
          bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) := by
  classical
  set Ct : ℝ := bulkTraceConst B β
  have hCtpos : 0 < Ct := bulkTraceConst_pos B β
  have htrace := (Classical.choose_spec (trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)).2
  intro j t ht
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0P, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  have hUj : IsUnionOfOneOrTwoStrongComponents G (bulkStrongComponent G j) := by
    refine ⟨j, j, ?_⟩
    ext x
    simp
  obtain ⟨m, e, TG, he, hmle, hmem, hTGt0, hTGt1, hTGN, hTGL0, hTGC0,
    hTGEmax, hTGG, hTGcls, hxagree, hvagree, hgagree, hFagree⟩ :=
    formsBulkTestGroupOn_prefix_of_remainderBound (s' := s') (U := bulkStrongComponent G j)
      (β := β) (γ := γ) (C1 := C1) hP hN3 hs'0 hs's G hUj hcomp hC1 hrem hsmall
      hSupport hSep0
  have hjU : j ∈ bulkStrongComponent G j := by
    simp [bulkStrongComponent]
  obtain ⟨a, hea⟩ := (hmem j).mp hjU
  have hN3TG : (3 : ℝ) ≤ TG.N := by
    rw [hTGN, hPN]
    exact_mod_cast hN3
  have hTGJ : TG.J = Icc (0 : ℝ) s' := by
    rw [GroupSystem.J, hTGt0, hTGt1]
  have hTGt_le_T : TG.t₁ ≤ B.T := by
    rw [hTGt1]
    exact le_trans hs's hsT
  have hTGct : TG.L₀ = B.L0 := hTGL0
  have hTGc0 : TG.C₀ = B.C0 := hTGC0
  have hTGg : TG.G = 1 := hTGG
  have hTGem : TG.Emax = B.Emax := hTGEmax
  have hPn : P.N = (N : ℝ) := hPN
  have hsqrt_nonneg : 0 ≤ Real.sqrt (A₀ * probeLog N *
      bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) := Real.sqrt_nonneg _
  -- pointwise strong-pair bounds
  have hpair : ∀ l ∈ bulkStrongNeighbors G j,
      P.I_int j l (Icc (0 : ℝ) t) ≤
        Ct * Real.sqrt (A₀ * probeLog N *
          bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) := by
    intro l hl
    have hAdj : G.Adj j l := by
      have := hl
      simp only [bulkStrongNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hjl : j ≠ l := G.ne_of_adj hAdj
    have hlU : l ∈ bulkStrongComponent G j := by
      rw [mem_bulkStrongComponent]
      exact SimpleGraph.Adj.reachable hAdj
    obtain ⟨b, heb⟩ := (hmem l).mp hlU
    have hsimTG : TG.sim a b := by
      refine ⟨?_, ?_⟩
      · simp [hTGcls]
      · intro h
        apply hjl
        rw [← hea, ← heb, h]
    have htrace_pair := htrace m hmle TG hTGct hTGg hTGc0 hTGem
      (T := B.T) (A₀ := A₀) B.hT hTGt_le_T hA₀ hsimTG
    have htraceI := htrace_pair.2
    -- compare the total weights of `TG` and `P`
    have hx1 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).x a u = P.x j u := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
      have h := hxagree a u hu'
      rw [h, hea]
    have hx2 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).x b u = P.x l u := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
      have h := hxagree b u hu'
      rw [h, heb]
    have hv1 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).v a u = P.v j u := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
      have h := hvagree a u hu'
      rw [h, hea]
    have hv2 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).v b u = P.v l u := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
      have h := hvagree b u hu'
      rw [h, heb]
    have hsimP : P.sim j l := ⟨by simp [hcls], hjl⟩
    have hsepP : ∀ u ∈ Icc (0 : ℝ) P.t₁, 0 < P.r j l u := by
      intro u hu
      have h := P.hsep j l (by simp [hcls]) hjl u ?_
      · exact h
      · rw [ht0P]; exact hu
    have hWle : TG.totalWeight a b B.T A₀ ≤ bulkWeight P B.T A₀ j l := by
      have h := GroupSystem.totalWeight_le_of_agree (S₁ := TG.toGroupSystem) (S₂ := P)
        (i₁ := a) (j₁ := b) (i₂ := j) (j₂ := l)
        hTGN hx1 hx2 hv1 hv2 hTGt0 ht0P (by rw [hTGt1, ht1P]; exact hs's)
        hN3TG B.T A₀ B.hT hA₀ hsimTG hsimP hsepP
      simpa [bulkWeight] using h
    have hWj : bulkWeight P B.T A₀ j l ≤ bulkWeight P B.T A₀ j (kmax j) :=
      hk_max j l (Ne.symm hjl)
    -- use monotonicity of `I_int` and the trace bound
    have ht_le_s' : t ≤ s' := ht.2
    have hIleTG : P.I_int j l (Icc (0 : ℝ) t) ≤ TG.I_int a b TG.J := by
      have hPt : P.I_int j l (Icc (0 : ℝ) t) =
          TG.toGroupSystem.I_int a b (Icc (0 : ℝ) t) := by
        change P.N⁻¹ * ∫ u in Icc (0 : ℝ) t, (P.r j l u ^ 2)⁻¹ =
          TG.N⁻¹ * ∫ u in Icc (0 : ℝ) t, (TG.r a b u ^ 2)⁻¹
        rw [hTGN]
        congr 1
        refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
        have hu' : u ∈ Icc (0 : ℝ) s' := ⟨hu.1, le_trans hu.2 ht_le_s'⟩
        have h1 := hxagree a u hu'
        have h2 := hxagree b u hu'
        have hr_eq : P.r j l u = TG.r a b u := by
          unfold GroupSystem.r
          rw [hea] at h1
          rw [heb] at h2
          rw [← h1, ← h2]
        rw [hr_eq]
      rw [hPt]
      change TG.toGroupSystem.I_int a b (Icc (0 : ℝ) t) ≤
        TG.toGroupSystem.I_int a b TG.J
      have hsepTG : ∀ u ∈ Icc (0 : ℝ) TG.t₁, 0 < TG.r a b u := by
        intro u hu
        exact TG.hsep a b hsimTG.1 hsimTG.2 u (by
          simpa [GroupSystem.J, hTGt0] using hu)
      have hIcc := GroupSystem.I_int_Icc_le_J (TG.toGroupSystem) a b hTGt0 hsepTG
        ht.1 (by rw [hTGt1]; exact ht_le_s')
      simpa [hTGJ] using hIcc
    have hI_trace : TG.I_int a b TG.J ≤
        Ct * Real.sqrt (A₀ * Real.log TG.N * TG.totalWeight a b B.T A₀ / TG.N) := htraceI
    have hlogTG : Real.log TG.N = probeLog N := by rw [hTGN, hPN]; rfl
    have htotal_nonneg : 0 ≤ TG.totalWeight a b B.T A₀ := by
      have hsim := hsimTG
      exact totalWeight_nonneg TG hsim B.hT hA₀
    have hbulk_nonneg : 0 ≤ bulkWeight P B.T A₀ j l :=
      bulkWeight_nonneg_of_physical (B := B) (S := S) (ω := ω) (s := s) (P := P)
        hP hA₀ hN3 j l hjl
    have hWj_nonneg : 0 ≤ bulkWeight P B.T A₀ j (kmax j) :=
      bulkWeight_nonneg_of_physical (B := B) (S := S) (ω := ω) (s := s) (P := P)
        hP hA₀ hN3 j (kmax j) (Ne.symm (hk_ne j))
    have hsqrt_le : Real.sqrt (A₀ * Real.log TG.N * TG.totalWeight a b B.T A₀ / TG.N) ≤
        Real.sqrt (A₀ * probeLog N *
          bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hlogTG, hTGN, hPN]
      have h1 : A₀ * probeLog N * TG.totalWeight a b B.T A₀ / (N : ℝ) ≤
          A₀ * probeLog N * bulkWeight P B.T A₀ j (kmax j) / (N : ℝ) := by
        have hlogpos : 0 ≤ probeLog N := (by
          exact le_of_lt (probeLog_pos (by omega : 1 < N)))
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one (by omega : 1 < N))
        have hmul : A₀ * probeLog N * TG.totalWeight a b B.T A₀ ≤
            A₀ * probeLog N * bulkWeight P B.T A₀ j (kmax j) := by
          have hcoef : 0 ≤ A₀ * probeLog N := mul_nonneg (le_of_lt hA₀) hlogpos
          exact mul_le_mul_of_nonneg_left (le_trans hWle hWj) hcoef
        exact div_le_div_of_nonneg_right hmul hNpos.le
      exact h1
    have hCt_sqrt := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hCtpos)
    linarith [hIleTG, hI_trace, hCt_sqrt]
  have hjA : j ∉ bulkStrongNeighbors G j := by
    simp [bulkStrongNeighbors]
  have hI_sum := norm_integral_bulkPairForce_sum_le hP j (bulkStrongNeighbors G j)
    hjA ht.1 (le_trans ht.2 hs's)
  have hsum_le : (∑ l ∈ bulkStrongNeighbors G j, P.I_int j l (Icc (0 : ℝ) t)) ≤
      ∑ l ∈ bulkStrongNeighbors G j, Ct * Real.sqrt (A₀ * probeLog N *
        bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) :=
    Finset.sum_le_sum hpair
  have hAsub : bulkStrongNeighbors G j ⊆ bulkStrongComponent G j := by
    intro l hl
    have hAdj : G.Adj j l := by
      have := hl
      simp only [bulkStrongNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    rw [mem_bulkStrongComponent]
    exact SimpleGraph.Adj.reachable hAdj
  have hcardA : (bulkStrongNeighbors G j).card ≤ bulkK0 β :=
    le_trans (Finset.card_le_card hAsub) (hcomp j)
  have hsum_const : (∑ l ∈ bulkStrongNeighbors G j, Ct * Real.sqrt (A₀ * probeLog N *
        bulkWeight P B.T A₀ j (kmax j) / (N : ℝ))) =
      ((bulkStrongNeighbors G j).card : ℝ) *
        (Ct * Real.sqrt (A₀ * probeLog N *
          bulkWeight P B.T A₀ j (kmax j) / (N : ℝ))) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hfactor_nonneg : 0 ≤ Ct * Real.sqrt (A₀ * probeLog N *
      bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) :=
    mul_nonneg (le_of_lt hCtpos) hsqrt_nonneg
  have hcard_le : ((bulkStrongNeighbors G j).card : ℝ) ≤ (bulkK0 β : ℝ) := by
    exact_mod_cast hcardA
  have hfinal : ((bulkStrongNeighbors G j).card : ℝ) *
        (Ct * Real.sqrt (A₀ * probeLog N *
          bulkWeight P B.T A₀ j (kmax j) / (N : ℝ))) ≤
      ((bulkK0 β : ℝ) * Ct) * Real.sqrt (A₀ * probeLog N *
        bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) := by
    calc
      ((bulkStrongNeighbors G j).card : ℝ) *
          (Ct * Real.sqrt (A₀ * probeLog N *
            bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)))
          ≤ (bulkK0 β : ℝ) * (Ct * Real.sqrt (A₀ * probeLog N *
              bulkWeight P B.T A₀ j (kmax j) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le hfactor_nonneg
      _ = ((bulkK0 β : ℝ) * Ct) * Real.sqrt (A₀ * probeLog N *
            bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) := by ring
  calc
    ‖∫ u in (0 : ℝ)..t, ∑ l ∈ bulkStrongNeighbors G j,
        bulkPairForce P j l u‖
        ≤ ∑ l ∈ bulkStrongNeighbors G j, P.I_int j l (Icc (0 : ℝ) t) := hI_sum
    _ ≤ ∑ l ∈ bulkStrongNeighbors G j, Ct * Real.sqrt (A₀ * probeLog N *
          bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) := hsum_le
    _ = ((bulkStrongNeighbors G j).card : ℝ) *
          (Ct * Real.sqrt (A₀ * probeLog N *
            bulkWeight P B.T A₀ j (kmax j) / (N : ℝ))) := hsum_const
    _ ≤ ((bulkK0 β : ℝ) * Ct) * Real.sqrt (A₀ * probeLog N *
          bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) := hfinal

lemma isBulkAdmissible_bulkStrongNeighbors {k : ℕ} (G : SimpleGraph (Fin k))
    (β : ℝ) (hβ : 0 < β)
    (hcomp : ∀ j : Fin k, (bulkStrongComponent G j).card ≤ bulkK0 β) (j : Fin k) :
    IsBulkAdmissible G (bulkK0 β) j (bulkStrongNeighbors G j) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp [bulkStrongNeighbors]
  · intro l hl
    simp only [bulkStrongNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hl
  · have hAsub : bulkStrongNeighbors G j ⊆ bulkStrongComponent G j := by
      intro l hl
      have hAdj : G.Adj j l := by
        have := hl
        simp only [bulkStrongNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      rw [mem_bulkStrongComponent]
      exact SimpleGraph.Adj.reachable hAdj
    have hcardA : (bulkStrongNeighbors G j).card ≤ bulkK0 β :=
      le_trans (Finset.card_le_card hAsub) (hcomp j)
    have hK0 : 1 ≤ bulkK0 β := one_le_bulkK0 hβ
    omega

/-- **Step 2:** the trajectory shift `(eq:shift)`, with the remainder bound and the
strong-impulse bound supplied by the trace bounds. -/
theorem bulk_shift_estimate
    (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C1 : ℝ} {G : SimpleGraph (Fin N)} {s' : ℝ}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s' →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s' ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hβ : 0 < β) (hA₀ : 0 < A₀)
    (kmax : Fin N → Fin N) (hk_ne : ∀ j, kmax j ≠ j)
    (hk_max : ∀ j l, l ≠ j →
      bulkWeight P B.T A₀ j l ≤ bulkWeight P B.T A₀ j (kmax j)) :
    ∃ Cshift : ℝ, 0 ≤ Cshift ∧
      ∀ (j : Fin N) (t : ℝ), t ∈ Icc (0 : ℝ) s' →
        ‖P.x j t - S.Y j t ω‖ ≤
          (1 + B.L0 * Real.exp B.L0) *
            (C1 * probeLog N * Real.sqrt (probeH N) * probeH N * bulkRho N γ t +
              Cshift * Real.sqrt (A₀ * probeLog N *
                bulkWeight P B.T A₀ j (kmax j) / (N : ℝ))) := by
  classical
  have hCimp :=
    exists_bulkStrongImpulseBound (B := B) (N := N) (Ω := Ω) (S := S) (ω := ω)
      (s := s) (P := P) hP hN3 hs'0 hs's hcomp hC1 hrem hsmall hSupport hSep0
      hβ hA₀ kmax hk_ne hk_max
  let Cimp : ℝ := (bulkK0 β : ℝ) * bulkTraceConst B β
  have hCimp_nn : 0 ≤ Cimp := mul_nonneg (Nat.cast_nonneg _) (bulkTraceConst_pos B β).le
  refine ⟨Cimp, hCimp_nn, ?_⟩
  intro j t ht
  have hs'1 : s' ≤ 1 :=
    le_trans hs's (le_trans (isPhysical_facts hP).2.1 B.hT_le_one)
  have hN1 : 1 < N := by omega
  have hAdm : IsBulkAdmissible G (bulkK0 β) j (bulkStrongNeighbors G j) :=
    isBulkAdmissible_bulkStrongNeighbors G β hβ hcomp j
  have hshift := bulk_shift_bound_of_remainder_and_impulse
    (B := B) (N := N) (Ω := Ω) (S := S) (ω := ω) (s := s) (P := P)
    hP j (bulkStrongNeighbors G j) hAdm.1 (γ := γ) (s' := s')
    (Cg := C1 * probeLog N * Real.sqrt (probeH N))
    (Δ := Cimp * Real.sqrt (A₀ * probeLog N *
      bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)))
    hN1 hs'0 hs's hs'1
    (by
      have hL : 0 ≤ probeLog N := (probeLog_pos hN1).le
      have hh : 0 ≤ Real.sqrt (probeH N) := Real.sqrt_nonneg _
      positivity)
    (mul_nonneg hCimp_nn (Real.sqrt_nonneg _))
    (fun t ht => hrem j (bulkStrongNeighbors G j) hAdm t ht.1 ht.2)
    (fun t ht => hCimp j t ht)
  exact hshift t ht

/-- The refined shift estimate with the paper's indicator `1_{W_j > N^β}`.  When
`W_j ≤ N^β` the strong-neighbour set is empty (provided `G` is contained in the strong
graph), so the strong-impulse term vanishes. -/
theorem bulk_shift_estimate_indicator
    (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C1 : ℝ} {G : SimpleGraph (Fin N)} {s' : ℝ}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s' →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s' ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hβ : 0 < β) (hA₀ : 0 < A₀)
    (kmax : Fin N → Fin N) (hk_ne : ∀ j, kmax j ≠ j)
    (hk_max : ∀ j l, l ≠ j →
      bulkWeight P B.T A₀ j l ≤ bulkWeight P B.T A₀ j (kmax j))
    (hG : ∀ j l : Fin N, G.Adj j l →
      P.N ^ β < bulkWeight P B.T A₀ j l) :
    ∀ (j : Fin N) (t : ℝ), t ∈ Icc (0 : ℝ) s' →
      ‖P.x j t - S.Y j t ω‖ ≤
        (1 + B.L0 * Real.exp B.L0) *
          (C1 * probeLog N * Real.sqrt (probeH N) * probeH N * bulkRho N γ t +
            ((bulkK0 β : ℝ) * bulkTraceConst B β) *
              (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
                Real.sqrt (A₀ * probeLog N *
                  bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) else 0)) := by
  classical
  have hCimp :=
    exists_bulkStrongImpulseBound (B := B) (N := N) (Ω := Ω) (S := S) (ω := ω)
      (s := s) (P := P) hP hN3 hs'0 hs's hcomp hC1 hrem hsmall hSupport hSep0
      hβ hA₀ kmax hk_ne hk_max
  let Cimp : ℝ := (bulkK0 β : ℝ) * bulkTraceConst B β
  have hCimp_nn : 0 ≤ Cimp := mul_nonneg (Nat.cast_nonneg _) (bulkTraceConst_pos B β).le
  intro j t ht
  have hs'1 : s' ≤ 1 :=
    le_trans hs's (le_trans (isPhysical_facts hP).2.1 B.hT_le_one)
  have hN1 : 1 < N := by omega
  have hAdm : IsBulkAdmissible G (bulkK0 β) j (bulkStrongNeighbors G j) :=
    isBulkAdmissible_bulkStrongNeighbors G β hβ hcomp j
  let W : ℝ := bulkWeight P B.T A₀ j (kmax j)
  by_cases hW : P.N ^ β < W
  · have hshift := bulk_shift_bound_of_remainder_and_impulse
      (B := B) (N := N) (Ω := Ω) (S := S) (ω := ω) (s := s) (P := P)
      hP j (bulkStrongNeighbors G j) hAdm.1 (γ := γ) (s' := s')
      (Cg := C1 * probeLog N * Real.sqrt (probeH N))
      (Δ := Cimp * Real.sqrt (A₀ * probeLog N * W / (N : ℝ)))
      hN1 hs'0 hs's hs'1
      (by
        have hL : 0 ≤ probeLog N := (probeLog_pos hN1).le
        have hh : 0 ≤ Real.sqrt (probeH N) := Real.sqrt_nonneg _
        positivity)
      (mul_nonneg hCimp_nn (Real.sqrt_nonneg _))
      (fun u hu => hrem j (bulkStrongNeighbors G j) hAdm u hu.1 hu.2)
      (fun u hu => hCimp j u hu)
    have h := hshift t ht
    simp only [hW, if_true, W] at h ⊢
    simpa [W] using h
  · have hWle : W ≤ P.N ^ β := le_of_not_gt hW
    have hEmpty : bulkStrongNeighbors G j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      have hAdj : G.Adj j l := by
        have := hl
        simp only [bulkStrongNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      have hstr := hG j l hAdj
      have hle : bulkWeight P B.T A₀ j l ≤ W :=
        hk_max j l (Ne.symm (G.ne_of_adj hAdj))
      have hlt : P.N ^ β < W := lt_of_lt_of_le hstr hle
      exact (not_lt.mpr hWle) hlt
    have himp0 : ∀ u ∈ Icc (0 : ℝ) s',
        ‖∫ v in (0 : ℝ)..u, ∑ l ∈ bulkStrongNeighbors G j,
            bulkPairForce P j l v‖ ≤ 0 := by
      intro u _hu
      rw [hEmpty]
      simp
    have hshift := bulk_shift_bound_of_remainder_and_impulse
      (B := B) (N := N) (Ω := Ω) (S := S) (ω := ω) (s := s) (P := P)
      hP j (bulkStrongNeighbors G j) hAdm.1 (γ := γ) (s' := s')
      (Cg := C1 * probeLog N * Real.sqrt (probeH N)) (Δ := 0)
      hN1 hs'0 hs's hs'1
      (by
        have hL : 0 ≤ probeLog N := (probeLog_pos hN1).le
        have hh : 0 ≤ Real.sqrt (probeH N) := Real.sqrt_nonneg _
        positivity)
      le_rfl
      (fun u hu => hrem j (bulkStrongNeighbors G j) hAdm u hu.1 hu.2)
      himp0
    have h := hshift t ht
    have hW' : ¬ P.N ^ β < bulkWeight P B.T A₀ j (kmax j) := by
      simpa [W] using hW
    simp only [hW', if_false, add_zero]
    simpa [W] using h

/-- A uniform pairwise trace bound: for every distinct pair `(i, j)`, the pair impulse
on `[0,t] ⊆ [0,s']` is at most `C √(A₀ L w_{ij}/N)`. -/
theorem exists_pairTraceBound
    (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C1 : ℝ} {G : SimpleGraph (Fin N)} {s' : ℝ}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s' →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s' ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hA₀ : 0 < A₀) :
    ∀ (i j : Fin N), i ≠ j → ∀ t : ℝ, t ∈ Icc (0 : ℝ) s' →
      P.I_int i j (Icc (0 : ℝ) t) ≤
        bulkTraceConst B β * Real.sqrt (A₀ * probeLog N *
          bulkWeight P B.T A₀ i j / (N : ℝ)) := by
  classical
  set Ct : ℝ := bulkTraceConst B β
  have hCtpos : 0 < Ct := bulkTraceConst_pos B β
  have htrace := (Classical.choose_spec (trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)).2
  intro i j hij t ht
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0P, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  let U : Finset (Fin N) := bulkStrongComponent G i ∪ bulkStrongComponent G j
  have hU : IsUnionOfOneOrTwoStrongComponents G U := ⟨i, j, rfl⟩
  obtain ⟨m, e, TG, he, hmle, hmem, hTGt0, hTGt1, hTGN, hTGL0, hTGC0,
    hTGEmax, hTGG, hTGcls, hxagree, hvagree, hgagree, hFagree⟩ :=
    formsBulkTestGroupOn_prefix_of_remainderBound (s' := s') (U := U)
      (β := β) (γ := γ) (C1 := C1) hP hN3 hs'0 hs's G hU hcomp hC1 hrem hsmall
      hSupport hSep0
  have hiU : i ∈ U := by
    refine Finset.mem_union_left _ ?_
    simp [bulkStrongComponent]
  have hjU : j ∈ U := by
    refine Finset.mem_union_right _ ?_
    simp [bulkStrongComponent]
  obtain ⟨a, hea⟩ := (hmem i).mp hiU
  obtain ⟨b, heb⟩ := (hmem j).mp hjU
  have hN3TG : (3 : ℝ) ≤ TG.N := by
    rw [hTGN, hPN]
    exact_mod_cast hN3
  have hTGJ : TG.J = Icc (0 : ℝ) s' := by
    rw [GroupSystem.J, hTGt0, hTGt1]
  have hTGt_le_T : TG.t₁ ≤ B.T := by
    rw [hTGt1]
    exact le_trans hs's hsT
  have hsimTG : TG.sim a b := by
    refine ⟨?_, ?_⟩
    · simp [hTGcls]
    · intro h
      apply hij
      rw [← hea, ← heb, h]
  have hsimP : P.sim i j := ⟨by simp [hcls], hij⟩
  have hsepP : ∀ u ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j u := by
    intro u hu
    have h := P.hsep i j (by simp [hcls]) hij u ?_
    · exact h
    · rw [ht0P]; exact hu
  have htrace_pair := htrace m hmle TG hTGL0 hTGG hTGC0 hTGEmax
    (T := B.T) (A₀ := A₀) B.hT hTGt_le_T hA₀ hsimTG
  have htraceI := htrace_pair.2
  have hx1 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).x a u = P.x i u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
    have h := hxagree a u hu'
    rw [h, hea]
  have hx2 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).x b u = P.x j u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
    have h := hxagree b u hu'
    rw [h, heb]
  have hv1 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).v a u = P.v i u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
    have h := hvagree a u hu'
    rw [h, hea]
  have hv2 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).v b u = P.v j u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
    have h := hvagree b u hu'
    rw [h, heb]
  have hWle : TG.totalWeight a b B.T A₀ ≤ bulkWeight P B.T A₀ i j := by
    have h := GroupSystem.totalWeight_le_of_agree (S₁ := TG.toGroupSystem) (S₂ := P)
      (i₁ := a) (j₁ := b) (i₂ := i) (j₂ := j)
      hTGN hx1 hx2 hv1 hv2 hTGt0 ht0P (by rw [hTGt1, ht1P]; exact hs's)
      hN3TG B.T A₀ B.hT hA₀ hsimTG hsimP hsepP
    simpa [bulkWeight] using h
  have ht_le_s' : t ≤ s' := ht.2
  have hIle : P.I_int i j (Icc (0 : ℝ) t) ≤ TG.I_int a b TG.J := by
    have hPt : P.I_int i j (Icc (0 : ℝ) t) =
        TG.toGroupSystem.I_int a b (Icc (0 : ℝ) t) := by
      change P.N⁻¹ * ∫ u in Icc (0 : ℝ) t, (P.r i j u ^ 2)⁻¹ =
        TG.N⁻¹ * ∫ u in Icc (0 : ℝ) t, (TG.r a b u ^ 2)⁻¹
      rw [hTGN]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have hu' : u ∈ Icc (0 : ℝ) s' := ⟨hu.1, le_trans hu.2 ht_le_s'⟩
      have h1 := hxagree a u hu'
      have h2 := hxagree b u hu'
      have hr_eq : P.r i j u = TG.r a b u := by
        unfold GroupSystem.r
        rw [hea] at h1
        rw [heb] at h2
        rw [← h1, ← h2]
      rw [hr_eq]
    rw [hPt]
    change TG.toGroupSystem.I_int a b (Icc (0 : ℝ) t) ≤
      TG.toGroupSystem.I_int a b TG.J
    have hsepTG : ∀ u ∈ Icc (0 : ℝ) TG.t₁, 0 < TG.r a b u := by
      intro u hu
      exact TG.hsep a b hsimTG.1 hsimTG.2 u (by
        simpa [GroupSystem.J, hTGt0] using hu)
    have hIcc := GroupSystem.I_int_Icc_le_J (TG.toGroupSystem) a b hTGt0 hsepTG
      ht.1 (by rw [hTGt1]; exact ht_le_s')
    simpa [hTGJ] using hIcc
  have hI_trace : TG.I_int a b TG.J ≤
      Ct * Real.sqrt (A₀ * Real.log TG.N * TG.totalWeight a b B.T A₀ / TG.N) := htraceI
  have hlogTG : Real.log TG.N = probeLog N := by rw [hTGN, hPN]; rfl
  have htotal_nonneg : 0 ≤ TG.totalWeight a b B.T A₀ :=
    totalWeight_nonneg TG hsimTG B.hT hA₀
  have hbulk_nonneg : 0 ≤ bulkWeight P B.T A₀ i j :=
    bulkWeight_nonneg_of_physical (B := B) (S := S) (ω := ω) (s := s) (P := P)
      hP hA₀ hN3 i j hij
  have hsqrt_le : Real.sqrt (A₀ * Real.log TG.N * TG.totalWeight a b B.T A₀ / TG.N) ≤
      Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ i j / (N : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [hlogTG, hTGN, hPN]
    have hN1 : 1 < N := by omega
    have hlogpos : 0 ≤ probeLog N := (probeLog_pos hN1).le
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1)
    have hcoef : 0 ≤ A₀ * probeLog N := mul_nonneg hA₀.le hlogpos
    have hmul : A₀ * probeLog N * TG.totalWeight a b B.T A₀ ≤
        A₀ * probeLog N * bulkWeight P B.T A₀ i j :=
      mul_le_mul_of_nonneg_left hWle hcoef
    exact div_le_div_of_nonneg_right hmul hNpos.le
  have hCt_sqrt := mul_le_mul_of_nonneg_left hsqrt_le hCtpos.le
  linarith [hIle, hI_trace, hCt_sqrt]

theorem exists_pairTraceInvBound
    (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C1 : ℝ} {G : SimpleGraph (Fin N)} {s' : ℝ}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s' →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s' ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hA₀ : 0 < A₀) :
    ∀ (i j : Fin N), i ≠ j → ∀ t : ℝ, t ∈ Icc (0 : ℝ) s' →
      (P.r i j t)⁻¹ ≤ Real.sqrt (bulkTraceConst B β) * Real.sqrt (A₀ * (N : ℝ) * probeLog N *
        bulkWeight P B.T A₀ i j) := by
  classical
  set Ct : ℝ := bulkTraceConst B β
  have hCtpos : 0 < Ct := bulkTraceConst_pos B β
  have htrace := (Classical.choose_spec (trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)).2
  intro i j hij t ht
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0P, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  let U : Finset (Fin N) := bulkStrongComponent G i ∪ bulkStrongComponent G j
  have hU : IsUnionOfOneOrTwoStrongComponents G U := ⟨i, j, rfl⟩
  obtain ⟨m, e, TG, he, hmle, hmem, hTGt0, hTGt1, hTGN, hTGL0, hTGC0,
    hTGEmax, hTGG, hTGcls, hxagree, hvagree, hgagree, hFagree⟩ :=
    formsBulkTestGroupOn_prefix_of_remainderBound (s' := s') (U := U)
      (β := β) (γ := γ) (C1 := C1) hP hN3 hs'0 hs's G hU hcomp hC1 hrem hsmall
      hSupport hSep0
  have hiU : i ∈ U := by
    refine Finset.mem_union_left _ ?_
    simp [bulkStrongComponent]
  have hjU : j ∈ U := by
    refine Finset.mem_union_right _ ?_
    simp [bulkStrongComponent]
  obtain ⟨a, hea⟩ := (hmem i).mp hiU
  obtain ⟨b, heb⟩ := (hmem j).mp hjU
  have hN3TG : (3 : ℝ) ≤ TG.N := by
    rw [hTGN, hPN]
    exact_mod_cast hN3
  have hTGJ : TG.J = Icc (0 : ℝ) s' := by
    rw [GroupSystem.J, hTGt0, hTGt1]
  have hTGt_le_T : TG.t₁ ≤ B.T := by
    rw [hTGt1]
    exact le_trans hs's hsT
  have hsimTG : TG.sim a b := by
    refine ⟨?_, ?_⟩
    · simp [hTGcls]
    · intro h
      apply hij
      rw [← hea, ← heb, h]
  have hsimP : P.sim i j := ⟨by simp [hcls], hij⟩
  have hsepP : ∀ u ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j u := by
    intro u hu
    have h := P.hsep i j (by simp [hcls]) hij u ?_
    · exact h
    · rw [ht0P]; exact hu
  have htrace_pair := htrace m hmle TG hTGL0 hTGG hTGC0 hTGEmax
    (T := B.T) (A₀ := A₀) B.hT hTGt_le_T hA₀ hsimTG
  have htraceInv := htrace_pair.1
  have hx1 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).x a u = P.x i u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
    have h := hxagree a u hu'
    rw [h, hea]
  have hx2 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).x b u = P.x j u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
    have h := hxagree b u hu'
    rw [h, heb]
  have hv1 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).v a u = P.v i u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
    have h := hvagree a u hu'
    rw [h, hea]
  have hv2 : ∀ u ∈ Icc (0 : ℝ) TG.t₁, (TG.toGroupSystem).v b u = P.v j u := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) s' := by rw [← hTGt1]; exact hu
    have h := hvagree b u hu'
    rw [h, heb]
  have hWle : TG.totalWeight a b B.T A₀ ≤ bulkWeight P B.T A₀ i j := by
    have h := GroupSystem.totalWeight_le_of_agree (S₁ := TG.toGroupSystem) (S₂ := P)
      (i₁ := a) (j₁ := b) (i₂ := i) (j₂ := j)
      hTGN hx1 hx2 hv1 hv2 hTGt0 ht0P (by rw [hTGt1, ht1P]; exact hs's)
      hN3TG B.T A₀ B.hT hA₀ hsimTG hsimP hsepP
    simpa [bulkWeight] using h
  have htTG : t ∈ TG.J := by
    rw [hTGJ]
    exact ht
  have hr_eq : TG.r a b t = P.r i j t := by
    unfold GroupSystem.r
    have h1 := hxagree a t ht
    have h2 := hxagree b t ht
    rw [hea] at h1
    rw [heb] at h2
    rw [← h1, ← h2]
  have hsq_trace : ((P.r i j t)⁻¹) ^ 2 ≤
      Ct * A₀ * TG.N * Real.log TG.N * TG.totalWeight a b B.T A₀ := by
    have h := htraceInv t htTG
    rwa [hr_eq] at h
  have hlogTG : Real.log TG.N = probeLog N := by rw [hTGN, hPN]; rfl
  have hsq' : ((P.r i j t)⁻¹) ^ 2 ≤
      Ct * A₀ * (N : ℝ) * probeLog N * TG.totalWeight a b B.T A₀ := by
    rw [hlogTG, hTGN, hPN] at hsq_trace
    exact hsq_trace
  have hN1 : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1)
  have hlogpos : 0 ≤ probeLog N := (probeLog_pos hN1).le
  have hcoef_nn : 0 ≤ Ct * A₀ * (N : ℝ) * probeLog N := by positivity
  have hsq2 : ((P.r i j t)⁻¹) ^ 2 ≤
      Ct * A₀ * (N : ℝ) * probeLog N * bulkWeight P B.T A₀ i j := by
    have h := mul_le_mul_of_nonneg_left hWle hcoef_nn
    exact hsq'.trans (by simpa [mul_assoc] using h)
  have hx_nn : 0 ≤ (P.r i j t)⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hle_sqrt := Real.sqrt_le_sqrt hsq2
  rw [Real.sqrt_sq hx_nn] at hle_sqrt
  have hfac : Real.sqrt (Ct * A₀ * (N : ℝ) * probeLog N *
      bulkWeight P B.T A₀ i j) =
      Real.sqrt Ct * Real.sqrt (A₀ * (N : ℝ) * probeLog N *
        bulkWeight P B.T A₀ i j) := by
    rw [show Ct * A₀ * (N : ℝ) * probeLog N * bulkWeight P B.T A₀ i j =
        Ct * (A₀ * (N : ℝ) * probeLog N * bulkWeight P B.T A₀ i j) by ring]
    rw [Real.sqrt_mul hCtpos.le]
  rw [hfac] at hle_sqrt
  exact hle_sqrt

end StrongImpulse

/-! ### Building a probe member from a remainder bound -/

section ProbeMemberConstruction

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}

lemma norm_probeFieldIntegral_le (X X' Y U : ℝ → R3) (R : ℝ) (J' : Set ℝ) :
    ‖probeFieldIntegral X X' Y U R J'‖ ≤ probeSingularIntegral X X' Y U R J' 2 := by
  unfold probeFieldIntegral probeSingularIntegral probeRawIntegral
  let D : Set ℝ := J' ∩ {t | probeD R X' U t ≤ probeR X Y t}
  calc
    ‖∫ t in D, coulombK (X t - Y t)‖
        ≤ ∫ t in D, ‖coulombK (X t - Y t)‖ := by
          simpa using MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict D)
            (f := fun t => coulombK (X t - Y t))
    _ = ∫ t in D, (probeR X Y t ^ 2)⁻¹ := by
          refine MeasureTheory.integral_congr_ae ?_
          refine Filter.Eventually.of_forall fun t => ?_
          dsimp only
          rw [norm_coulombK]
          rfl
    _ = ∫ t in J' ∩ {t | probeD R X' U t ≤ probeR X Y t}, (probeR X Y t ^ 2)⁻¹ := rfl

lemma norm_setIntegral_le_of_pointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume)
    (hfg : ∀ t ∈ s, ‖f t‖ ≤ g t) :
    ‖∫ t in s, f t‖ ≤ ∫ t in s, g t := by
  have h1 : ‖∫ t in s, f t‖ ≤ ∫ t in s, ‖f t‖ := by
    simpa using MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict s) (f := f)
  have hf_norm : IntegrableOn (fun t : ℝ => ‖f t‖) s volume := hf.norm
  have h2 := setIntegral_mono_on hf_norm hg hs hfg
  exact le_trans h1 h2

lemma measurableSet_probeSingleDomain {X X' Y U : ℝ → R3} {R σ : ℝ}
    (hR0 : 0 < R) (hX : ContinuousOn X (Icc (0 : ℝ) σ))
    (hX' : ContinuousOn X' (Icc (0 : ℝ) σ)) (hY : ContinuousOn Y (Icc (0 : ℝ) σ))
    (hU : ContinuousOn U (Icc (0 : ℝ) σ)) :
    MeasurableSet (probeSingleDomain X X' Y U R σ) := by
  let r : ℝ → ℝ := probeR X Y
  let d : ℝ → ℝ := probeD R X' U
  have hr_cont : ContinuousOn r (Icc (0 : ℝ) σ) := continuousOn_probeR hX hY
  have hd_cont : ContinuousOn d (Icc (0 : ℝ) σ) := continuousOn_probeD hR0 hX' hU
  let re : ℝ → ℝ := (Icc (0 : ℝ) σ).piecewise r (fun _ : ℝ => 0)
  let de : ℝ → ℝ := (Icc (0 : ℝ) σ).piecewise (fun t => d t / 2) (fun _ : ℝ => 0)
  have hre_meas : Measurable re := by
    exact hr_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hde_cont : ContinuousOn (fun t : ℝ => d t / 2) (Icc (0 : ℝ) σ) := hd_cont.div_const 2
  have hde_meas : Measurable de := by
    exact hde_cont.measurable_piecewise (g := fun _ : ℝ => 0)
      continuousOn_const measurableSet_Icc
  have hset : probeSingleDomain X X' Y U R σ =
      {t : ℝ | t ∈ Icc (0 : ℝ) σ ∧ de t ≤ re t} := by
    ext t
    constructor
    · rintro ⟨ht, hle⟩
      refine ⟨ht, ?_⟩
      simpa [re, de, ht] using hle
    · rintro ⟨ht, hle⟩
      refine ⟨ht, ?_⟩
      simpa [re, de, ht] using hle
  rw [hset]
  exact measurableSet_Icc.inter (measurableSet_le hde_meas hre_meas)

lemma integrableOn_inv_probeR_singleDomain {X X' Y U : ℝ → R3} {R σ : ℝ}
    (hR0 : 0 < R) (hX : ContinuousOn X (Icc (0 : ℝ) σ))
    (hX' : ContinuousOn X' (Icc (0 : ℝ) σ)) (hY : ContinuousOn Y (Icc (0 : ℝ) σ))
    (hU : ContinuousOn U (Icc (0 : ℝ) σ)) (ν : ℕ) :
    IntegrableOn (fun t : ℝ => (probeR X Y t ^ ν)⁻¹)
      (probeSingleDomain X X' Y U R σ) volume := by
  classical
  let D : Set ℝ := probeSingleDomain X X' Y U R σ
  have hDmeas : MeasurableSet D :=
    measurableSet_probeSingleDomain hR0 hX hX' hY hU
  have hDsub : D ⊆ Icc (0 : ℝ) σ := fun t ht => ht.1
  have hDfin : volume D < ⊤ := by
    have hle : volume D ≤ volume (Icc (0 : ℝ) σ) := measure_mono hDsub
    have hfin : volume (Icc (0 : ℝ) σ) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle hfin
  have hr_cont : ContinuousOn (probeR X Y) D :=
    (continuousOn_probeR hX hY).mono hDsub
  have hr_pos : ∀ t ∈ D, 0 < probeR X Y t := by
    intro t ht
    have hd := le_probeD hR0 X' U t
    have hle : probeD R X' U t / 2 ≤ probeR X Y t := ht.2
    linarith
  have hcont : ContinuousOn (fun t : ℝ => (probeR X Y t ^ ν)⁻¹) D := by
    refine (hr_cont.pow ν).inv₀ fun t ht => ?_
    exact pow_ne_zero ν (ne_of_gt (hr_pos t ht))
  have haesm : AEStronglyMeasurable (fun t : ℝ => (probeR X Y t ^ ν)⁻¹)
      (volume.restrict D) := hcont.aestronglyMeasurable hDmeas
  have hbound : ∀ᵐ t ∂(volume.restrict D),
      ‖(probeR X Y t ^ ν)⁻¹‖ ≤ ((R / 2) ^ ν)⁻¹ := by
    refine ae_restrict_of_forall_mem hDmeas ?_
    intro t ht
    have hrt : R / 2 ≤ probeR X Y t := by
      have hd := le_probeD hR0 X' U t
      have hle : probeD R X' U t / 2 ≤ probeR X Y t := ht.2
      linarith
    have hnn : 0 ≤ (probeR X Y t ^ ν)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (probeR_nonneg X Y t) ν)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hpow : (R / 2) ^ ν ≤ probeR X Y t ^ ν :=
      pow_le_pow_left₀ (by linarith [hR0] : (0 : ℝ) ≤ R / 2) hrt ν
    exact inv_anti₀ (pow_pos (by linarith [hR0] : (0 : ℝ) < R / 2) ν) hpow
  exact IntegrableOn.of_bound hDfin haesm ((R / 2) ^ ν)⁻¹ hbound

lemma probeSingularIntegral_le_singleBound {X X' Y U : ℝ → R3} {R σ : ℝ}
    (hR0 : 0 < R) (hX : ContinuousOn X (Icc (0 : ℝ) σ))
    (hX' : ContinuousOn X' (Icc (0 : ℝ) σ)) (hY : ContinuousOn Y (Icc (0 : ℝ) σ))
    (hU : ContinuousOn U (Icc (0 : ℝ) σ)) {J' : Set ℝ}
    (hJsub : J' ⊆ Icc (0 : ℝ) σ) :
    probeSingularIntegral X X' Y U R J' 2 ≤
      probeRawIntegral X Y (probeSingleDomain X X' Y U R σ) 2 := by
  let D1 : Set ℝ := J' ∩ {t | probeD R X' U t ≤ probeR X Y t}
  have hsub : D1 ⊆ probeSingleDomain X X' Y U R σ := by
    intro t ht
    refine ⟨hJsub ht.1, ?_⟩
    have hd := le_probeD hR0 X' U t
    have hle : probeD R X' U t ≤ probeR X Y t := ht.2
    have hdmem : probeD R X' U t / 2 ≤ probeD R X' U t := by linarith
    exact le_trans hdmem hle
  have hint : IntegrableOn (fun t : ℝ => (probeR X Y t ^ 2)⁻¹)
      (probeSingleDomain X X' Y U R σ) volume :=
    integrableOn_inv_probeR_singleDomain hR0 hX hX' hY hU 2
  have hnonneg : 0 ≤ᵐ[volume.restrict (probeSingleDomain X X' Y U R σ)]
      (fun t : ℝ => (probeR X Y t ^ 2)⁻¹) :=
    Filter.Eventually.of_forall fun t =>
      inv_nonneg.mpr (pow_nonneg (probeR_nonneg X Y t) 2)
  have hmono := setIntegral_mono_set hint hnonneg hsub.eventuallySubset
  simpa [probeSingularIntegral, probeRawIntegral, D1] using hmono

lemma bulk_sample_S_bound {B : VlasovBackground} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (S : CharacteristicSample B N Ω) (ω : Ω)
    (X X' : ℝ → R3) {R σ Csingle Ccard : ℝ}
    (hN3 : 3 ≤ N) (hR0 : 0 < R) (hσ0 : 0 ≤ σ) (hσB : σ ≤ B.T)
    (hCsingle : 0 ≤ Csingle)
    (hX : ContinuousOn X (Icc (0 : ℝ) σ)) (hX' : ContinuousOn X' (Icc (0 : ℝ) σ))
    (hSingle : ∀ j : Fin N,
      probeRawIntegral X (fun t => S.Y j t ω)
        (probeSingleDomain X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R σ) 2 ≤
        Csingle * probeLog N / R)
    {J' : Set ℝ} (hJsub : J' ⊆ Icc (0 : ℝ) σ) (H : Finset (Fin N))
    (hHcard : (H.card : ℝ) ≤ Ccard * (N : ℝ) * R ^ 2 * probeH N) :
    (N : ℝ)⁻¹ * (∑ j ∈ H,
        ‖probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R J'‖) ≤
      Ccard * Csingle * R * probeLog N * probeH N := by
  classical
  have hN1 : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1)
  have hhpos : 0 < probeH N := probeH_pos hN1
  have hLpos : 0 < probeLog N := probeLog_pos hN1
  have hRnonneg : 0 ≤ R := le_of_lt hR0
  have hsingle_nonneg : 0 ≤ Csingle * probeLog N / R :=
    div_nonneg (mul_nonneg hCsingle hLpos.le) hR0.le
  have hterm : ∀ j ∈ H,
      ‖probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R J'‖ ≤ Csingle * probeLog N / R := by
    intro j _hj
    have hY : ContinuousOn (fun t => S.Y j t ω) (Icc (0 : ℝ) σ) :=
      (S.continuousOn_Y j ω).mono (Icc_subset_Icc le_rfl hσB)
    have hU : ContinuousOn (fun t => S.U j t ω) (Icc (0 : ℝ) σ) :=
      (S.continuousOn_U j ω).mono (Icc_subset_Icc le_rfl hσB)
    have h1 : ‖probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R J'‖ ≤
        probeSingularIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R J' 2 :=
      norm_probeFieldIntegral_le X X' (fun t => S.Y j t ω)
        (fun t => S.U j t ω) R J'
    have h2 : probeSingularIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R J' 2 ≤
        probeRawIntegral X (fun t => S.Y j t ω)
          (probeSingleDomain X X' (fun t => S.Y j t ω)
            (fun t => S.U j t ω) R σ) 2 :=
      probeSingularIntegral_le_singleBound hR0 hX hX' hY hU hJsub
    exact le_trans h1 (le_trans h2 (hSingle j))
  have hsum_le : (∑ j ∈ H,
        ‖probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R J'‖) ≤
      (H.card : ℝ) * (Csingle * probeLog N / R) := by
    calc
      (∑ j ∈ H, ‖probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R J'‖)
          ≤ ∑ _j ∈ H, (Csingle * probeLog N / R) := Finset.sum_le_sum hterm
      _ = (H.card : ℝ) * (Csingle * probeLog N / R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmul : (N : ℝ)⁻¹ * (∑ j ∈ H,
        ‖probeFieldIntegral X X' (fun t => S.Y j t ω)
          (fun t => S.U j t ω) R J'‖) ≤
      (N : ℝ)⁻¹ * ((H.card : ℝ) * (Csingle * probeLog N / R)) :=
    mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
  have hcard_step : (N : ℝ)⁻¹ * ((H.card : ℝ) * (Csingle * probeLog N / R)) ≤
      (N : ℝ)⁻¹ * ((Ccard * (N : ℝ) * R ^ 2 * probeH N) *
        (Csingle * probeLog N / R)) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
    exact mul_le_mul_of_nonneg_right hHcard hsingle_nonneg
  have hfinal : (N : ℝ)⁻¹ * ((Ccard * (N : ℝ) * R ^ 2 * probeH N) *
        (Csingle * probeLog N / R)) =
      Ccard * Csingle * R * probeLog N * probeH N := by
    field_simp [ne_of_gt hNpos, ne_of_gt hR0]
  linarith

/-- Finite-sum trace estimate: if `I j ≤ Ct √(A₀ L w_j / X)` on a finite set `T`, with
`0 ≤ w_j ≤ X^β`, then the sum is bounded by
`Ct √(A₀ L / X) (√(#T · ∑ min(1,w_j)) + (∑ min(1,w_j)) X^{β/2})`. -/
lemma sum_trace_bound {ι : Type*} [DecidableEq ι] (T : Finset ι) (w I : ι → ℝ)
    {A₀ L X Ct β : ℝ} (hA₀ : 0 ≤ A₀) (hL : 0 ≤ L) (hX : 0 < X)
    (hCt : 0 ≤ Ct)
    (hw_nn : ∀ j ∈ T, 0 ≤ w j)
    (hw_beta : ∀ j ∈ T, w j ≤ X ^ β)
    (hI : ∀ j ∈ T, I j ≤ Ct * Real.sqrt (A₀ * L * w j / X)) :
    (∑ j ∈ T, I j) ≤
      Ct * Real.sqrt (A₀ * L / X) *
        (Real.sqrt ((T.card : ℝ) * (∑ j ∈ T, min 1 (w j))) +
          (∑ j ∈ T, min 1 (w j)) * X ^ (β / 2)) := by
  classical
  set c : ℝ := Ct * Real.sqrt (A₀ * L / X) with hcdef
  have hALX_nn : 0 ≤ A₀ * L / X := by positivity
  have hc_nn : 0 ≤ c := mul_nonneg hCt (Real.sqrt_nonneg _)
  set row : ℝ := ∑ j ∈ T, min 1 (w j) with hrowdef
  have hrow_nn : 0 ≤ row :=
    Finset.sum_nonneg fun j hj => le_min zero_le_one (hw_nn j hj)
  let Tw : Finset ι := T.filter (fun j => w j < 1)
  let Ts : Finset ι := T.filter (fun j => ¬ w j < 1)
  have hsplit : Tw ∪ Ts = T := by
    simpa [Tw, Ts] using Finset.filter_union_filter_not_eq (fun j => w j < 1) T
  have hdisj : Disjoint Tw Ts := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
  have hTw_sub : Tw ⊆ T := Finset.filter_subset _ _
  have hTs_sub : Ts ⊆ T := Finset.filter_subset _ _
  have hTw_lt : ∀ j ∈ Tw, w j < 1 := fun j hj => (Finset.mem_filter.mp hj).2
  have hTs_ge : ∀ j ∈ Ts, 1 ≤ w j := fun j hj => le_of_not_gt (Finset.mem_filter.mp hj).2
  have hminTw : ∀ j ∈ Tw, min 1 (w j) = w j := fun j hj =>
    min_eq_right (le_of_lt (hTw_lt j hj))
  have hminTs : ∀ j ∈ Ts, min 1 (w j) = 1 := fun j hj =>
    min_eq_left (hTs_ge j hj)
  have hrow_split : row = (∑ j ∈ Tw, w j) + (Ts.card : ℝ) := by
    rw [hrowdef, ← hsplit, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl hminTw
    · calc
        (∑ j ∈ Ts, min 1 (w j)) = ∑ _j ∈ Ts, (1 : ℝ) := Finset.sum_congr rfl hminTs
        _ = (Ts.card : ℝ) := by simp
  have hwTw_nn : ∀ j ∈ Tw, 0 ≤ w j := fun j hj => hw_nn j (hTw_sub hj)
  have hI_eq : ∀ j ∈ T, I j ≤ c * Real.sqrt (w j) := by
    intro j hj
    have h := hI j hj
    have hw := hw_nn j hj
    have heq : A₀ * L * w j / X = (A₀ * L / X) * w j := by
      field_simp [ne_of_gt hX]
    have hsqrt : Real.sqrt (A₀ * L * w j / X) =
        Real.sqrt (A₀ * L / X) * Real.sqrt (w j) := by
      rw [heq, Real.sqrt_mul hALX_nn]
    have h' : I j ≤ Ct * (Real.sqrt (A₀ * L / X) * Real.sqrt (w j)) := by
      simpa [hsqrt] using h
    simpa [c, hcdef, mul_assoc, mul_left_comm, mul_comm] using h'
  have hcs : (∑ j ∈ Tw, Real.sqrt (w j)) ≤
      Real.sqrt ((Tw.card : ℝ) * (∑ j ∈ Tw, w j)) := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq Tw
      (fun j => Real.sqrt (w j)) (fun _ => (1 : ℝ))
    have hsum_sq : (∑ j ∈ Tw, Real.sqrt (w j)) ^ 2 ≤
        (Tw.card : ℝ) * (∑ j ∈ Tw, w j) := by
      have h1 : (∑ j ∈ Tw, Real.sqrt (w j) * (1 : ℝ)) ^ 2 =
          (∑ j ∈ Tw, Real.sqrt (w j)) ^ 2 := by simp
      have h2 : (∑ j ∈ Tw, (Real.sqrt (w j)) ^ 2) = ∑ j ∈ Tw, w j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact Real.sq_sqrt (hwTw_nn j hj)
      have h3 : (∑ _j ∈ Tw, ((1 : ℝ) ^ 2)) = (Tw.card : ℝ) := by simp
      rw [h1, h2, h3] at hcs0
      calc
        (∑ j ∈ Tw, Real.sqrt (w j)) ^ 2 ≤
            (∑ j ∈ Tw, w j) * (Tw.card : ℝ) := hcs0
        _ = (Tw.card : ℝ) * (∑ j ∈ Tw, w j) := by ring
    have hnn : 0 ≤ ∑ j ∈ Tw, Real.sqrt (w j) :=
      Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
    have hnn2 : 0 ≤ (Tw.card : ℝ) * (∑ j ∈ Tw, w j) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg hwTw_nn)
    exact (Real.le_sqrt hnn hnn2).mpr hsum_sq
  have hsumTw : (∑ j ∈ Tw, I j) ≤
      c * Real.sqrt ((Tw.card : ℝ) * (∑ j ∈ Tw, w j)) := by
    calc
      (∑ j ∈ Tw, I j) ≤ ∑ j ∈ Tw, c * Real.sqrt (w j) :=
        Finset.sum_le_sum fun j hj => hI_eq j (hTw_sub hj)
      _ = c * ∑ j ∈ Tw, Real.sqrt (w j) := by rw [Finset.mul_sum]
      _ ≤ c * Real.sqrt ((Tw.card : ℝ) * (∑ j ∈ Tw, w j)) :=
        mul_le_mul_of_nonneg_left hcs hc_nn
  have hsqrtX : Real.sqrt (X ^ β) = X ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX.le β (1 / 2)]
    congr 1
    ring
  have hsumTs : (∑ j ∈ Ts, I j) ≤ c * ((Ts.card : ℝ) * X ^ (β / 2)) := by
    calc
      (∑ j ∈ Ts, I j) ≤ ∑ j ∈ Ts, c * X ^ (β / 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h := hI_eq j (hTs_sub hj)
        have hwle : w j ≤ X ^ β := hw_beta j (hTs_sub hj)
        have hsqrt_le : Real.sqrt (w j) ≤ X ^ (β / 2) := by
          calc
            Real.sqrt (w j) ≤ Real.sqrt (X ^ β) := Real.sqrt_le_sqrt hwle
            _ = X ^ (β / 2) := hsqrtX
        exact le_trans h (mul_le_mul_of_nonneg_left hsqrt_le hc_nn)
      _ = c * ((Ts.card : ℝ) * X ^ (β / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hTw_card_le : (Tw.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hTw_sub
  have hTw_sum_le : (∑ j ∈ Tw, w j) ≤ row := by
    rw [hrow_split]
    have : 0 ≤ (Ts.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hwTw_sum_nn : 0 ≤ ∑ j ∈ Tw, w j := Finset.sum_nonneg hwTw_nn
  have hprod_le : (Tw.card : ℝ) * (∑ j ∈ Tw, w j) ≤ (T.card : ℝ) * row := by
    calc
      (Tw.card : ℝ) * (∑ j ∈ Tw, w j) ≤
          (T.card : ℝ) * (∑ j ∈ Tw, w j) :=
        mul_le_mul_of_nonneg_right hTw_card_le hwTw_sum_nn
      _ ≤ (T.card : ℝ) * row :=
        mul_le_mul_of_nonneg_left hTw_sum_le (Nat.cast_nonneg _)
  have hTs_card_le : (Ts.card : ℝ) ≤ row := by
    rw [hrow_split]
    have : 0 ≤ ∑ j ∈ Tw, w j := hwTw_sum_nn
    linarith
  have hsqrt_le : Real.sqrt ((Tw.card : ℝ) * (∑ j ∈ Tw, w j)) ≤
      Real.sqrt ((T.card : ℝ) * row) := Real.sqrt_le_sqrt hprod_le
  have hTs_le : (Ts.card : ℝ) * X ^ (β / 2) ≤ row * X ^ (β / 2) :=
    mul_le_mul_of_nonneg_right hTs_card_le (Real.rpow_nonneg hX.le _)
  calc
    (∑ j ∈ T, I j) = (∑ j ∈ Tw, I j) + (∑ j ∈ Ts, I j) := by
      rw [← hsplit]
      exact Finset.sum_union (f := I) hdisj
    _ ≤ c * Real.sqrt ((Tw.card : ℝ) * (∑ j ∈ Tw, w j)) +
        c * ((Ts.card : ℝ) * X ^ (β / 2)) := add_le_add hsumTw hsumTs
    _ ≤ c * Real.sqrt ((T.card : ℝ) * row) + c * (row * X ^ (β / 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_le hc_nn
      have h2 := mul_le_mul_of_nonneg_left hTs_le hc_nn
      linarith
    _ = c * (Real.sqrt ((T.card : ℝ) * row) + row * X ^ (β / 2)) := by ring

lemma cutoff_ratio_of_shift {q r s g0 ε R : ℝ}
    (hq_nn : 0 ≤ q) (hr_nn : 0 ≤ r)
    (hqR : 10 * R ≤ q) (hg0_le_R : g0 ≤ R)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hq_le : q ≤ r + s) (hr_le : r ≤ q + s)
    (hs : s ≤ g0 + ε * r) :
    q / 2 ≤ r ∧ r ≤ 2 * q := by
  have hq10 : g0 ≤ q / 10 := by linarith
  have hq_bound : q ≤ (1 + ε) * r + g0 := by linarith
  have h10g0 : 10 * g0 ≤ q := by linarith
  have h9g0 : 9 * g0 ≤ (1 + ε) * r := by linarith
  have hcoef9 : 1 + ε ≤ 9 * (1 - ε) := by nlinarith
  have hg0_le : g0 ≤ (1 - ε) * r := by
    have h9 : 9 * g0 ≤ 9 * ((1 - ε) * r) := by
      calc
        9 * g0 ≤ (1 + ε) * r := h9g0
        _ ≤ (9 * (1 - ε)) * r := mul_le_mul_of_nonneg_right hcoef9 hr_nn
        _ = 9 * ((1 - ε) * r) := by ring
    linarith
  have hlower : q ≤ 2 * r := by
    have h1 : (1 + ε) * r + g0 ≤ (1 + ε) * r + (1 - ε) * r := by linarith [hg0_le]
    have h2 : (1 + ε) * r + (1 - ε) * r = 2 * r := by ring
    linarith [hq_bound, h1, h2]
  have hpos : 0 ≤ 1 - ε := by linarith
  have hcoef2 : (1 : ℝ) / 10 ≤ 1 - 2 * ε := by nlinarith
  have hg0_le2 : g0 ≤ (1 - 2 * ε) * q := by
    calc
      g0 ≤ q / 10 := hq10
      _ = ((1 : ℝ) / 10) * q := by ring
      _ ≤ (1 - 2 * ε) * q := mul_le_mul_of_nonneg_right hcoef2 hq_nn
  have hcoefq : q + g0 ≤ 2 * (1 - ε) * q := by nlinarith
  have hupper_bound : (1 - ε) * r ≤ q + g0 := by linarith
  have hpos' : 0 < 1 - ε := by linarith
  have hupper : r ≤ 2 * q := by nlinarith [hupper_bound, hcoefq, hpos']
  exact ⟨by linarith, hupper⟩

lemma secantKernel_le_ratio {N r q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hr : q / 2 ≤ r) :
    secantKernel 2 N r q ≤ 12 / (N * q ^ 3) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  unfold secantKernel
  field_simp [ne_of_gt hN, ne_of_gt hq, ne_of_gt hrpos]
  nlinarith [hq, hr, hN]

lemma secant_pointwise_le {N : ℝ} (hN : 0 < N) {y y' : R3}
    (hy : y ≠ 0) (hy' : y' ≠ 0) (hcut : ‖y'‖ / 2 ≤ ‖y‖)
    {g0 : ℝ} (hg0 : 0 ≤ g0) (hshift : ‖y - y'‖ ≤ g0) :
    ‖N⁻¹ • (coulombK y - coulombK y')‖ ≤
      12 * g0 / (N * ‖y'‖ ^ 3) := by
  have hrpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hq : 0 < ‖y'‖ := norm_pos_iff.mpr hy'
  have hsec_nn : 0 ≤ secantKernel 2 N ‖y‖ ‖y'‖ := by
    unfold secantKernel
    positivity
  have h1 := norm_coulombK_sub_le hN hy hy'
  have h2 := secantKernel_le_ratio hN hq hcut
  have h3 : secantKernel 2 N ‖y‖ ‖y'‖ * ‖y - y'‖ ≤
      (12 / (N * ‖y'‖ ^ 3)) * g0 := by
    calc
      secantKernel 2 N ‖y‖ ‖y'‖ * ‖y - y'‖
          ≤ secantKernel 2 N ‖y‖ ‖y'‖ * g0 :=
            mul_le_mul_of_nonneg_left hshift hsec_nn
      _ ≤ (12 / (N * ‖y'‖ ^ 3)) * g0 :=
            mul_le_mul_of_nonneg_right h2 hg0
  have h4 : 12 * g0 / (N * ‖y'‖ ^ 3) = (12 / (N * ‖y'‖ ^ 3)) * g0 := by ring
  exact le_trans h1 (h3.trans_eq h4.symm)

lemma secant_single_integral_le {N : ℝ} (hN : 0 < N) {J' : Set ℝ}
    (hJmeas : MeasurableSet J') {Xi Xj Y : ℝ → R3}
    (hqpos : ∀ t ∈ J', 0 < ‖Xi t - Y t‖)
    (hrpos : ∀ t ∈ J', 0 < ‖Xi t - Xj t‖)
    (hcut : ∀ t ∈ J', ‖Xi t - Y t‖ / 2 ≤ ‖Xi t - Xj t‖)
    (ρ : ℝ → ℝ) {G0 C1 L hH R Δ : ℝ}
    (hG0 : 0 ≤ G0) (hC1 : 0 ≤ C1) (hL : 0 ≤ L) (hhH : 0 ≤ hH)
    (hρ_nn : ∀ t ∈ J', 0 ≤ ρ t) (hρR : ∀ t ∈ J', ρ t ≤ R)
    (hΔ : 0 ≤ Δ)
    (hshift : ∀ t ∈ J', ‖Xj t - Y t‖ ≤
      G0 * (C1 * L * Real.sqrt hH * hH * ρ t + Δ))
    (hf_int : IntegrableOn (fun t : ℝ =>
      N⁻¹ • (coulombK (Xi t - Xj t) - coulombK (Xi t - Y t))) J' volume)
    (hg_int : IntegrableOn (fun t : ℝ =>
      12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) /
        (N * ‖Xi t - Y t‖ ^ 3)) J' volume) :
    ‖∫ t in J',
        N⁻¹ • (coulombK (Xi t - Xj t) - coulombK (Xi t - Y t))‖ ≤
      12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) *
        (N⁻¹ * ∫ t in J', (‖Xi t - Y t‖ ^ 3)⁻¹) := by
  have hg0_nn : ∀ t ∈ J', 0 ≤ G0 * (C1 * L * Real.sqrt hH * hH * ρ t + Δ) := by
    intro t ht
    have hρt : 0 ≤ ρ t := hρ_nn t ht
    positivity
  have hpoint : ∀ t ∈ J',
      ‖N⁻¹ • (coulombK (Xi t - Xj t) - coulombK (Xi t - Y t))‖ ≤
        12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) /
          (N * ‖Xi t - Y t‖ ^ 3) := by
    intro t ht
    have hq := hqpos t ht
    have hr := hrpos t ht
    have hy : Xi t - Xj t ≠ 0 := by
      intro h0
      have : ‖Xi t - Xj t‖ = 0 := by simp [h0]
      linarith
    have hy' : Xi t - Y t ≠ 0 := by
      intro h0
      have : ‖Xi t - Y t‖ = 0 := by simp [h0]
      linarith
    have hshift' : ‖(Xi t - Xj t) - (Xi t - Y t)‖ ≤
        G0 * (C1 * L * Real.sqrt hH * hH * ρ t + Δ) := by
      have habel : (Xi t - Xj t) - (Xi t - Y t) = -(Xj t - Y t) := by abel
      rw [habel, norm_neg]
      exact hshift t ht
    have hp := secant_pointwise_le hN hy hy' (hcut t ht) (hg0_nn t ht) hshift'
    have hg0_le : G0 * (C1 * L * Real.sqrt hH * hH * ρ t + Δ) ≤
        G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) := by
      have hcoef : 0 ≤ G0 * C1 * L * Real.sqrt hH * hH := by positivity
      have hrel := mul_le_mul_of_nonneg_left (hρR t ht) hcoef
      have hA : G0 * (C1 * L * Real.sqrt hH * hH * ρ t) ≤
          G0 * (C1 * L * Real.sqrt hH * hH * R) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hrel
      calc
        G0 * (C1 * L * Real.sqrt hH * hH * ρ t + Δ)
            = G0 * (C1 * L * Real.sqrt hH * hH * ρ t) + G0 * Δ := by ring
        _ ≤ G0 * (C1 * L * Real.sqrt hH * hH * R) + G0 * Δ := by
            linarith [hA]
        _ = G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) := by ring
    have hnum : 12 * (G0 * (C1 * L * Real.sqrt hH * hH * ρ t + Δ)) ≤
        12 * (G0 * (C1 * L * Real.sqrt hH * hH * R + Δ)) := by
      have := mul_le_mul_of_nonneg_left hg0_le (by norm_num : (0 : ℝ) ≤ 12)
      simpa [mul_assoc] using this
    have hdenpos : 0 < N * ‖Xi t - Y t‖ ^ 3 := by positivity
    have hdiv := div_le_div_of_nonneg_right hnum hdenpos.le
    have htarget_eq : 12 * (G0 * (C1 * L * Real.sqrt hH * hH * R + Δ)) /
        (N * ‖Xi t - Y t‖ ^ 3) =
        12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) /
          (N * ‖Xi t - Y t‖ ^ 3) := by ring
    exact le_trans hp (by simpa [htarget_eq] using hdiv)
  have hint := norm_setIntegral_le_of_pointwise hJmeas hf_int hg_int hpoint
  have hcongr : (∫ t in J', 12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) /
        (N * ‖Xi t - Y t‖ ^ 3)) =
      (12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ)) *
        (N⁻¹ * ∫ t in J', (‖Xi t - Y t‖ ^ 3)⁻¹) := by
    have hfun : ∀ t ∈ J',
        12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) /
          (N * ‖Xi t - Y t‖ ^ 3) =
        (12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ)) *
          (N⁻¹ * (‖Xi t - Y t‖ ^ 3)⁻¹) := by
      intro t ht
      have hq := hqpos t ht
      field_simp [ne_of_gt hN, ne_of_gt hq]
    calc
      (∫ t in J', 12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ) /
          (N * ‖Xi t - Y t‖ ^ 3))
          = ∫ t in J', (12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ)) *
              (N⁻¹ * (‖Xi t - Y t‖ ^ 3)⁻¹) := setIntegral_congr_fun hJmeas hfun
      _ = (12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ)) *
            ∫ t in J', N⁻¹ * (‖Xi t - Y t‖ ^ 3)⁻¹ := by rw [integral_const_mul]
      _ = (12 * G0 * (C1 * L * Real.sqrt hH * hH * R + Δ)) *
            (N⁻¹ * ∫ t in J', (‖Xi t - Y t‖ ^ 3)⁻¹) := by rw [integral_const_mul]
  exact hint.trans_eq hcongr

lemma sqrt_div_le_of_rpow_lt {N W β : ℝ} (hN : 0 < N) (hW : N ^ β < W) :
    Real.sqrt (W / N) ≤ W * N ^ (-(1 + β) / 2) := by
  have hWpos : 0 < W := lt_of_lt_of_le (Real.rpow_pos_of_pos hN β) hW.le
  have hsqrt_pow : Real.sqrt (N ^ β) = N ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
    congr 1
    ring
  have hsqrt_ge : N ^ (β / 2) ≤ Real.sqrt W := by
    rw [← hsqrt_pow]
    exact Real.sqrt_le_sqrt hW.le
  have hNpow_pos : 0 < N ^ (β / 2) := Real.rpow_pos_of_pos hN _
  have hstep : Real.sqrt W * N ^ (β / 2) ≤ W := by
    calc
      Real.sqrt W * N ^ (β / 2) ≤ Real.sqrt W * Real.sqrt W :=
        mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg W)
      _ = W := by rw [Real.mul_self_sqrt hWpos.le]
  have hNpow_inv : N ^ (-(β / 2)) = (N ^ (β / 2))⁻¹ := by
    rw [← Real.rpow_neg hN.le]
  have hstep2 : Real.sqrt W ≤ W * N ^ (-(β / 2)) := by
    have h := mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hNpow_pos.le)
    have hleft : (Real.sqrt W * N ^ (β / 2)) * (N ^ (β / 2))⁻¹ = Real.sqrt W := by
      field_simp [ne_of_gt hNpow_pos]
    have hright : W * (N ^ (β / 2))⁻¹ = W * N ^ (-(β / 2)) := by rw [← hNpow_inv]
    simpa [hleft, hright] using h
  have hsqrt_div : Real.sqrt (W / N) = Real.sqrt W * N ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div hWpos.le (N : ℝ), Real.sqrt_eq_rpow]
    rw [show Real.sqrt (N : ℝ) = N ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow N]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN.le]
  calc
    Real.sqrt (W / N) = Real.sqrt W * N ^ (-(1 / 2 : ℝ)) := hsqrt_div
    _ ≤ (W * N ^ (-(β / 2))) * N ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hstep2 (Real.rpow_nonneg hN.le _)
    _ = W * N ^ (-(1 + β) / 2) := by
        rw [mul_assoc, ← Real.rpow_add hN]
        congr 2
        ring

lemma offS_secant_sum_bound {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (F I D B w W : ι → ℝ)
    {A₀ L hH C3 C_row2 Cshift K0 K1 N β : ℝ}
    (hPer : ∀ j ∈ T, ‖F j‖ ≤ K0 * I j + K1 * B j * I j)
    (hI_sum : (∑ j ∈ T, I j) ≤ C3 * L * hH)
    (hID : ∀ j ∈ T, I j ≤ 8 * D j)
    (hD : ∀ j ∈ T, D j ≤ A₀ * L * w j)
    (hB : ∀ j ∈ T, B j = Cshift *
      (if (N : ℝ) ^ β < W j then Real.sqrt (A₀ * L * W j / (N : ℝ)) else 0))
    (hRow2 : (∑ j ∈ T, (if (N : ℝ) ^ β < W j then w j * W j else 0)) ≤ C_row2 * L)
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hCshift : 0 ≤ Cshift)
    (hA₀ : 0 ≤ A₀) (hL : 0 ≤ L) (hN : 0 < N)
    (hw_nn : ∀ j ∈ T, 0 ≤ w j) :
    ‖∑ j ∈ T, F j‖ ≤
      K0 * (C3 * L * hH) +
        K1 * (8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
          (N : ℝ) ^ (-(1 + β) / 2) * (C_row2 * L)) := by
  classical
  have hBJ : ∀ j ∈ T, B j * I j ≤
      8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
        (if (N : ℝ) ^ β < W j then w j * W j else 0) *
        (N : ℝ) ^ (-(1 + β) / 2) := by
    intro j hj
    by_cases hW : (N : ℝ) ^ β < W j
    · have hB_eq : B j = Cshift * Real.sqrt (A₀ * L * W j / (N : ℝ)) := by
        simpa [hW] using hB j hj
      have hB_nn_j : 0 ≤ B j := by
        rw [hB_eq]
        positivity
      have h8D : 8 * D j ≤ 8 * (A₀ * L * w j) := by
        have h := mul_le_mul_of_nonneg_left (hD j hj) (by norm_num : (0 : ℝ) ≤ 8)
        simpa using h
      have hI_le' : I j ≤ 8 * (A₀ * L * w j) := le_trans (hID j hj) h8D
      have hI_le : I j ≤ 8 * A₀ * L * w j := by simpa [mul_assoc] using hI_le'
      have hBI_le : B j * I j ≤ B j * (8 * A₀ * L * w j) :=
        mul_le_mul_of_nonneg_left hI_le hB_nn_j
      have hAL_nn : 0 ≤ A₀ * L := mul_nonneg hA₀ hL
      have hsqrt_split : A₀ * L * W j / (N : ℝ) = (A₀ * L) * (W j / (N : ℝ)) := by ring
      have hsqrt_bound : Real.sqrt (A₀ * L * W j / (N : ℝ)) ≤
          Real.sqrt (A₀ * L) * W j * (N : ℝ) ^ (-(1 + β) / 2) := by
        rw [hsqrt_split, Real.sqrt_mul hAL_nn]
        have h := sqrt_div_le_of_rpow_lt (N := (N : ℝ)) (W := W j) (β := β) hN hW
        have hsqrtAL_nn : 0 ≤ Real.sqrt (A₀ * L) := Real.sqrt_nonneg _
        calc
          Real.sqrt (A₀ * L) * Real.sqrt (W j / (N : ℝ))
              ≤ Real.sqrt (A₀ * L) * (W j * (N : ℝ) ^ (-(1 + β) / 2)) :=
                mul_le_mul_of_nonneg_left h hsqrtAL_nn
          _ = Real.sqrt (A₀ * L) * W j * (N : ℝ) ^ (-(1 + β) / 2) := by ring
      have hB_le : B j ≤
          Cshift * (Real.sqrt (A₀ * L) * W j * (N : ℝ) ^ (-(1 + β) / 2)) := by
        rw [hB_eq]
        exact mul_le_mul_of_nonneg_left hsqrt_bound hCshift
      have hwj : 0 ≤ w j := hw_nn j hj
      have h8Aw_nn : 0 ≤ 8 * A₀ * L * w j := by positivity
      have hBI_le2 : B j * (8 * A₀ * L * w j) ≤
          (Cshift * (Real.sqrt (A₀ * L) * W j * (N : ℝ) ^ (-(1 + β) / 2))) *
            (8 * A₀ * L * w j) :=
        mul_le_mul_of_nonneg_right hB_le h8Aw_nn
      have hRhs_eq :
          (Cshift * (Real.sqrt (A₀ * L) * W j * (N : ℝ) ^ (-(1 + β) / 2))) *
              (8 * A₀ * L * w j) =
          8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
            (w j * W j) * (N : ℝ) ^ (-(1 + β) / 2) := by ring
      calc
        B j * I j ≤ B j * (8 * A₀ * L * w j) := hBI_le
        _ ≤ (Cshift * (Real.sqrt (A₀ * L) * W j * (N : ℝ) ^ (-(1 + β) / 2))) *
              (8 * A₀ * L * w j) := hBI_le2
        _ = 8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
              (w j * W j) * (N : ℝ) ^ (-(1 + β) / 2) := hRhs_eq
        _ = 8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
              (if (N : ℝ) ^ β < W j then w j * W j else 0) *
              (N : ℝ) ^ (-(1 + β) / 2) := by simp [hW]
    · have hB0 : B j = 0 := by
        rw [hB j hj]
        simp [hW]
      have h0 : B j * I j = 0 := by rw [hB0]; ring
      simp [hW, h0]
  have hPer_sum : (∑ j ∈ T, ‖F j‖) ≤
      ∑ j ∈ T, (K0 * I j + K1 * B j * I j) := Finset.sum_le_sum hPer
  have hsum_split : (∑ j ∈ T, (K0 * I j + K1 * B j * I j)) =
      K0 * (∑ j ∈ T, I j) + K1 * (∑ j ∈ T, B j * I j) := by
    have h0 : (∑ j ∈ T, K0 * I j) = K0 * (∑ j ∈ T, I j) :=
      (Finset.mul_sum T I K0).symm
    have h1 : (∑ j ∈ T, K1 * B j * I j) =
        K1 * (∑ j ∈ T, B j * I j) := by
      calc
        (∑ j ∈ T, K1 * B j * I j) = ∑ j ∈ T, K1 * (B j * I j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          ring
        _ = K1 * (∑ j ∈ T, B j * I j) :=
          (Finset.mul_sum T (fun j => B j * I j) K1).symm
    rw [Finset.sum_add_distrib, h0, h1]
  have hI_bound : K0 * (∑ j ∈ T, I j) ≤ K0 * (C3 * L * hH) :=
    mul_le_mul_of_nonneg_left hI_sum hK0
  have hconst_nn : 0 ≤ 8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
      (N : ℝ) ^ (-(1 + β) / 2) := by positivity
  have hsum_factor :
      (∑ j ∈ T, 8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
        (if (N : ℝ) ^ β < W j then w j * W j else 0) *
        (N : ℝ) ^ (-(1 + β) / 2)) =
      (8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L * (N : ℝ) ^ (-(1 + β) / 2)) *
        (∑ j ∈ T, (if (N : ℝ) ^ β < W j then w j * W j else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    ring
  have hBJ_sum : (∑ j ∈ T, B j * I j) ≤
      8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
        (N : ℝ) ^ (-(1 + β) / 2) * (C_row2 * L) := by
    have h1 := Finset.sum_le_sum hBJ
    rw [hsum_factor] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hRow2 hconst_nn)
  have hK1_bound : K1 * (∑ j ∈ T, B j * I j) ≤
      K1 * (8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
        (N : ℝ) ^ (-(1 + β) / 2) * (C_row2 * L)) :=
    mul_le_mul_of_nonneg_left hBJ_sum hK1
  have hnorm_sum : ‖∑ j ∈ T, F j‖ ≤ ∑ j ∈ T, ‖F j‖ := norm_sum_le _ _
  calc
    ‖∑ j ∈ T, F j‖ ≤ ∑ j ∈ T, ‖F j‖ := hnorm_sum
    _ ≤ ∑ j ∈ T, (K0 * I j + K1 * B j * I j) := hPer_sum
    _ = K0 * (∑ j ∈ T, I j) + K1 * (∑ j ∈ T, B j * I j) := hsum_split
    _ ≤ K0 * (C3 * L * hH) +
          K1 * (8 * Cshift * A₀ * Real.sqrt (A₀ * L) * L *
            (N : ℝ) ^ (-(1 + β) / 2) * (C_row2 * L)) :=
        add_le_add hI_bound hK1_bound

theorem bulk_offS_secant_bound (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C1 Cshift C3 C_row2 G0 R : ℝ}
    (hN3 : 3 ≤ N) (hA₀ : 0 < A₀)
    (hC1 : 0 ≤ C1) (hG0 : 0 ≤ G0) (hCshift : 0 ≤ Cshift) (hR : 0 ≤ R)
    (i : Fin N) (T : Finset (Fin N)) (hiT : i ∉ T) (kmax : Fin N → Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s)
    (hρR : ∀ t ∈ Icc a b, bulkRho N γ t ≤ R)
    (hcut : ∀ j ∈ T, ∀ t ∈ Icc a b,
      ‖P.x i t - S.Y j t ω‖ / 2 ≤ P.r i j t)
    (hshift : ∀ j ∈ T, ∀ t ∈ Icc a b,
      ‖P.x j t - S.Y j t ω‖ ≤
        G0 * (C1 * probeLog N * Real.sqrt (probeH N) * probeH N * bulkRho N γ t +
          Cshift * (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
            Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ j (kmax j) / P.N) else 0)))
    (hqpos : ∀ j ∈ T, ∀ t ∈ Icc a b, 0 < ‖P.x i t - S.Y j t ω‖)
    (hI_sum : (∑ j ∈ T, P.N⁻¹ * ∫ t in Icc a b,
        (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹) ≤ C3 * probeLog N * probeH N)
    (hID : ∀ j ∈ T, P.N⁻¹ * ∫ t in Icc a b,
        (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹ ≤ 8 * P.D_int i j (Icc a b))
    (hRow2 : (∑ j ∈ T, (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
        bulkWeight P B.T A₀ i j * bulkWeight P B.T A₀ j (kmax j) else 0)) ≤
        C_row2 * probeLog N)
    (hInt_f : ∀ j ∈ T, IntegrableOn (fun t : ℝ =>
        P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω)))
        (Icc a b) volume)
    (hInt_g : ∀ j ∈ T, IntegrableOn (fun t : ℝ =>
        12 * G0 * (C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R +
          Cshift * (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
            Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ j (kmax j) / P.N) else 0)) /
          (P.N * ‖P.x i t - S.Y j t ω‖ ^ 3)) (Icc a b) volume) :
    ‖∑ j ∈ T, ∫ t in Icc a b,
        P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))‖ ≤
      12 * G0 * C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R *
        (C3 * probeLog N * probeH N) +
      12 * G0 * (8 * Cshift * A₀ * Real.sqrt (A₀ * probeLog N) * probeLog N *
        P.N ^ (-(1 + β) / 2) * (C_row2 * probeLog N)) := by
  classical
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht0P, ht1P, hPN, hcls⟩
  have hN1 : 1 < N := by omega
  have hL : 0 ≤ probeLog N := (probeLog_pos hN1).le
  have hhH : 0 ≤ probeH N := (probeH_pos hN1).le
  have hNposP : (0 : ℝ) < P.N := by
    rw [hPN]
    exact_mod_cast (by omega : 0 < N)
  let I : Fin N → ℝ := fun j => P.N⁻¹ * ∫ t in Icc a b,
    (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹
  let D : Fin N → ℝ := fun j => P.D_int i j (Icc a b)
  let Bf : Fin N → ℝ := fun j => Cshift *
    (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
      Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ j (kmax j) / P.N) else 0)
  let w : Fin N → ℝ := fun j => bulkWeight P B.T A₀ i j
  let W : Fin N → ℝ := fun j => bulkWeight P B.T A₀ j (kmax j)
  let F : Fin N → ℝ := fun j => ‖∫ t in Icc a b,
    P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))‖
  let K0 : ℝ := 12 * G0 * C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R
  let K1 : ℝ := 12 * G0
  have hPer : ∀ j ∈ T, F j ≤ K0 * I j + K1 * Bf j * I j := by
    intro j hj
    have hij : i ≠ j := by
      intro h
      apply hiT
      rw [h]
      exact hj
    have hrpos : ∀ t ∈ Icc a b, 0 < ‖P.x i t - P.x j t‖ := by
      intro t ht
      have htJ : t ∈ P.J := by
        rw [GroupSystem.J, ht0P, ht1P]
        exact ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
      simpa [GroupSystem.r] using P.hsep i j (by simp [hcls]) hij t htJ
    have hΔ_nn : 0 ≤ Bf j := by
      dsimp [Bf]
      by_cases hW : P.N ^ β < bulkWeight P B.T A₀ j (kmax j)
      · rw [if_pos hW]
        exact mul_nonneg hCshift (Real.sqrt_nonneg _)
      · rw [if_neg hW]
        simp
    have hper := secant_single_integral_le (N := P.N) hNposP
      (J' := Icc a b) measurableSet_Icc
      (Xi := P.x i) (Xj := P.x j) (Y := fun t => S.Y j t ω)
      (hqpos j hj) hrpos (hcut j hj)
      (bulkRho N γ) (G0 := G0) (C1 := C1) (L := probeLog N) (hH := probeH N)
      (R := R) (Δ := Bf j) hG0 hC1 hL hhH
      (fun t ht => bulkRho_nonneg (N := N) (by omega) (γ := γ) (t := t))
      (hρR) hΔ_nn (hshift j hj) (hInt_f j hj) (hInt_g j hj)
    calc
      F j = ‖∫ t in Icc a b,
          P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))‖ := rfl
      _ ≤ 12 * G0 * (C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R + Bf j) *
          (P.N⁻¹ * ∫ t in Icc a b, (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹) := hper
      _ = K0 * I j + K1 * Bf j * I j := by
          dsimp [K0, K1, I]
          ring
  have hD : ∀ j ∈ T, D j ≤ A₀ * probeLog N * w j := by
    intro j hj
    have hij : i ≠ j := by
      intro h
      apply hiT
      rw [h]
      exact hj
    have h := bulk_D_int_le_bulkWeight (B := B) (N := N) (Ω := Ω)
      (S := S) (ω := ω) (s := s) (P := P) hP hN3 hA₀ i j hij ha hab hb
    dsimp [D, w]
    exact h
  have hw_nn : ∀ j ∈ T, 0 ≤ w j := by
    intro j hj
    have hij : i ≠ j := by
      intro h
      apply hiT
      rw [h]
      exact hj
    dsimp [w]
    exact bulkWeight_nonneg_of_physical (B := B) (S := S) (ω := ω) (s := s)
      (P := P) hP hA₀ hN3 i j hij
  have hI_sum' : (∑ j ∈ T, I j) ≤ C3 * probeLog N * probeH N := by
    simpa [I] using hI_sum
  have hID' : ∀ j ∈ T, I j ≤ 8 * D j := by
    intro j hj
    simpa [I, D] using hID j hj
  have hRow2' : (∑ j ∈ T, (if P.N ^ β < W j then w j * W j else 0)) ≤
      C_row2 * probeLog N := by
    simpa [w, W] using hRow2
  have hPer' : ∀ j ∈ T, ‖F j‖ ≤ K0 * I j + K1 * Bf j * I j := by
    intro j hj
    have hnn : 0 ≤ F j := by dsimp [F]; exact norm_nonneg _
    have h := hPer j hj
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using h
  have hBf : ∀ j ∈ T, Bf j = Cshift *
      (if P.N ^ β < W j then
        Real.sqrt (A₀ * probeLog N * W j / P.N) else 0) := by
    intro j hj
    rfl
  have hK0_nn : 0 ≤ K0 := by
    dsimp [K0]
    positivity
  have hK1_nn : 0 ≤ K1 := by
    dsimp [K1]
    positivity
  have hsum := offS_secant_sum_bound T F I D Bf w W
    (A₀ := A₀) (L := probeLog N) (hH := probeH N) (C3 := C3) (C_row2 := C_row2)
    (Cshift := Cshift) (K0 := K0) (K1 := K1) (N := P.N) (β := β)
    hPer' hI_sum' hID' hD hBf hRow2' hK0_nn hK1_nn hCshift hA₀.le hL hNposP hw_nn
  have hF_norm : ‖∑ j ∈ T, F j‖ = ∑ j ∈ T, F j := by
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (Finset.sum_nonneg fun j hj => norm_nonneg _)
  have hsum' : ‖∑ j ∈ T, F j‖ ≤
      12 * G0 * C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R *
        (C3 * probeLog N * probeH N) +
      12 * G0 * (8 * Cshift * A₀ * Real.sqrt (A₀ * probeLog N) * probeLog N *
        P.N ^ (-(1 + β) / 2) * (C_row2 * probeLog N)) := by
    simpa [K0, K1] using hsum
  have hsum_le : (∑ j ∈ T, F j) ≤
      12 * G0 * C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R *
        (C3 * probeLog N * probeH N) +
      12 * G0 * (8 * Cshift * A₀ * Real.sqrt (A₀ * probeLog N) * probeLog N *
        P.N ^ (-(1 + β) / 2) * (C_row2 * probeLog N)) := by
    simpa [hF_norm] using hsum'
  have hnorm_sum : ‖∑ j ∈ T, ∫ t in Icc a b,
        P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))‖ ≤
      ∑ j ∈ T, F j := by
    exact norm_sum_le _ _
  exact le_trans hnorm_sum hsum_le

lemma delta_le_eps_r {A₀ L N W w r Cinv Cshift : ℝ}
    (hA₀ : 0 ≤ A₀) (hL : 0 < L) (hN : 0 < N)
    (hW : 0 ≤ W) (hw : 0 ≤ w) (hr : 0 < r)
    (hCinv : 0 ≤ Cinv) (hCshift : 0 ≤ Cshift)
    (hInv : r⁻¹ ≤ Cinv * Real.sqrt (A₀ * N * L * w))
    (hrow2 : w * W ≤ L ^ (-4 : ℝ)) :
    Cshift * Real.sqrt (A₀ * L * W / N) ≤
      (Cshift * Cinv * A₀ / L) * r := by
  have hALW_nn : 0 ≤ A₀ * L * W := by positivity
  have hALw_nn : 0 ≤ A₀ * L * w := by positivity
  have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := by positivity
  have hprod : Real.sqrt (A₀ * L * W / N) *
      Real.sqrt (A₀ * N * L * w) = A₀ * L * Real.sqrt (W * w) := by
    calc
      Real.sqrt (A₀ * L * W / N) * Real.sqrt (A₀ * N * L * w)
          = (Real.sqrt (A₀ * L * W) / Real.sqrt (N : ℝ)) *
              (Real.sqrt (A₀ * L * w) * Real.sqrt (N : ℝ)) := by
            rw [Real.sqrt_div hALW_nn (N : ℝ),
              show A₀ * N * L * w = (A₀ * L * w) * N by ring,
              Real.sqrt_mul hALw_nn]
      _ = Real.sqrt (A₀ * L * W) * Real.sqrt (A₀ * L * w) := by
            field_simp [hsqrtN_ne]
      _ = Real.sqrt ((A₀ * L * W) * (A₀ * L * w)) := by
            rw [← Real.sqrt_mul hALW_nn]
      _ = Real.sqrt ((A₀ * L) ^ 2 * (W * w)) := by ring_nf
      _ = Real.sqrt ((A₀ * L) ^ 2) * Real.sqrt (W * w) := by
            rw [Real.sqrt_mul (sq_nonneg (A₀ * L))]
      _ = (A₀ * L) * Real.sqrt (W * w) := by
            rw [Real.sqrt_sq (by positivity)]
  have hsqrtWw_le : Real.sqrt (W * w) ≤ L ^ (-2 : ℝ) := by
    calc
      Real.sqrt (W * w) ≤ Real.sqrt (L ^ (-4 : ℝ)) := by
            refine Real.sqrt_le_sqrt ?_
            simpa [mul_comm] using hrow2
      _ = L ^ (-2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
            congr 1
            ring
  have hprod_le : Real.sqrt (A₀ * L * W / N) * r⁻¹ ≤ Cinv * (A₀ / L) := by
    have h1 : Real.sqrt (A₀ * L * W / N) * r⁻¹ ≤
        Real.sqrt (A₀ * L * W / N) *
          (Cinv * Real.sqrt (A₀ * N * L * w)) :=
      mul_le_mul_of_nonneg_left hInv (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (A₀ * L * W / N) *
        (Cinv * Real.sqrt (A₀ * N * L * w)) =
        Cinv * (A₀ * L * Real.sqrt (W * w)) := by
      rw [← hprod]
      ring
    have h3 : Cinv * (A₀ * L * Real.sqrt (W * w)) ≤ Cinv * (A₀ * L * L ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsqrtWw_le (by positivity)) hCinv
    have h4 : Cinv * (A₀ * L * L ^ (-2 : ℝ)) = Cinv * (A₀ / L) := by
      rw [show L ^ (-2 : ℝ) = (L ^ 2)⁻¹ by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hL.le]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      field_simp [ne_of_gt hL]
    exact le_trans h1 (le_trans (by rw [h2]; exact h3) (le_of_eq h4))
  have hrne : r ≠ 0 := ne_of_gt hr
  calc
    Cshift * Real.sqrt (A₀ * L * W / N)
        = (Cshift * Real.sqrt (A₀ * L * W / N) * r⁻¹) * r := by
          field_simp [hrne]
    _ ≤ (Cshift * Cinv * A₀ / L) * r := by
          refine mul_le_mul_of_nonneg_right ?_ hr.le
          calc
            Cshift * Real.sqrt (A₀ * L * W / N) * r⁻¹
                = Cshift * (Real.sqrt (A₀ * L * W / N) * r⁻¹) := by ring
            _ ≤ Cshift * (Cinv * (A₀ / L)) :=
                mul_le_mul_of_nonneg_left hprod_le hCshift
            _ = Cshift * Cinv * A₀ / L := by ring

lemma cutoff_ratio_of_shift_indicator
    {β N A₀ L hH ρ R C1 Cshift Cinv G0 W w q r s : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hA₀ : 0 ≤ A₀) (hhH : 0 ≤ hH)
    (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    (hG0 : 0 ≤ G0) (hC1 : 0 ≤ C1) (hCshift : 0 ≤ Cshift) (hCinv : 0 ≤ Cinv)
    (hW : 0 ≤ W) (hw : 0 ≤ w) (hr : 0 < r) (hq : 0 ≤ q) (hqR : 10 * R ≤ q)
    (hρR : ρ ≤ R)
    (hInv : r⁻¹ ≤ Cinv * Real.sqrt (A₀ * N * L * w))
    (hrow2 : (N : ℝ) ^ β < W → w * W ≤ L ^ (-4 : ℝ))
    (hg0_le_R : G0 * C1 * L * Real.sqrt hH * hH * R ≤ R)
    (hε_le : G0 * Cshift * Cinv * A₀ / L ≤ 1 / 4)
    (hshift : s ≤ G0 * (C1 * L * Real.sqrt hH * hH * ρ +
        Cshift * (if (N : ℝ) ^ β < W then Real.sqrt (A₀ * L * W / N) else 0)))
    (hq_le : q ≤ r + s) (hr_le : r ≤ q + s) :
    q / 2 ≤ r ∧ r ≤ 2 * q := by
  let g0 : ℝ := G0 * C1 * L * Real.sqrt hH * hH * R
  let ε : ℝ := G0 * Cshift * Cinv * A₀ / L
  have hε_nn : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have hcoefA : 0 ≤ G0 * C1 * L * Real.sqrt hH * hH := by positivity
  have hAterm : G0 * (C1 * L * Real.sqrt hH * hH * ρ) ≤ g0 := by
    have h := mul_le_mul_of_nonneg_left hρR hcoefA
    dsimp [g0]
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hs : s ≤ g0 + ε * r := by
    by_cases hWβ : (N : ℝ) ^ β < W
    · have hdelta := delta_le_eps_r (A₀ := A₀) (L := L) (N := N)
        (W := W) (w := w) (r := r) (Cinv := Cinv) (Cshift := G0 * Cshift)
        hA₀ hL hN hW hw hr hCinv (mul_nonneg hG0 hCshift) hInv (hrow2 hWβ)
      have hdelta' : G0 * Cshift * Real.sqrt (A₀ * L * W / N) ≤ ε * r := by
        have h := hdelta
        dsimp [ε]
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      have hshift' : s ≤ G0 * (C1 * L * Real.sqrt hH * hH * ρ) +
          G0 * Cshift * Real.sqrt (A₀ * L * W / N) := by
        have h := hshift
        simp only [hWβ, if_true] at h
        have hdist : G0 * (C1 * L * Real.sqrt hH * hH * ρ +
            Cshift * Real.sqrt (A₀ * L * W / N)) =
            G0 * (C1 * L * Real.sqrt hH * hH * ρ) +
              G0 * Cshift * Real.sqrt (A₀ * L * W / N) := by ring
        rwa [hdist] at h
      linarith
    · have hshift' : s ≤ G0 * (C1 * L * Real.sqrt hH * hH * ρ) := by
        have h := hshift
        simp only [hWβ, if_false, mul_zero, add_zero] at h
        exact h
      have hge : g0 ≤ g0 + ε * r := le_add_of_nonneg_right (mul_nonneg hε_nn hr.le)
      linarith
  exact cutoff_ratio_of_shift hq hr.le hqR hg0_le_R hε_nn hε_le hq_le hr_le hs

lemma bulk_exists_log_pow_le_rpow {a : ℝ} (ha : 0 < a) (K : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      A * (Real.log (N : ℝ)) ^ K ≤ (N : ℝ) ^ a := by
  classical
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have htend_half : Tendsto (fun N : ℕ => (N : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    have hev : ∀ᶠ N : ℕ in atTop, A ≤ (N : ℝ) ^ a :=
      htend.eventually (eventually_ge_atTop A)
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N0, fun N hN => ?_⟩
    simpa using hN0 N hN
  · let ε : ℝ := a / (2 * (K : ℝ))
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hεK : ε * (K : ℝ) = a / 2 := by
      dsimp [ε]
      field_simp
    have hev : ∀ᶠ N : ℕ in atTop, A / ε ^ K ≤ (N : ℝ) ^ (a / 2) :=
      htend_half.eventually (eventually_ge_atTop (A / ε ^ K))
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max 2 N1, fun N hN => ?_⟩
    have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
    have hN1' : N1 ≤ N := (le_max_right _ _).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hlogNn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
    have hL := Real.log_le_rpow_div (x := (N : ℝ)) hNpos.le hε
    have hpow_le : (Real.log (N : ℝ)) ^ K ≤ ((N : ℝ) ^ ε / ε) ^ K :=
      pow_le_pow_left₀ hlogNn hL K
    have hpow_eq : ((N : ℝ) ^ ε / ε) ^ K = (N : ℝ) ^ (a / 2) / ε ^ K := by
      rw [div_pow]
      congr 1
      rw [show ((N : ℝ) ^ ε) ^ K = ((N : ℝ) ^ ε) ^ (K : ℝ) from
        (Real.rpow_natCast ((N : ℝ) ^ ε) K).symm]
      rw [← Real.rpow_mul hNpos.le ε (K : ℝ), hεK]
    have hbound : A * (Real.log (N : ℝ)) ^ K ≤ A * ((N : ℝ) ^ (a / 2) / ε ^ K) :=
      mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow_eq) hA
    have hstep : A * ((N : ℝ) ^ (a / 2) / ε ^ K) ≤ (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (a / 2) := by
      have := hN1 N hN1'
      have h1 : 0 ≤ (N : ℝ) ^ (a / 2) := Real.rpow_nonneg hNpos.le _
      have h2 : A * ((N : ℝ) ^ (a / 2) / ε ^ K) = (A / ε ^ K) * (N : ℝ) ^ (a / 2) := by
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right this h1
    have hsq : (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (a / 2) = (N : ℝ) ^ a := by
      rw [← Real.rpow_add hNpos (a / 2) (a / 2)]
      congr 1
      ring
    exact hbound.trans (hstep.trans_eq hsq)

lemma bulk_true_forces_S_bound (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ Ct Ccard R : ℝ} {G : SimpleGraph (Fin N)} {s' : ℝ}
    (hN3 : 3 ≤ N) (hs'0 : 0 ≤ s') (hs's : s' ≤ s)
    (hL : 2 ≤ probeLog N) (hA₀ : 0 < A₀) (hCt : 0 ≤ Ct)
    (i : Fin N) (A : Finset (Fin N))
    (hAdm : IsBulkAdmissible G (bulkK0 β) i A)
    (hG : ∀ j l : Fin N, G.Adj j l ↔
      j ≠ l ∧ P.N ^ β < bulkWeight P B.T A₀ j l)
    (hw0 : ∀ a b, a ≠ b → 0 ≤ bulkWeight P B.T A₀ a b)
    (Tset : Finset (Fin N)) (hTsub : Tset ⊆ Finset.univ.erase i)
    (hTnotA : ∀ j ∈ Tset, j ∉ A)
    (hTcard : (Tset.card : ℝ) ≤ Ccard * (N : ℝ) * R ^ 2 * probeH N)
    (J' : Set ℝ) (hJmeas : MeasurableSet J') (hJsub : J' ⊆ Icc (0 : ℝ) s')
    (hTrace : ∀ t, t ∈ Icc (0 : ℝ) s' → ∀ i j : Fin N, i ≠ j →
      P.I_int i j (Icc (0 : ℝ) t) ≤
        Ct * Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ i j / (N : ℝ))) :
    ‖∑ j ∈ Tset, ∫ u in J', bulkPairForce P i j u‖ ≤
      Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
        (Real.sqrt ((Tset.card : ℝ) *
            (∑ j ∈ Tset, min 1 (bulkWeight P B.T A₀ i j))) +
          (∑ j ∈ Tset, min 1 (bulkWeight P B.T A₀ i j)) * (N : ℝ) ^ (β / 2)) := by
  classical
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht0P, ht1P, hPN, hcls⟩
  have hN1 : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1)
  have hLpos : 0 < probeLog N := probeLog_pos hN1
  have hterm : ∀ j ∈ Tset, ‖∫ u in J', bulkPairForce P i j u‖ ≤
      P.I_int i j J' := by
    intro j _hj
    calc
      ‖∫ u in J', bulkPairForce P i j u‖
          ≤ ∫ u in J', ‖bulkPairForce P i j u‖ := by
            simpa using MeasureTheory.norm_integral_le_integral_norm
              (μ := volume.restrict J') (f := fun u => bulkPairForce P i j u)
      _ = ∫ u in J', P.N⁻¹ * (P.r i j u ^ 2)⁻¹ := by
            refine integral_congr_ae ?_
            refine Filter.Eventually.of_forall fun u => ?_
            dsimp only
            rw [norm_bulkPairForce]
      _ = P.I_int i j J' := by
            unfold GroupSystem.I_int
            rw [integral_const_mul]
  have hsum_norm : ‖∑ j ∈ Tset, ∫ u in J', bulkPairForce P i j u‖ ≤
      ∑ j ∈ Tset, P.I_int i j J' := by
    calc
      ‖∑ j ∈ Tset, ∫ u in J', bulkPairForce P i j u‖
          ≤ ∑ j ∈ Tset, ‖∫ u in J', bulkPairForce P i j u‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Tset, P.I_int i j J' := Finset.sum_le_sum hterm
  have hw_nn : ∀ j ∈ Tset, 0 ≤ bulkWeight P B.T A₀ i j := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp (hTsub hj)).1
    exact hw0 i j (Ne.symm hji)
  have hw_beta : ∀ j ∈ Tset, bulkWeight P B.T A₀ i j ≤ P.N ^ β := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp (hTsub hj)).1
    by_contra hle
    push_neg at hle
    have hadj : G.Adj i j := (hG i j).mpr ⟨Ne.symm hji, hle⟩
    exact hTnotA j hj (hAdm.2.1 j hadj)
  have hI : ∀ j ∈ Tset, P.I_int i j J' ≤
      Ct * Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ i j / (N : ℝ)) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp (hTsub hj)).1
    have hint := integrableOn_inv_bulkR_Icc (B := B) (S := S) (ω := ω) (s := s)
      (P := P) hP (Ne.symm hji) hs'0 hs's
    have hmono := GroupSystem.I_int_mono_of_subset P i j hJsub hint
    have htr := hTrace s' ⟨hs'0, le_rfl⟩ i j (Ne.symm hji)
    exact le_trans hmono htr
  have hw_beta' : ∀ j ∈ Tset, bulkWeight P B.T A₀ i j ≤ (N : ℝ) ^ β := by
    intro j hj
    simpa [hPN] using hw_beta j hj
  have hbound := sum_trace_bound Tset (fun j => bulkWeight P B.T A₀ i j)
    (fun j => P.I_int i j J') hA₀.le hLpos.le hNpos hCt hw_nn hw_beta' hI
  exact le_trans hsum_norm hbound

lemma bulk_strongTerm_absorption {β γ A₀ Cstar Ct C : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hA₀ : 0 ≤ A₀)
    (hCstar : 0 ≤ Cstar) (hCt : 0 ≤ Ct) (hC : 0 < C) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ R : ℝ,
      (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R →
        Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
          (Real.exp (2 * Cstar) * probeLog N * (N : ℝ) ^ (β / 2)) ≤
        C * R * probeLog N * Real.sqrt (probeH N) := by
  classical
  have hgap : 0 < γ - β / 2 := by linarith
  obtain ⟨N1, hN1⟩ := bulk_exists_log_pow_le_rpow hgap 1
    (Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) / C) (by positivity)
  refine ⟨max N1 3, fun N hN R hR => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hN1nat : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1nat)
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hLgt1 : 1 < probeLog N := by
    simpa [probeLog] using one_lt_log_of_three_le hN3r
  have hL1 : 1 ≤ probeLog N := le_of_lt hLgt1
  have hLpos : 0 < probeLog N := lt_of_lt_of_le zero_lt_one hL1
  have hAabs : (Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) / C) * probeLog N ≤
      (N : ℝ) ^ (γ - β / 2) := by
    simpa [probeLog] using hN1 N hN1'
  have hmultC : Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) * probeLog N ≤
      C * (N : ℝ) ^ (γ - β / 2) := by
    have h := mul_le_mul_of_nonneg_left hAabs hC.le
    have hCA : C * ((Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) / C) * probeLog N) =
        Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) * probeLog N := by
      field_simp [ne_of_gt hC]
    rwa [hCA] at h
  have hLhalf_nn : 0 ≤ (probeLog N) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hNb_nn : 0 ≤ (N : ℝ) ^ (β / 2) := Real.rpow_nonneg hNpos.le _
  have hmult := mul_le_mul_of_nonneg_right hmultC (mul_nonneg hLhalf_nn hNb_nn)
  have hL32 : probeLog N * (probeLog N) ^ (1 / 2 : ℝ) =
      (probeLog N) ^ (3 / 2 : ℝ) := by
    have h := Real.rpow_add hLpos 1 (1 / 2)
    rw [Real.rpow_one] at h
    have h' : (probeLog N) ^ (1 + 1 / 2 : ℝ) = (probeLog N) ^ (3 / 2 : ℝ) := by
      congr 1
      norm_num
    exact h.symm.trans h'
  have hNag : (N : ℝ) ^ (γ - β / 2) * (N : ℝ) ^ (β / 2) = (N : ℝ) ^ γ := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hLhs : (Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) * probeLog N) *
      ((probeLog N) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (β / 2)) =
      Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) * (probeLog N) ^ (3 / 2 : ℝ) *
        (N : ℝ) ^ (β / 2) := by
    rw [← hL32]
    ring
  have hRhs : (C * (N : ℝ) ^ (γ - β / 2)) *
      ((probeLog N) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (β / 2)) =
      C * (N : ℝ) ^ γ * (probeLog N) ^ (1 / 2 : ℝ) := by
    calc
      (C * (N : ℝ) ^ (γ - β / 2)) *
          ((probeLog N) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (β / 2))
          = C * (probeLog N) ^ (1 / 2 : ℝ) *
              ((N : ℝ) ^ (γ - β / 2) * (N : ℝ) ^ (β / 2)) := by ring
      _ = C * (probeLog N) ^ (1 / 2 : ℝ) * (N : ℝ) ^ γ := by rw [hNag]
      _ = C * (N : ℝ) ^ γ * (probeLog N) ^ (1 / 2 : ℝ) := by ring
  rw [hLhs, hRhs] at hmult
  have hLpow : (probeLog N) ^ (1 / 2 : ℝ) ≤ (probeLog N) ^ (3 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hCγ_nn : 0 ≤ C * (N : ℝ) ^ γ := by positivity
  have hstep2 : Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) *
        (probeLog N) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (β / 2) ≤
      C * (N : ℝ) ^ γ * (probeLog N) ^ (3 / 5 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hLpow hCγ_nn
    linarith
  have hNhalf_nn : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hstep3 := mul_le_mul_of_nonneg_left hstep2 hNhalf_nn
  have hNexp : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ γ =
      (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
    exact (Real.rpow_add hNpos (-(1 / 2 : ℝ)) γ).symm
  have hRHS1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (C * (N : ℝ) ^ γ *
        (probeLog N) ^ (3 / 5 : ℝ)) =
      C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (probeLog N) ^ (3 / 5 : ℝ) := by
    calc
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * (C * (N : ℝ) ^ γ * (probeLog N) ^ (3 / 5 : ℝ))
          = C * (probeLog N) ^ (3 / 5 : ℝ) *
              ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ γ) := by ring
      _ = C * (probeLog N) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by rw [hNexp]
      _ = C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (probeLog N) ^ (3 / 5 : ℝ) := by ring
  have hstep4 : (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) *
          (probeLog N) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (β / 2)) ≤
      C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (probeLog N) ^ (3 / 5 : ℝ) := by
    rw [hRHS1] at hstep3
    exact hstep3
  have hsqrt_h : Real.sqrt (probeH N) = (probeLog N) ^ (-(2 / 5 : ℝ)) := by
    unfold probeH
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
    congr 1
    ring
  have hL35 : probeLog N * (probeLog N) ^ (-(2 / 5 : ℝ)) =
      (probeLog N) ^ (3 / 5 : ℝ) := by
    have h := Real.rpow_add hLpos 1 (-(2 / 5 : ℝ))
    rw [Real.rpow_one] at h
    have h' : (probeLog N) ^ (1 + -(2 / 5 : ℝ)) = (probeLog N) ^ (3 / 5 : ℝ) := by
      congr 1
      norm_num
    exact h.symm.trans h'
  have hRHS2 : C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (probeLog N) ^ (3 / 5 : ℝ) =
      C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * probeLog N * Real.sqrt (probeH N) := by
    rw [← hL35, ← hsqrt_h]
    ring
  have hRHS_ge : C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * probeLog N *
        Real.sqrt (probeH N) ≤
      C * R * probeLog N * Real.sqrt (probeH N) := by
    have hpos : 0 ≤ C * probeLog N * Real.sqrt (probeH N) := by
      have hh : 0 ≤ Real.sqrt (probeH N) := Real.sqrt_nonneg _
      positivity
    have h := mul_le_mul_of_nonneg_left hR hpos
    have h1 : C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * probeLog N *
        Real.sqrt (probeH N) =
        (C * probeLog N * Real.sqrt (probeH N)) *
          (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by ring
    have h2 : C * R * probeLog N * Real.sqrt (probeH N) =
        (C * probeLog N * Real.sqrt (probeH N)) * R := by ring
    rw [h1, h2]
    exact h
  have hsqrtN_inv : (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_neg hNpos.le (1 / 2)).symm
  have hsqrt_eq : Real.sqrt (A₀ * probeLog N / (N : ℝ)) =
      Real.sqrt A₀ * (probeLog N) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div (mul_nonneg hA₀ hLpos.le), Real.sqrt_mul hA₀]
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow (probeLog N), hsqrtN_inv]
  have hhalf_mul : (probeLog N) ^ (1 / 2 : ℝ) * probeLog N =
      (probeLog N) ^ (3 / 2 : ℝ) := by
    rw [mul_comm, hL32]
  have hLHS_eq : Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
      (Real.exp (2 * Cstar) * probeLog N * (N : ℝ) ^ (β / 2)) =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) *
          (probeLog N) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (β / 2)) := by
    calc
      Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
          (Real.exp (2 * Cstar) * probeLog N * (N : ℝ) ^ (β / 2))
          = Ct * (Real.sqrt A₀ * (probeLog N) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) *
              (Real.exp (2 * Cstar) * probeLog N * (N : ℝ) ^ (β / 2)) := by rw [hsqrt_eq]
      _ = Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) *
            ((probeLog N) ^ (1 / 2 : ℝ) * probeLog N) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (β / 2)) := by ring
      _ = Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) *
            (probeLog N) ^ (3 / 2 : ℝ) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (β / 2)) := by rw [hhalf_mul]
      _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) *
              (probeLog N) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (β / 2)) := by ring
  rw [hLHS_eq]
  calc
    (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Ct * Real.sqrt A₀ * Real.exp (2 * Cstar) *
          (probeLog N) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (β / 2))
        ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (probeLog N) ^ (3 / 5 : ℝ) := hstep4
    _ = C * (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * probeLog N *
          Real.sqrt (probeH N) := hRHS2
    _ ≤ C * R * probeLog N * Real.sqrt (probeH N) := hRHS_ge

/-- If the remainder bound holds on `[0, σ]` and `C₁ L √h ρ(σ) ≤ R L²`, then the
prefix test group on `[0, σ]` is a probe member at scale `R` for every label in the
union of one or two strong components. -/
theorem exists_probeMember_of_remainderBound
    (hP : IsPhysicalSystem B S ω s P)
    {β γ C1 : ℝ} {G : SimpleGraph (Fin N)} {U : Finset (Fin N)} {σ R : ℝ}
    (hN3 : 3 ≤ N) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s)
    (hU : IsUnionOfOneOrTwoStrongComponents G U)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ σ →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ σ ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hRpos : 0 < R)
    (hRsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ σ ≤
      R * (probeLog N) ^ 2)
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (j : Fin N) (hjU : j ∈ U) :
    ∃ (m : ℕ) (e : Fin m → Fin N) (TG : TestGroup m) (i : Fin m),
      e i = j ∧ IsProbeMember B N (bulkKStar β) R σ TG i := by
  classical
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0P, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  have hN1 : 1 < N := by omega
  have hlogpos : 0 < probeLog N := probeLog_pos hN1
  have hhpos : 0 < probeH N := probeH_pos hN1
  obtain ⟨m, e, TG, he, hmle, hmem, hTGt0, hTGt1, hTGN, hTGL0, hTGC0,
    hTGEmax, hTGG, hTGcls, hxagree, hvagree, hgagree, hFagree⟩ :=
    formsBulkTestGroupOn_prefix_of_remainderBound (s' := σ) (U := U)
      (β := β) (γ := γ) (C1 := C1) hP hN3 hσ0 hσs G hU hcomp hC1 hrem hsmall
      hSupport hSep0
  obtain ⟨i, hei⟩ := (hmem j).mp hjU
  have hadm : ∀ i : Fin m,
      IsBulkAdmissible G (bulkK0 β) (e i) (U.erase (e i)) := by
    intro i
    rcases hU with ⟨a, b, hUeq⟩
    have hiU : e i ∈ bulkStrongComponent G a ∪ bulkStrongComponent G b := by
      rw [← hUeq]
      exact (hmem (e i)).mpr ⟨i, rfl⟩
    have h := erase_union_mem_admissible G (bulkK0 β) a b hiU hcomp
    simpa [hUeq] using h
  have hnet : IsNetGroup B.E B.L0 B.C0 B.Emax (R * (probeLog N) ^ 2) (N : ℝ) σ TG.cls TG := by
    refine ⟨?_, hTGt1, hTGL0, hTGC0, hTGEmax, hTGG, rfl, hFagree, ?_⟩
    · rw [hTGN, hPN]
    · intro i t ht
      have ht' : t ∈ Icc (0 : ℝ) σ := by
        rw [GroupSystem.J, hTGt0, hTGt1] at ht
        exact ht
      rw [hgagree i t ht']
      have hb := hrem (e i) (U.erase (e i)) (hadm i) t ht'.1 ht'.2
      have hmono : bulkRho N γ t ≤ bulkRho N γ σ := bulkRho_le_of_le hN1 ht'.2
      have hcoef : 0 ≤ C1 * probeLog N * Real.sqrt (probeH N) := by
        have hL : 0 ≤ probeLog N := le_of_lt hlogpos
        have hh : 0 ≤ Real.sqrt (probeH N) := Real.sqrt_nonneg _
        positivity
      have hle := mul_le_mul_of_nonneg_left hmono hcoef
      exact le_trans hb (le_trans hle hRsmall)
  refine ⟨m, e, TG, i, hei, hmle, hnet⟩

end ProbeMemberConstruction

/-! ### Choosing the dyadic scale for the short-interval estimate -/

lemma exists_dyadicScale_between {N : ℕ} {γ σ : ℝ} (hN3 : 3 ≤ N) (hγ : 0 < γ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hscale : 1 / probeH N + Real.log 2 ≤ γ * probeLog N) :
    ∃ r : Fin (dyadicScaleCount N γ),
      bulkRho N γ σ ≤ dyadicScaleList N γ r ∧
        dyadicScaleList N γ r ≤ 2 * bulkRho N γ σ := by
  have hN1 : 1 < N := by omega
  have hh : 0 < probeH N := probeH_pos hN1
  have hlogN : 0 < probeLog N := probeLog_pos hN1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1)
  set A : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) with hAdef
  have hApos : 0 < A := by rw [hAdef]; exact Real.rpow_pos_of_pos hNpos _
  set x : ℝ := σ / (probeH N * Real.log 2) with hxdef
  have hxnonneg : 0 ≤ x := div_nonneg hσ0 (mul_pos hh hlog2).le
  let r0 : ℕ := Nat.ceil x
  have hr_lt : (r0 : ℝ) < γ * probeLog N / Real.log 2 := by
    have hceil : (r0 : ℝ) < x + 1 := Nat.ceil_lt_add_one hxnonneg
    have hx_le : x ≤ 1 / (probeH N * Real.log 2) := by
      rw [hxdef]
      exact div_le_div_of_nonneg_right hσ1 (le_of_lt (mul_pos hh hlog2))
    have h1 : 1 / (probeH N * Real.log 2) + 1 =
        (1 / probeH N + Real.log 2) / Real.log 2 := by
      field_simp [ne_of_gt hh, ne_of_gt hlog2]
    have h2 : (1 / probeH N + Real.log 2) / Real.log 2 ≤
        γ * probeLog N / Real.log 2 :=
      div_le_div_of_nonneg_right hscale (le_of_lt hlog2)
    linarith
  have hr_le_floor : r0 ≤ Nat.floor (γ * probeLog N / Real.log 2) := by
    apply Nat.le_floor
    exact hr_lt.le
  have hr_lt_count : r0 < dyadicScaleCount N γ := by
    have hfloor : r0 ≤ Nat.floor (γ * Real.log (N : ℝ) / Real.log 2) := by
      simpa [probeLog] using hr_le_floor
    unfold dyadicScaleCount
    omega
  let r : Fin (dyadicScaleCount N γ) := ⟨r0, hr_lt_count⟩
  refine ⟨r, ?_, ?_⟩
  · have hx_le_r : x ≤ (r0 : ℝ) := Nat.le_ceil x
    have hmul : σ ≤ (r0 : ℝ) * (probeH N * Real.log 2) := by
      have h := mul_le_mul_of_nonneg_right hx_le_r (le_of_lt (mul_pos hh hlog2))
      have h' : x * (probeH N * Real.log 2) = σ := by
        rw [hxdef]
        field_simp [ne_of_gt hh, ne_of_gt hlog2]
      linarith
    have hdiv : σ / probeH N ≤ (r0 : ℝ) * Real.log 2 := by
      rw [div_le_iff₀ hh]
      nlinarith [hmul]
    have hexp_le : Real.exp (σ / probeH N) ≤ (2 : ℝ) ^ r0 := by
      calc
        Real.exp (σ / probeH N) ≤ Real.exp ((r0 : ℝ) * Real.log 2) :=
          Real.exp_le_exp.mpr hdiv
        _ = Real.exp (Real.log 2) ^ r0 := by rw [Real.exp_natCast_mul]
        _ = (2 : ℝ) ^ r0 := by rw [Real.exp_log (by norm_num)]
    unfold dyadicScaleList dyadicScale bulkRho
    change A * Real.exp (σ / probeH N) ≤ (2 : ℝ) ^ (r : ℕ) * A
    have hrval : (r : ℕ) = r0 := rfl
    rw [hrval]
    calc
      A * Real.exp (σ / probeH N) ≤ A * (2 : ℝ) ^ r0 :=
        mul_le_mul_of_nonneg_left hexp_le (le_of_lt hApos)
      _ = (2 : ℝ) ^ r0 * A := by ring
  · have hxm : x * Real.log 2 = σ / probeH N := by
      rw [hxdef]
      field_simp [ne_of_gt hh, ne_of_gt hlog2]
    have hlt : (r0 : ℝ) * Real.log 2 < σ / probeH N + Real.log 2 := by
      have hceil : (r0 : ℝ) < x + 1 := Nat.ceil_lt_add_one hxnonneg
      have h1 : (r0 : ℝ) * Real.log 2 < (x + 1) * Real.log 2 :=
        mul_lt_mul_of_pos_right hceil hlog2
      have h2 : (x + 1) * Real.log 2 = σ / probeH N + Real.log 2 := by
        rw [add_mul, one_mul, hxm]
      linarith
    have hexp_lt : Real.exp ((r0 : ℝ) * Real.log 2) <
        2 * Real.exp (σ / probeH N) := by
      calc
        Real.exp ((r0 : ℝ) * Real.log 2) <
            Real.exp (σ / probeH N + Real.log 2) :=
          Real.exp_lt_exp.mpr hlt
        _ = Real.exp (σ / probeH N) * Real.exp (Real.log 2) := by rw [Real.exp_add]
        _ = Real.exp (σ / probeH N) * 2 := by rw [Real.exp_log (by norm_num)]
        _ = 2 * Real.exp (σ / probeH N) := by ring
    have hpow_le : (2 : ℝ) ^ r0 ≤ 2 * Real.exp (σ / probeH N) := by
      calc
        (2 : ℝ) ^ r0 = Real.exp ((r0 : ℝ) * Real.log 2) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
        _ ≤ 2 * Real.exp (σ / probeH N) := le_of_lt hexp_lt
    unfold dyadicScaleList dyadicScale bulkRho
    change (2 : ℝ) ^ (r : ℕ) * A ≤ 2 * (A * Real.exp (σ / probeH N))
    have hrval : (r : ℕ) = r0 := rfl
    rw [hrval]
    calc
      (2 : ℝ) ^ r0 * A ≤ (2 * Real.exp (σ / probeH N)) * A :=
        mul_le_mul_of_nonneg_right hpow_le (le_of_lt hApos)
      _ = 2 * (A * Real.exp (σ / probeH N)) := by ring

/-! ### The exceptional index set of Step 3 -/

noncomputable def bulkExceptionalSet {N : ℕ} (P : GroupSystem N) (T A₀ β : ℝ)
    (i : Fin N) (A : Finset (Fin N)) (kmax : Fin N → Fin N) (H : Finset (Fin N)) :
    Finset (Fin N) :=
  H ∪ (A ∪ {i}) ∪
    (Finset.univ.filter (fun j : Fin N =>
      j ≠ i ∧ (1 : ℝ) ≤ bulkWeight P T A₀ i j)) ∪
    (Finset.univ.filter (fun j : Fin N =>
      j ≠ i ∧ P.N ^ β < bulkWeight P T A₀ j (kmax j) ∧
        kmax j ≠ i ∧
        (probeLog N) ^ (-4 : ℝ) ≤
          bulkWeight P T A₀ i j * bulkWeight P T A₀ j (kmax j)))

lemma card_bulkExceptionalSet_le {N : ℕ} (P : GroupSystem N) (T A₀ β Cstar : ℝ)
    (i : Fin N) (A : Finset (Fin N)) (kmax : Fin N → Fin N) (H : Finset (Fin N))
    (hN3 : 3 ≤ N) (hL : 2 ≤ probeLog N) (hβ : 0 < β) (hCstar : 0 ≤ Cstar)
    (hA₀ : 0 < A₀) (hPN : P.N = (N : ℝ))
    (harm : bulkArmCondition P T A₀ (Nat.floor (probeLog N)) Cstar)
    (htree : bulkTreeCondition P T A₀ (bulkK0 β))
    (hk_ne : ∀ j, kmax j ≠ j)
    (hk_max : ∀ j l, l ≠ j →
      bulkWeight P T A₀ j l ≤ bulkWeight P T A₀ j (kmax j))
    (hw0 : ∀ a b, a ≠ b → 0 ≤ bulkWeight P T A₀ a b) :
    ((bulkExceptionalSet P T A₀ β i A kmax H).card : ℝ) ≤
      (H.card : ℝ) + ((A.card : ℝ) + 1) +
        Real.exp (2 * Cstar) * probeLog N +
        (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 := by
  classical
  set S2 : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
    j ≠ i ∧ (1 : ℝ) ≤ bulkWeight P T A₀ i j) with hS2
  set S3 : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
    j ≠ i ∧ P.N ^ β < bulkWeight P T A₀ j (kmax j) ∧
      kmax j ≠ i ∧
      (probeLog N) ^ (-4 : ℝ) ≤
        bulkWeight P T A₀ i j * bulkWeight P T A₀ j (kmax j)) with hS3
  have hcard_nat : (bulkExceptionalSet P T A₀ β i A kmax H).card ≤
      H.card + (A.card + 1) + S2.card + S3.card := by
    unfold bulkExceptionalSet
    rw [hS2, hS3]
    have h1 := Finset.card_union_le
      (H ∪ (A ∪ {i}) ∪
        (Finset.univ.filter (fun j : Fin N =>
          j ≠ i ∧ (1 : ℝ) ≤ bulkWeight P T A₀ i j)))
      (Finset.univ.filter (fun j : Fin N =>
        j ≠ i ∧ P.N ^ β < bulkWeight P T A₀ j (kmax j) ∧
          kmax j ≠ i ∧
          (probeLog N) ^ (-4 : ℝ) ≤
            bulkWeight P T A₀ i j * bulkWeight P T A₀ j (kmax j)))
    have h2 := Finset.card_union_le (((H ∪ (A ∪ {i})) :
      Finset (Fin N))) (Finset.univ.filter (fun j : Fin N =>
        j ≠ i ∧ (1 : ℝ) ≤ bulkWeight P T A₀ i j))
    have h3 := Finset.card_union_le H (A ∪ {i})
    have h4 := Finset.card_union_le A ({i} : Finset (Fin N))
    have h5 : ({i} : Finset (Fin N)).card = 1 := Finset.card_singleton i
    omega
  have hS2_le := card_strongSet_le P T A₀ Cstar hCstar hPN hL i harm hw0
  have hS3_le := card_rowTwoHeavy_le P T A₀ β Cstar hCstar hPN hL hβ i kmax
    hk_ne hk_max htree harm hw0
  have hcard_real : (bulkExceptionalSet P T A₀ β i A kmax H).card ≤
      (H.card : ℝ) + ((A.card : ℝ) + 1) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have h : ((bulkExceptionalSet P T A₀ β i A kmax H).card : ℝ) ≤
        ((H.card + (A.card + 1) + S2.card + S3.card : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    push_cast at h
    linarith
  have hS2' : (S2.card : ℝ) ≤ Real.exp (2 * Cstar) * probeLog N := by
    simpa [hS2] using hS2_le
  have hS3' : (S3.card : ℝ) ≤
      (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 := by
    simpa [hS3] using hS3_le
  linarith

/-! ### Step 3: probe congruence, remainder splitting, and short-interval bound -/

lemma probeBounds_of_agree_on_Icc {B : VlasovBackground} {N : ℕ}
    {X₁ X₁' X₂ X₂' : ℝ → R3} {Y U : Fin N → ℝ → R3} {R σ C : ℝ}
    (hX : ∀ t ∈ Icc (0 : ℝ) σ, X₁ t = X₂ t)
    (hX' : ∀ t ∈ Icc (0 : ℝ) σ, X₁' t = X₂' t) :
    (probeSingleBounds X₁ X₁' Y U R σ C → probeSingleBounds X₂ X₂' Y U R σ C) ∧
    (probeWindowBounds B X₁ X₁' Y U R σ C → probeWindowBounds B X₂ X₂' Y U R σ C) := by
  have hR_eq : ∀ j t, t ∈ Icc (0 : ℝ) σ → probeR X₁ (Y j) t = probeR X₂ (Y j) t := by
    intro j t ht; unfold probeR; rw [hX t ht]
  have hD_eq : ∀ j t, t ∈ Icc (0 : ℝ) σ → probeD R X₁' (U j) t = probeD R X₂' (U j) t := by
    intro j t ht; unfold probeD probeB; rw [hX' t ht]
  constructor
  · intro hS j
    have hdom : probeSingleDomain X₁ X₁' (Y j) (U j) R σ =
        probeSingleDomain X₂ X₂' (Y j) (U j) R σ := by
      ext t; simp only [probeSingleDomain, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨ht, hle⟩; exact ⟨ht, by rwa [← hD_eq j t ht, ← hR_eq j t ht]⟩
      · rintro ⟨ht, hle⟩; exact ⟨ht, by rwa [hD_eq j t ht, hR_eq j t ht]⟩
    have hae : ∀ᵐ t ∂(volume.restrict (probeSingleDomain X₂ X₂' (Y j) (U j) R σ)), t ∈ Icc (0 : ℝ) σ := by
      have hsub : probeSingleDomain X₂ X₂' (Y j) (U j) R σ ⊆ Icc (0 : ℝ) σ := Set.inter_subset_left
      exact ae_mono (Measure.restrict_mono hsub le_rfl) (ae_restrict_mem measurableSet_Icc)
    have hraw2 : ∀ ν, probeRawIntegral X₁ (Y j) (probeSingleDomain X₁ X₁' (Y j) (U j) R σ) ν =
        probeRawIntegral X₂ (Y j) (probeSingleDomain X₂ X₂' (Y j) (U j) R σ) ν := by
      intro ν; unfold probeRawIntegral; rw [hdom]
      refine integral_congr_ae ?_
      filter_upwards [hae] with t ht
      rw [hR_eq j t ht]
    simpa [hraw2 2, hraw2 3] using hS j
  · intro hW J' hJ'
    rcases hJ' with ⟨a, b, ha0, hab, hbσ, hlen, rfl⟩
    have hsub : Icc a b ⊆ Icc (0 : ℝ) σ := Icc_subset_Icc ha0 hbσ
    have hhits : probeHits X₁ X₁' Y U R (Icc a b) = probeHits X₂ X₂' Y U R (Icc a b) := by
      ext j; simp only [probeHits, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, hle⟩; exact ⟨t, ht, by rwa [← hR_eq j t (hsub ht), ← hD_eq j t (hsub ht)]⟩
      · rintro ⟨t, ht, hle⟩; exact ⟨t, ht, by rwa [hR_eq j t (hsub ht), hD_eq j t (hsub ht)]⟩
    have hdom_eq : ∀ j, Icc a b ∩ {t | probeD R X₁' (U j) t ≤ probeR X₁ (Y j) t} =
        Icc a b ∩ {t | probeD R X₂' (U j) t ≤ probeR X₂ (Y j) t} := by
      intro j; ext t; simp only [mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨ht, hle⟩; exact ⟨ht, by rwa [← hD_eq j t (hsub ht), ← hR_eq j t (hsub ht)]⟩
      · rintro ⟨ht, hle⟩; exact ⟨ht, by rwa [hD_eq j t (hsub ht), hR_eq j t (hsub ht)]⟩
    have hsing : ∀ j ν, probeSingularIntegral X₁ X₁' (Y j) (U j) R (Icc a b) ν =
        probeSingularIntegral X₂ X₂' (Y j) (U j) R (Icc a b) ν := by
      intro j ν
      unfold probeSingularIntegral probeRawIntegral
      rw [hdom_eq j]
      have hae : ∀ᵐ t ∂(volume.restrict (Icc a b ∩ {t | probeD R X₂' (U j) t ≤ probeR X₂ (Y j) t})),
          t ∈ Icc (0 : ℝ) σ :=
        ae_mono (Measure.restrict_mono (Set.inter_subset_left.trans hsub) le_rfl)
          (ae_restrict_mem measurableSet_Icc)
      refine integral_congr_ae ?_
      filter_upwards [hae] with t ht
      rw [hR_eq j t ht]
    have hfield : ∀ j, probeFieldIntegral X₁ X₁' (Y j) (U j) R (Icc a b) =
        probeFieldIntegral X₂ X₂' (Y j) (U j) R (Icc a b) := by
      intro j
      unfold probeFieldIntegral
      rw [hdom_eq j]
      have hae : ∀ᵐ t ∂(volume.restrict (Icc a b ∩ {t | probeD R X₂' (U j) t ≤ probeR X₂ (Y j) t})),
          t ∈ Icc (0 : ℝ) σ :=
        ae_mono (Measure.restrict_mono (Set.inter_subset_left.trans hsub) le_rfl)
          (ae_restrict_mem measurableSet_Icc)
      refine integral_congr_ae ?_
      filter_upwards [hae] with t ht
      rw [hX t ht]
    have hE : ∫ t in Icc a b, B.E t (X₁ t) = ∫ t in Icc a b, B.E t (X₂ t) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [hX t (hsub ht)]
    have hW' := hW (Icc a b) ⟨a, b, ha0, hab, hbσ, hlen, rfl⟩
    simpa [hhits, hsing, hfield, hE] using hW'

/-- Given the remainder bound on `[0, σ]` and a listed dyadic scale `r` with
`C1 L √h ρ(σ) ≤ R r * L²`, every particle `i` of the physical system satisfies both
`probeSingleBounds` and `probeWindowBounds` on `[0, σ]` at scale `R r`. -/
lemma exists_probeBounds_physical
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P)
    {β γ C1 Cprobe : ℝ} {G : SimpleGraph (Fin N)} {σ : ℝ}
    (hN3 : 3 ≤ N) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s)
    (hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β)
    (hC1 : 0 ≤ C1)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ σ →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)
    (hsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ σ ≤
      (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (r : Fin (dyadicScaleCount N γ))
    (hRsmall : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ σ ≤
      dyadicScaleList N γ r * (probeLog N) ^ 2)
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hgood : probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ)
      (dyadicScaleList N γ) ω)
    (i : Fin N) :
    probeSingleBounds (P.x i) (P.v i) (fun j t => S.Y j t ω) (fun j t => S.U j t ω)
      (dyadicScaleList N γ r) σ Cprobe ∧
    probeWindowBounds B (P.x i) (P.v i) (fun j t => S.Y j t ω) (fun j t => S.U j t ω)
      (dyadicScaleList N γ r) σ Cprobe := by
  classical
  have hPcopy := hP
  rcases hPcopy with ⟨hs0, hsT, ht0P, ht1P, hPN, hL0P, hcls, hF, hB, hgP, huv, hx0, hv0⟩
  have hN1 : 1 < N := by omega
  have hlogpos : 0 < probeLog N := probeLog_pos hN1
  have hhpos : 0 < probeH N := probeH_pos hN1
  let U : Finset (Fin N) := bulkStrongComponent G i ∪ bulkStrongComponent G i
  have hU : IsUnionOfOneOrTwoStrongComponents G U := ⟨i, i, rfl⟩
  obtain ⟨m, e, TG, he, hmle, hmem, hTGt0, hTGt1, hTGN, hTGL0, hTGC0,
    hTGEmax, hTGG, hTGcls, hxagree, hvagree, hgagree, hFagree⟩ :=
    formsBulkTestGroupOn_prefix_of_remainderBound (s' := σ) (U := U)
      (β := β) (γ := γ) (C1 := C1) hP hN3 hσ0 hσs G hU hcomp hC1 hrem hsmall
      hSupport hSep0
  have hiU : i ∈ U := Finset.mem_union_left _ (self_mem_bulkStrongComponent G i)
  obtain ⟨a, hea⟩ := (hmem i).mp hiU
  have hadm : ∀ p : Fin m, IsBulkAdmissible G (bulkK0 β) (e p) (U.erase (e p)) := by
    intro p
    have hpU : e p ∈ bulkStrongComponent G i ∪ bulkStrongComponent G i :=
      (hmem (e p)).mpr ⟨p, rfl⟩
    exact erase_union_mem_admissible G (bulkK0 β) i i hpU hcomp
  have hnet : IsNetGroup B.E B.L0 B.C0 B.Emax
      (dyadicScaleList N γ r * (Real.log (N : ℝ)) ^ 2) (N : ℝ) σ TG.cls TG := by
    refine ⟨?_, hTGt1, hTGL0, hTGC0, hTGEmax, hTGG, rfl, hFagree, ?_⟩
    · rw [hTGN, hPN]
    · intro p t ht
      have ht' : t ∈ Icc (0 : ℝ) σ := by
        rw [GroupSystem.J, hTGt0, hTGt1] at ht; exact ht
      rw [hgagree p t ht']
      have hb := hrem (e p) (U.erase (e p)) (hadm p) t ht'.1 ht'.2
      have hmono : bulkRho N γ t ≤ bulkRho N γ σ := bulkRho_le_of_le hN1 ht'.2
      have hcoef : 0 ≤ C1 * probeLog N * Real.sqrt (probeH N) := by
        have hL : 0 ≤ probeLog N := le_of_lt hlogpos
        have hh : 0 ≤ Real.sqrt (probeH N) := Real.sqrt_nonneg _
        positivity
      exact hb.trans ((mul_le_mul_of_nonneg_left hmono hcoef).trans hRsmall)
  have hmemProbe : IsProbeMember B N (bulkKStar β) (dyadicScaleList N γ r) σ TG a :=
    ⟨hmle, hnet⟩
  have hG := hgood r σ hσ0 (hσs.trans hsT) TG a hmemProbe
  have hagree := probeBounds_of_agree_on_Icc (B := B)
    (X₁ := TG.x a) (X₁' := TG.v a) (X₂ := P.x i) (X₂' := P.v i)
    (Y := fun j t => S.Y j t ω) (U := fun j t => S.U j t ω)
    (R := dyadicScaleList N γ r) (σ := σ) (C := Cprobe)
    (fun t ht => by simpa [hea] using hxagree a t ht)
    (fun t ht => by simpa [hea] using hvagree a t ht)
  exact ⟨hagree.1 hG.1, hagree.2 hG.2⟩

/-- Algebraic 4-term splitting of the remainder increment on `[a, b]` using an exceptional
index set `S_exc ⊇ A ∪ {i}` such that every `j ∉ S_exc` stays outside the cutoff on `[a, b]`. -/
lemma bulk_remainder_sub_split
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) (A S_exc : Finset (Fin N))
    (hAS : A ⊆ S_exc) (hiS : i ∈ S_exc)
    {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hR : 0 < R)
    (hNotHit : ∀ j : Fin N, j ∉ S_exc → ∀ t ∈ Icc a b,
      probeD R (P.v i) (fun u => S.U j u ω) t ≤ probeR (P.x i) (fun u => S.Y j u ω) t) :
    ‖bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a‖ ≤
      ‖∑ j ∈ S_exc.filter (fun j => j ∉ A ∧ j ≠ i), ∫ t in Icc a b, bulkPairForce P i j t‖ +
      ‖∑ j ∈ Finset.univ.filter (fun j => j ∉ S_exc),
        ∫ t in Icc a b, P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))‖ +
      ‖(N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral (P.x i) (P.v i)
        (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) -
        ∫ t in Icc a b, B.E t (P.x i t)‖ +
      (N : ℝ)⁻¹ * (∑ j ∈ S_exc, ‖probeFieldIntegral (P.x i) (P.v i)
        (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)‖) := by
  classical
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht0P, ht1P, hPN, hcls⟩
  have hsub_s : Icc a b ⊆ Icc (0 : ℝ) s := Icc_subset_Icc ha hb
  have hsub_T : Icc a b ⊆ Icc (0 : ℝ) B.T := hsub_s.trans (Icc_subset_Icc_right hsT)
  have hNpos : (0 : ℝ) < (N : ℝ) := by rw [← hPN]; exact P.hN
  -- Step 1: rewrite `R(b) - R(a)` as a set integral over `Icc a b`.
  rw [bulkRemainderIntegral_sub_eq hP i A ha hab hb,
    intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
  -- Integrability of each piece on `Icc a b`.
  have hInt_F : ∀ j : Fin N, j ≠ i →
      IntegrableOn (fun t => bulkPairForce P i j t) (Icc a b) volume := fun j hji =>
    ((continuousOn_bulkPairForce hP hji.symm).mono hsub_s).integrableOn_Icc
  have hInt_E : IntegrableOn (fun t => B.E t (P.x i t)) (Icc a b) volume :=
    ((continuousOn_bulkE hP i).mono hsub_s).integrableOn_Icc
  have hInt_KY : ∀ j : Fin N, j ∉ S_exc →
      IntegrableOn (fun t => P.N⁻¹ • coulombK (P.x i t - S.Y j t ω)) (Icc a b) volume := by
    intro j hj
    have hX_cont : ContinuousOn (P.x i) (Icc a b) :=
      (by simpa [GroupSystem.J, ht0P, ht1P] using P.hx_cont i : ContinuousOn (P.x i) (Icc 0 s)).mono hsub_s
    have hY_cont : ContinuousOn (fun t => S.Y j t ω) (Icc a b) :=
      (S.continuousOn_Y j ω).mono hsub_T
    have hdiff : ContinuousOn (fun t => P.x i t - S.Y j t ω) (Icc a b) := hX_cont.sub hY_cont
    have hpos : ∀ t ∈ Icc a b, 0 < ‖P.x i t - S.Y j t ω‖ := fun t ht =>
      lt_of_lt_of_le hR ((le_probeD hR (P.v i) (fun u => S.U j u ω) t).trans (hNotHit j hj t ht))
    have hK_cont : ContinuousOn (fun t => P.N⁻¹ • coulombK (P.x i t - S.Y j t ω)) (Icc a b) := by
      unfold coulombK
      refine ContinuousOn.const_smul ?_ P.N⁻¹
      refine ((hdiff.norm.pow 3).inv₀ fun t ht => pow_ne_zero 3 (ne_of_gt (hpos t ht))).smul (M := ℝ) hdiff
    exact hK_cont.integrableOn_Icc
  -- Split the filter `j ∉ A ∧ j ≠ i` into `T_S` and `T_off`.
  let T_S : Finset (Fin N) := S_exc.filter (fun j => j ∉ A ∧ j ≠ i)
  let T_off : Finset (Fin N) := Finset.univ.filter (fun j => j ∉ S_exc)
  have hpart : Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i) = T_S ∪ T_off := by
    ext j; simp only [T_S, T_off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hjA, hji⟩
      by_cases hjS : j ∈ S_exc
      · exact Or.inl ⟨hjS, hjA, hji⟩
      · exact Or.inr hjS
    · rintro (⟨_, hjA, hji⟩ | hjS)
      · exact ⟨hjA, hji⟩
      · exact ⟨fun h => hjS (hAS h), fun h => hjS (h ▸ hiS)⟩
  have hdisj : Disjoint T_S T_off := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).1
  -- Expand the integral of `bulkRemainderIntegrand`.
  have hint_sum_gen : ∀ (s0 : Finset (Fin N)),
      (∀ j ∈ s0, IntegrableOn (fun t => bulkPairForce P i j t) (Icc a b) volume) →
      IntegrableOn (fun t => ∑ j ∈ s0, bulkPairForce P i j t) (Icc a b) volume ∧
        ∫ t in Icc a b, (∑ j ∈ s0, bulkPairForce P i j t) = ∑ j ∈ s0, ∫ t in Icc a b, bulkPairForce P i j t := by
    intro s0
    refine Finset.induction_on s0 ?_ ?_
    · intro _; simp [integrableOn_zero]
    · intro x s0 hx ih h
      have hx_int := h x (Finset.mem_insert_self x s0)
      have hs_int := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert hx]
        exact hx_int.add hs_int.1
      · simp only [Finset.sum_insert hx]
        rw [integral_add hx_int hs_int.1, hs_int.2]
  have hsum_all := hint_sum_gen (T_S ∪ T_off) fun j hj => hInt_F j (by rw [← hpart] at hj; exact (Finset.mem_filter.mp hj).2.2)
  have heq_int : ∫ t in Icc a b, bulkRemainderIntegrand B P i A t =
      (∑ j ∈ T_S, ∫ t in Icc a b, bulkPairForce P i j t) +
      (∑ j ∈ T_off, ∫ t in Icc a b, P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))) +
      ((N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral (P.x i) (P.v i)
        (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) -
        ∫ t in Icc a b, B.E t (P.x i t)) -
      (N : ℝ)⁻¹ • (∑ j ∈ S_exc, probeFieldIntegral (P.x i) (P.v i)
        (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) := by
    unfold bulkRemainderIntegrand
    rw [hpart, integral_sub hsum_all.1 hInt_E, hsum_all.2, Finset.sum_union hdisj]
    have hoff_split : ∑ j ∈ T_off, ∫ t in Icc a b, bulkPairForce P i j t =
        (∑ j ∈ T_off, ∫ t in Icc a b, P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))) +
        (N : ℝ)⁻¹ • (∑ j ∈ T_off, probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjS : j ∉ S_exc := (Finset.mem_filter.mp hj).2
      have hji : j ≠ i := fun h => hjS (h ▸ hiS)
      have hdom : Icc a b ∩ {t | probeD R (P.v i) (fun u => S.U j u ω) t ≤ probeR (P.x i) (fun u => S.Y j u ω) t} =
          Icc a b := Set.inter_eq_left.mpr fun t ht => hNotHit j hjS t ht
      have hpf : (N : ℝ)⁻¹ • probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) =
          ∫ t in Icc a b, P.N⁻¹ • coulombK (P.x i t - S.Y j t ω) := by
        unfold probeFieldIntegral
        rw [hdom, ← hPN, integral_smul]
      have hsub_int : IntegrableOn (fun t => P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω)))
          (Icc a b) volume := by
        have hfun : (fun t => P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))) =
            fun t => bulkPairForce P i j t - P.N⁻¹ • coulombK (P.x i t - S.Y j t ω) := by
          funext t; unfold bulkPairForce; rw [smul_sub]
        rw [hfun]
        exact (hInt_F j hji).sub (hInt_KY j hjS)
      rw [hpf, ← integral_add hsub_int (hInt_KY j hjS)]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      unfold bulkPairForce
      rw [smul_sub, sub_add_cancel]
    have hcomp : ∑ j ∈ T_off, probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) =
        (∑ j : Fin N, probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) -
        (∑ j ∈ S_exc, probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) := by
      have huniv : (Finset.univ : Finset (Fin N)) = S_exc ∪ T_off := by
        ext j; simp only [T_off, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em (j ∈ S_exc)
      have hdisj2 : Disjoint S_exc T_off := by
        rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h2).2 h1
      rw [huniv, Finset.sum_union hdisj2]
      abel
    rw [hoff_split, hcomp, smul_sub]
    abel
  rw [heq_int]
  have hS_norm : ‖(N : ℝ)⁻¹ • (∑ j ∈ S_exc, probeFieldIntegral (P.x i) (P.v i)
        (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b))‖ ≤
      (N : ℝ)⁻¹ * (∑ j ∈ S_exc, ‖probeFieldIntegral (P.x i) (P.v i)
        (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
  calc ‖_ - _‖
      ≤ ‖(∑ j ∈ T_S, ∫ t in Icc a b, bulkPairForce P i j t) +
          (∑ j ∈ T_off, ∫ t in Icc a b, P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))) +
          ((N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral (P.x i) (P.v i)
            (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) -
            ∫ t in Icc a b, B.E t (P.x i t))‖ +
        ‖(N : ℝ)⁻¹ • (∑ j ∈ S_exc, probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b))‖ := norm_sub_le _ _
    _ ≤ (‖∑ j ∈ T_S, ∫ t in Icc a b, bulkPairForce P i j t‖ +
          ‖∑ j ∈ T_off, ∫ t in Icc a b, P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))‖ +
          ‖(N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral (P.x i) (P.v i)
            (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) -
            ∫ t in Icc a b, B.E t (P.x i t)‖) +
        (N : ℝ)⁻¹ * (∑ j ∈ S_exc, ‖probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)‖) := by
        refine add_le_add ?_ hS_norm
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _

set_option maxHeartbeats 2400000 in
/-- **Step 3 short-interval estimate**: assuming the remainder bound holds on `[0, σ]` with
constant `C1` and `N` satisfies the explicit large-`N` conditions, on every closed subinterval
`[a, b] ⊆ [0, σ]` of length `≤ probeH N` and every admissible `(i, A)`:
1. `‖R_i,A(b) - R_i,A(a)‖ ≤ 2 * C_base * (L * √h) * N^(-1/2 + γ) * exp(b / h)`, and
2. `∑_{j ∉ A ∪ {i}} P.I_int i j (Icc a b) ≤ 4 * Cprobe * h + 2 * C_S * L * √h * ρ(b)`. -/
lemma bulk_step3_short_interval
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P)
    {β γ Cstar A₀ Cprobe C1 : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (hCstar : 0 < Cstar) (hA₀ : 0 < A₀) (hCprobe : 0 < Cprobe) (hC1 : 0 ≤ C1)
    (hSupport : ∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    (hSep0 : ∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖)
    (hgood : probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω)
    (htree : bulkTreeCondition P B.T A₀ (bulkK0 β))
    (harm : bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar)
    (hN3 : 3 ≤ N) (hL2 : 2 ≤ probeLog N)
    (hscale : 1 / probeH N + Real.log 2 ≤ γ * probeLog N)
    (hsmall1 : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hRsmall1 : C1 * Real.sqrt (probeH N) ≤ probeLog N)
    (hcard_abs : ((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) * probeLog N +
        (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 ≤
        (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 * probeH N)
    (hstrong_abs : bulkTraceConst B β * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
        (Real.exp (2 * Cstar) * probeLog N * (N : ℝ) ^ (β / 2)) ≤
        1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N))
    (hg0_abs : (1 + B.L0 * Real.exp B.L0) * C1 * probeLog N * Real.sqrt (probeH N) * probeH N ≤ 1)
    (hε_abs : (1 + B.L0 * Real.exp B.L0) * ((bulkK0 β : ℝ) * bulkTraceConst B β) *
        Real.sqrt (bulkTraceConst B β) * A₀ / probeLog N ≤ 1 / 4)
    (hsec1_abs : 12 * (1 + B.L0 * Real.exp B.L0) * C1 * Cprobe * probeLog N * (probeH N) ^ (3 / 2 : ℝ) ≤ 1)
    (hsec2_abs : 12 * (1 + B.L0 * Real.exp B.L0) *
        (8 * ((bulkK0 β : ℝ) * bulkTraceConst B β) * A₀ * Real.sqrt (A₀ * probeLog N) * probeLog N *
          (N : ℝ) ^ (-(1 + β) / 2) * ((bulkK0 β : ℝ) * Real.exp (2 * Cstar) * probeLog N)) ≤
        1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσs : σ ≤ s)
    (hrem : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible (bulkStrongGraph P B.T A₀ β) (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ σ →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t) :
    let Ct := bulkTraceConst B β
    let C_S := Ct * Real.sqrt (A₀ * (Cprobe + 1) * Real.exp (2 * Cstar)) + 1
    let C_base := C_S + 1 + 1 + Cprobe + (Cprobe + 1) * Cprobe
    ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible (bulkStrongGraph P B.T A₀ β) (bulkK0 β) i A →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ σ → b - a ≤ probeH N →
        ‖bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a‖ ≤
          (2 * C_base) * (probeLog N * Real.sqrt (probeH N)) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N) ∧
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i), P.I_int i j (Icc a b)) ≤
          4 * Cprobe * probeH N +
            (2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ b := by
  classical
  intro Ct C_S C_base i A hAdm a b ha hab hbσ hlen
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht0P, ht1P, hPN, hcls⟩
  have hN1 : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < probeLog N := by linarith
  have hhpos : 0 < probeH N := probeH_pos hN1
  have hh_le1 : probeH N ≤ 1 := by
    unfold probeH
    rw [Real.rpow_neg hLpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hLpos _)]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hsqrt_h_ge : probeH N ≤ Real.sqrt (probeH N) := by
    calc probeH N = Real.sqrt (probeH N) * Real.sqrt (probeH N) := (Real.mul_self_sqrt hhpos.le).symm
      _ ≤ Real.sqrt (probeH N) * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hh_le1) (Real.sqrt_nonneg _)
      _ = Real.sqrt (probeH N) := mul_one _
  let G := bulkStrongGraph P B.T A₀ β
  have hcomp : ∀ j : Fin N, (bulkStrongComponent G j).card ≤ bulkK0 β :=
    bulkStrongComponent_card_le P B.T A₀ β (by rw [hPN]; exact_mod_cast hN1) hβ htree
  have hw0 : ∀ p q : Fin N, p ≠ q → 0 ≤ bulkWeight P B.T A₀ p q :=
    bulkWeight_nonneg_of_physical B S ω s P hP hA₀ hN3
  have hCt_pos : 0 < Ct := bulkTraceConst_pos B β
  let G0 : ℝ := 1 + B.L0 * Real.exp B.L0
  have hG0_pos : 0 < G0 := by
    have : 0 ≤ B.L0 * Real.exp B.L0 := mul_nonneg B.hL0 (Real.exp_pos _).le
    linarith
  let Cshift : ℝ := (bulkK0 β : ℝ) * Ct
  have hCshift_nn : 0 ≤ Cshift := mul_nonneg (Nat.cast_nonneg _) hCt_pos.le
  let Cinv : ℝ := Real.sqrt Ct
  have hCinv_pos : 0 < Cinv := Real.sqrt_pos.mpr hCt_pos
  have hb0 : 0 ≤ b := ha.trans hab
  have hbs : b ≤ s := hbσ.trans hσs
  have hb1 : b ≤ 1 := (hbs.trans hsT).trans B.hT_le_one
  have hsmall_b : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ b ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (bulkRho_le_of_le hN1 hb1) (by positivity)).trans hsmall1
  have hrem_b : ∀ (p : Fin N) (Ap : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) p Ap →
      ∀ t : ℝ, 0 ≤ t → t ≤ b →
        ‖bulkRemainderIntegral B P p Ap t‖ ≤ C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t :=
    fun p Ap hAp t ht0 htb => hrem p Ap hAp t ht0 (htb.trans hbσ)
  -- Choose dyadic scale `R = dyadicScaleList N γ r ∈ [ρ(b), 2 ρ(b)]`.
  obtain ⟨r, hρ_le_R, hR_le_2ρ⟩ := exists_dyadicScale_between hN3 (lt_trans hβ hβγ) hb0 hb1 hscale
  let R : ℝ := dyadicScaleList N γ r
  have hR_range : (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) ≤ R ∧ R ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) :=
    dyadicScale_mem_scaleRange hN1 (lt_trans hβ hβγ).le r
  have hRpos : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hR_range.1
  have hRsmall_b : C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ b ≤ R * (probeLog N) ^ 2 := by
    calc C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ b
        = (C1 * Real.sqrt (probeH N)) * probeLog N * bulkRho N γ b := by ring
      _ ≤ probeLog N * probeLog N * R :=
          mul_le_mul (mul_le_mul_of_nonneg_right hRsmall1 hLpos.le) hρ_le_R
            (bulkRho_nonneg (by omega)) (by positivity)
      _ = R * (probeLog N) ^ 2 := by ring
  -- Probe bounds for particle `i` on `[0, b]` at scale `R`.
  obtain ⟨hSingle, hWin⟩ := exists_probeBounds_physical hP hN3 hb0 hbs hcomp hC1 hrem_b hsmall_b
    r hRsmall_b hSupport hSep0 hgood i
  obtain ⟨hH_card, hAbs2, hAbs3, hSigned⟩ := hWin (Icc a b) ⟨a, b, ha, hab, le_rfl, hlen, rfl⟩
  -- Off-diagonal weight maximizer `kmax`.
  obtain ⟨kmax, hk_ne, hk_max⟩ := exists_offDiag_maximizer (by omega : 2 ≤ N) (bulkWeight P B.T A₀)
  -- Exceptional set `S_exc`.
  let H : Finset (Fin N) := probeHits (P.x i) (P.v i) (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R (Icc a b)
  let S_exc : Finset (Fin N) := bulkExceptionalSet P B.T A₀ β i A kmax H
  have hAS : A ⊆ S_exc := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hj)))
  have hiS : i ∈ S_exc :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self i))))
  have hS_card : (S_exc.card : ℝ) ≤ (Cprobe + 1) * (N : ℝ) * R ^ 2 * probeH N := by
    have h1 := card_bulkExceptionalSet_le P B.T A₀ β Cstar i A kmax H hN3 hL2 hβ hCstar.le hA₀ hPN
      harm htree hk_ne hk_max hw0
    have hA_card : (A.card : ℝ) ≤ (2 * bulkK0 β : ℝ) := by exact_mod_cast hAdm.2.2.le
    have hR2_le : ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hR_range.1 2
    have hNR2_le : (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 * probeH N ≤ (N : ℝ) * R ^ 2 * probeH N := by
      gcongr
    have h2 : ((A.card : ℝ) + 1) + Real.exp (2 * Cstar) * probeLog N +
        (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 ≤ (N : ℝ) * R ^ 2 * probeH N := by
      linarith
    linarith
  -- Pairwise trace bound, inverse trace bound, and indicator shift estimate on `[0, b]`.
  have hTrace := exists_pairTraceBound hP hN3 hb0 hbs hcomp hC1 hrem_b hsmall_b hSupport hSep0 hA₀
  have hInv := exists_pairTraceInvBound hP hN3 hb0 hbs hcomp hC1 hrem_b hsmall_b hSupport hSep0 hA₀
  have hShift := bulk_shift_estimate_indicator hP hN3 hb0 hbs hcomp hC1 hrem_b hsmall_b hSupport hSep0
    hβ hA₀ kmax hk_ne hk_max (fun _ _ h => h.2)
  -- Geometry for `j ∉ S_exc`: non-hit ⇒ `10 * R ≤ q`, `probeD ≤ probeR`, and `q / 2 ≤ r ≤ 2 * q`.
  let T_off : Finset (Fin N) := Finset.univ.filter (fun j => j ∉ S_exc)
  have hNotHit : ∀ j : Fin N, j ∉ S_exc → ∀ t ∈ Icc a b,
      probeD R (P.v i) (fun u => S.U j u ω) t ≤ probeR (P.x i) (fun u => S.Y j u ω) t ∧
      10 * R ≤ ‖P.x i t - S.Y j t ω‖ := by
    intro j hj t ht
    have hjH : j ∉ H := fun h => hj (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hgt : 10 * probeD R (P.v i) (fun u => S.U j u ω) t < probeR (P.x i) (fun u => S.Y j u ω) t := by
      by_contra hle; push Not at hle
      exact hjH (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨t, ht, hle⟩⟩)
    have hd_ge : R ≤ probeD R (P.v i) (fun u => S.U j u ω) t := le_probeD hRpos _ _ t
    exact ⟨by linarith, by unfold probeR at hgt; linarith⟩
  have hRatio : ∀ j ∈ T_off, ∀ t ∈ Icc a b,
      ‖P.x i t - S.Y j t ω‖ / 2 ≤ P.r i j t ∧ P.r i j t ≤ 2 * ‖P.x i t - S.Y j t ω‖ := by
    intro j hj t ht
    have hjS : j ∉ S_exc := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := fun h => hjS (h ▸ hiS)
    have ht_b : t ∈ Icc (0 : ℝ) b := ⟨ha.trans ht.1, ht.2⟩
    have hr_pos : 0 < P.r i j t := P.hsep i j (by simp [hcls]) hji.symm t
      (by rw [ht0P, ht1P]; exact ⟨ht_b.1, ht_b.2.trans hbs⟩)
    have hrow2_j : (N : ℝ) ^ β < bulkWeight P B.T A₀ j (kmax j) →
        bulkWeight P B.T A₀ i j * bulkWeight P B.T A₀ j (kmax j) ≤ (probeLog N) ^ (-4 : ℝ) := by
      intro hWgt
      have hkne_i : kmax j ≠ i := by
        intro hki
        have hgt' : P.N ^ β < bulkWeight P B.T A₀ i j := by
          rw [hPN, bulkWeight_symm P B.T A₀ i j, ← hki]; exact hWgt
        have hjA : j ∈ A := hAdm.2.1 j ⟨hji.symm, hgt'⟩
        exact hjS (hAS hjA)
      by_contra hnot; push Not at hnot
      have hjS3 : j ∈ S_exc := Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, hji, by rwa [hPN], hkne_i, hnot.le⟩)
      exact hjS hjS3
    have hshift_j : ‖P.x j t - S.Y j t ω‖ ≤
        G0 * (C1 * probeLog N * Real.sqrt (probeH N) * probeH N * bulkRho N γ t +
          Cshift * (if (N : ℝ) ^ β < bulkWeight P B.T A₀ j (kmax j) then
            Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ j (kmax j) / (N : ℝ)) else 0)) := by
      simpa [G0, Cshift, hPN] using hShift j t ht_b
    have hq_le : ‖P.x i t - S.Y j t ω‖ ≤ P.r i j t + ‖P.x j t - S.Y j t ω‖ := by
      have : P.x i t - S.Y j t ω = (P.x i t - P.x j t) + (P.x j t - S.Y j t ω) := by abel
      rw [this]; exact norm_add_le _ _
    have hr_le : P.r i j t ≤ ‖P.x i t - S.Y j t ω‖ + ‖P.x j t - S.Y j t ω‖ := by
      have : P.x i t - P.x j t = (P.x i t - S.Y j t ω) - (P.x j t - S.Y j t ω) := by abel
      unfold GroupSystem.r; rw [this]; exact norm_sub_le _ _
    exact cutoff_ratio_of_shift_indicator hNpos hLpos hA₀.le hhpos.le
      (bulkRho_nonneg (by omega)) hRpos.le hG0_pos.le hC1 hCshift_nn hCinv_pos.le
      (hw0 j (kmax j) (hk_ne j).symm) (hw0 i j hji.symm) hr_pos (norm_nonneg _)
      (hNotHit j hjS t ht).2 ((bulkRho_le_of_le hN1 ht.2).trans hρ_le_R)
      (hInv i j hji.symm t ht_b) hrow2_j
      (by
        calc G0 * C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R
            ≤ 1 * R := mul_le_mul_of_nonneg_right hg0_abs hRpos.le
          _ = R := one_mul R)
      hε_abs hshift_j hq_le hr_le
  -- Bound on `T_S := S_exc \ (A ∪ {i})`: BOTH `∑_{j ∈ T_S} P.I_int i j (Icc a b)` and `‖∑_{j ∈ T_S} ∫ F_ij‖`.
  let T_S : Finset (Fin N) := S_exc.filter (fun j => j ∉ A ∧ j ≠ i)
  have hTS_sub : T_S ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.2, Finset.mem_univ j⟩
  have hTS_card : (T_S.card : ℝ) ≤ (Cprobe + 1) * (N : ℝ) * R ^ 2 * probeH N :=
    (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S_exc) : (T_S.card : ℝ) ≤ S_exc.card).trans hS_card
  have hRow_TS : (∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j)) ≤ Real.exp (2 * Cstar) * probeLog N := by
    have h1 : (∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j)) ≤
        ∑ j ∈ Finset.univ.erase i, min 1 (bulkWeight P B.T A₀ i j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTS_sub fun j hj _ =>
        le_min zero_le_one (hw0 i j (Finset.mem_erase.mp hj).1.symm)
    exact h1.trans (bulkRowSum_bound P B.T A₀ Cstar hCstar.le hPN hL2 i harm hw0)
  have hTS_I_sum : (∑ j ∈ T_S, P.I_int i j (Icc a b)) ≤ C_S * R * probeLog N * Real.sqrt (probeH N) := by
    have hw_beta : ∀ j ∈ T_S, bulkWeight P B.T A₀ i j ≤ (N : ℝ) ^ β := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_filter.mp hj).2.2
      have hjA : j ∉ A := (Finset.mem_filter.mp hj).2.1
      by_contra hgt; push Not at hgt
      exact hjA (hAdm.2.1 j ⟨hji.symm, by rwa [hPN]⟩)
    have hI_j : ∀ j ∈ T_S, P.I_int i j (Icc a b) ≤
        Ct * Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ i j / (N : ℝ)) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_filter.mp hj).2.2
      have hmono := GroupSystem.I_int_mono_of_subset P i j (Icc_subset_Icc ha le_rfl)
        (integrableOn_inv_bulkR_Icc hP hji.symm hb0 hbs)
      exact hmono.trans (hTrace i j hji.symm b ⟨hb0, le_rfl⟩)
    have hsum_tr := sum_trace_bound T_S (fun j => bulkWeight P B.T A₀ i j)
      (fun j => P.I_int i j (Icc a b)) hA₀.le hLpos.le hNpos hCt_pos.le
      (fun j hj => hw0 i j (Finset.mem_filter.mp hj).2.2.symm) hw_beta hI_j
    -- Bound the two pieces of `hsum_tr`:
    have hpart1 : Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
        Real.sqrt ((T_S.card : ℝ) * (∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j))) ≤
        (Ct * Real.sqrt (A₀ * (Cprobe + 1) * Real.exp (2 * Cstar))) * R * probeLog N * Real.sqrt (probeH N) := by
      have hprod_le : (T_S.card : ℝ) * (∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j)) ≤
          ((Cprobe + 1) * (N : ℝ) * R ^ 2 * probeH N) * (Real.exp (2 * Cstar) * probeLog N) :=
        mul_le_mul hTS_card hRow_TS
          (Finset.sum_nonneg fun j hj => le_min zero_le_one (hw0 i j (Finset.mem_filter.mp hj).2.2.symm))
          (by positivity)
      calc Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
              Real.sqrt ((T_S.card : ℝ) * (∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j)))
          ≤ Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
              Real.sqrt (((Cprobe + 1) * (N : ℝ) * R ^ 2 * probeH N) * (Real.exp (2 * Cstar) * probeLog N)) := by
            gcongr
        _ = Ct * Real.sqrt ((A₀ * probeLog N / (N : ℝ)) *
              (((Cprobe + 1) * (N : ℝ) * R ^ 2 * probeH N) * (Real.exp (2 * Cstar) * probeLog N))) := by
            rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
        _ = Ct * Real.sqrt ((A₀ * (Cprobe + 1) * Real.exp (2 * Cstar)) * ((R * probeLog N) ^ 2 * probeH N)) := by
            congr 2; field_simp [ne_of_gt hNpos]
        _ = Ct * (Real.sqrt (A₀ * (Cprobe + 1) * Real.exp (2 * Cstar)) *
              (Real.sqrt ((R * probeLog N) ^ 2) * Real.sqrt (probeH N))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _)]
        _ = (Ct * Real.sqrt (A₀ * (Cprobe + 1) * Real.exp (2 * Cstar))) * R * probeLog N * Real.sqrt (probeH N) := by
            rw [Real.sqrt_sq (mul_nonneg hRpos.le hLpos.le)]; ring
    have hpart2 : Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
        ((∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j)) * (N : ℝ) ^ (β / 2)) ≤
        1 * R * probeLog N * Real.sqrt (probeH N) := by
      have h1 : Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
          ((∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j)) * (N : ℝ) ^ (β / 2)) ≤
          Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
          ((Real.exp (2 * Cstar) * probeLog N) * (N : ℝ) ^ (β / 2)) := by
        gcongr
      have h2 : 1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N) ≤
          1 * R * probeLog N * Real.sqrt (probeH N) := by
        have hcoef : 0 ≤ 1 * probeLog N * Real.sqrt (probeH N) := by positivity
        nlinarith [hR_range.1]
      exact h1.trans (hstrong_abs.trans h2)
    have hdist : Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
        (Real.sqrt ((T_S.card : ℝ) * (∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j))) +
          (∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j)) * (N : ℝ) ^ (β / 2)) =
        Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
          Real.sqrt ((T_S.card : ℝ) * (∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j))) +
        Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
          ((∑ j ∈ T_S, min 1 (bulkWeight P B.T A₀ i j)) * (N : ℝ) ^ (β / 2)) := by ring
    calc ∑ j ∈ T_S, P.I_int i j (Icc a b)
        ≤ _ := hsum_tr
      _ = _ := hdist
      _ ≤ (Ct * Real.sqrt (A₀ * (Cprobe + 1) * Real.exp (2 * Cstar))) * R * probeLog N * Real.sqrt (probeH N) +
            1 * R * probeLog N * Real.sqrt (probeH N) := add_le_add hpart1 hpart2
      _ = C_S * R * probeLog N * Real.sqrt (probeH N) := by dsimp [C_S]; ring
  -- Now prove the two conclusions!
  constructor
  · -- Conclusion 1: short-interval remainder increment bound.
    have hsplit := bulk_remainder_sub_split hP i A S_exc hAS hiS ha hab hbs hRpos
      (fun j hj t ht => (hNotHit j hj t ht).1)
    -- Term 1: `‖∑_{j ∈ T_S} ∫ F_ij‖ ≤ ∑_{j ∈ T_S} P.I_int i j (Icc a b) ≤ C_S R L √h`.
    have hTerm1 : ‖∑ j ∈ T_S, ∫ t in Icc a b, bulkPairForce P i j t‖ ≤
        C_S * R * probeLog N * Real.sqrt (probeH N) := by
      have h1 : ‖∑ j ∈ T_S, ∫ t in Icc a b, bulkPairForce P i j t‖ ≤ ∑ j ∈ T_S, P.I_int i j (Icc a b) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        calc ‖∫ t in Icc a b, bulkPairForce P i j t‖
            ≤ ∫ t in Icc a b, ‖bulkPairForce P i j t‖ := norm_integral_le_integral_norm _
          _ = ∫ t in Icc a b, P.N⁻¹ * (P.r i j t ^ 2)⁻¹ :=
              integral_congr_ae (Filter.Eventually.of_forall fun t => norm_bulkPairForce P i j t)
          _ = P.I_int i j (Icc a b) := by unfold GroupSystem.I_int; rw [integral_const_mul]
      exact h1.trans hTS_I_sum
    -- Term 2: off-`S_exc` secant bound via `bulk_offS_secant_bound`.
    have hTerm2 : ‖∑ j ∈ T_off, ∫ t in Icc a b,
          P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))‖ ≤
        (1 + 1) * R * probeLog N * Real.sqrt (probeH N) := by
      have hiT : i ∉ T_off := fun h => (Finset.mem_filter.mp h).2 hiS
      have hI_sum : (∑ j ∈ T_off, P.N⁻¹ * ∫ t in Icc a b, (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹) ≤
          Cprobe * probeLog N * probeH N := by
        have hle : ∑ j ∈ T_off, P.N⁻¹ * ∫ t in Icc a b, (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹ ≤
            (N : ℝ)⁻¹ * ∑ j : Fin N, probeSingularIntegral (P.x i) (P.v i)
              (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3 := by
          rw [Finset.mul_sum]
          calc ∑ j ∈ T_off, P.N⁻¹ * ∫ t in Icc a b, (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹
              = ∑ j ∈ T_off, (N : ℝ)⁻¹ * probeSingularIntegral (P.x i) (P.v i)
                  (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hdom : Icc a b ∩ {t | probeD R (P.v i) (fun u => S.U j u ω) t ≤
                    probeR (P.x i) (fun u => S.Y j u ω) t} = Icc a b :=
                  Set.inter_eq_left.mpr fun t ht => (hNotHit j (Finset.mem_filter.mp hj).2 t ht).1
                unfold probeSingularIntegral probeRawIntegral
                rw [hdom, hPN]; rfl
            _ ≤ ∑ j : Fin N, (N : ℝ)⁻¹ * probeSingularIntegral (P.x i) (P.v i)
                  (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 3 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by
                  unfold probeSingularIntegral probeRawIntegral probeR
                  exact mul_nonneg (inv_nonneg.mpr hNpos.le)
                    (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => by positivity))
        exact hle.trans hAbs3
      have hID : ∀ j ∈ T_off, P.N⁻¹ * ∫ t in Icc a b, (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹ ≤
          8 * P.D_int i j (Icc a b) := by
        intro j hj
        have hji : j ≠ i := fun h => (Finset.mem_filter.mp hj).2 (h ▸ hiS)
        have hsub_s : Icc a b ⊆ Icc (0 : ℝ) s := Icc_subset_Icc ha hbs
        have hsub_T : Icc a b ⊆ Icc (0 : ℝ) B.T := hsub_s.trans (Icc_subset_Icc_right hsT)
        have hX_c : ContinuousOn (P.x i) (Icc a b) :=
          (by simpa [GroupSystem.J, ht0P, ht1P] using P.hx_cont i : ContinuousOn (P.x i) (Icc 0 s)).mono hsub_s
        have hXj_c : ContinuousOn (P.x j) (Icc a b) :=
          (by simpa [GroupSystem.J, ht0P, ht1P] using P.hx_cont j : ContinuousOn (P.x j) (Icc 0 s)).mono hsub_s
        have hY_c : ContinuousOn (fun t => S.Y j t ω) (Icc a b) := (S.continuousOn_Y j ω).mono hsub_T
        have hint_q : IntegrableOn (fun t => (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹) (Icc a b) volume :=
          ((((hX_c.sub hY_c).norm.pow 3).inv₀ fun t ht =>
            pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le (by positivity) (hNotHit j (Finset.mem_filter.mp hj).2 t ht).2)))).integrableOn_Icc
        have hint_r : IntegrableOn (fun t => 8 * (P.r i j t ^ 3)⁻¹) (Icc a b) volume :=
          (ContinuousOn.const_mul (((hX_c.sub hXj_c).norm.pow 3).inv₀ fun t ht =>
            pow_ne_zero 3 (ne_of_gt (P.hsep i j (by simp [hcls]) hji.symm t
              (by rw [ht0P, ht1P]; exact hsub_s ht)))) 8).integrableOn_Icc
        have hmono : ∫ t in Icc a b, (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹ ≤ ∫ t in Icc a b, 8 * (P.r i j t ^ 3)⁻¹ := by
          refine setIntegral_mono_on hint_q hint_r measurableSet_Icc fun t ht => ?_
          have hqpos : 0 < ‖P.x i t - S.Y j t ω‖ :=
            lt_of_lt_of_le (by positivity) (hNotHit j (Finset.mem_filter.mp hj).2 t ht).2
          have hr_le : P.r i j t ≤ 2 * ‖P.x i t - S.Y j t ω‖ := (hRatio j hj t ht).2
          have hr_pos : 0 < P.r i j t := P.hsep i j (by simp [hcls]) hji.symm t
            (by rw [ht0P, ht1P]; exact hsub_s ht)
          have hpow : P.r i j t ^ 3 ≤ 8 * ‖P.x i t - S.Y j t ω‖ ^ 3 := by
            have := pow_le_pow_left₀ hr_pos.le hr_le 3
            linarith [show (2 * ‖P.x i t - S.Y j t ω‖) ^ 3 = 8 * ‖P.x i t - S.Y j t ω‖ ^ 3 by ring]
          rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hr_pos 3)]
          have h1 := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_nonneg hqpos.le 3))
          have h2 : (‖P.x i t - S.Y j t ω‖ ^ 3)⁻¹ * (8 * ‖P.x i t - S.Y j t ω‖ ^ 3) = 8 := by
            field_simp [ne_of_gt hqpos]
          linarith
        unfold GroupSystem.D_int
        rw [integral_const_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr P.hN.le)
        linarith
      have hRow2 : (∑ j ∈ T_off, (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
          bulkWeight P B.T A₀ i j * bulkWeight P B.T A₀ j (kmax j) else 0)) ≤
          ((bulkK0 β : ℝ) * Real.exp (2 * Cstar)) * probeLog N := by
        let F2 : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
          j ≠ i ∧ P.N ^ β < bulkWeight P B.T A₀ j (kmax j) ∧ kmax j ≠ i)
        have h1 : (∑ j ∈ T_off, (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
            bulkWeight P B.T A₀ i j * bulkWeight P B.T A₀ j (kmax j) else 0)) ≤
            ∑ j ∈ F2, min 1 (bulkWeight P B.T A₀ i j * bulkWeight P B.T A₀ j (kmax j)) := by
          rw [← Finset.sum_filter]
          have hsub : T_off.filter (fun j => P.N ^ β < bulkWeight P B.T A₀ j (kmax j)) ⊆ F2 := by
            intro j hj
            have hjS : j ∉ S_exc := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            have hWgt : P.N ^ β < bulkWeight P B.T A₀ j (kmax j) := (Finset.mem_filter.mp hj).2
            have hji : j ≠ i := fun h => hjS (h ▸ hiS)
            have hkne : kmax j ≠ i := by
              intro hki
              have hgt' : P.N ^ β < bulkWeight P B.T A₀ i j := by
                rw [bulkWeight_symm P B.T A₀ i j, ← hki]; exact hWgt
              exact hjS (hAS (hAdm.2.1 j ⟨hji.symm, hgt'⟩))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hWgt, hkne⟩
          have hle_min : ∀ j ∈ T_off.filter (fun j => P.N ^ β < bulkWeight P B.T A₀ j (kmax j)),
              bulkWeight P B.T A₀ i j * bulkWeight P B.T A₀ j (kmax j) ≤
                min 1 (bulkWeight P B.T A₀ i j * bulkWeight P B.T A₀ j (kmax j)) := by
            intro j hj
            have hjS : j ∉ S_exc := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            have hWgt : P.N ^ β < bulkWeight P B.T A₀ j (kmax j) := (Finset.mem_filter.mp hj).2
            have hji : j ≠ i := fun h => hjS (h ▸ hiS)
            have hkne : kmax j ≠ i := by
              intro hki
              have hgt' : P.N ^ β < bulkWeight P B.T A₀ i j := by
                rw [bulkWeight_symm P B.T A₀ i j, ← hki]; exact hWgt
              exact hjS (hAS (hAdm.2.1 j ⟨hji.symm, hgt'⟩))
            have hltL : bulkWeight P B.T A₀ i j * bulkWeight P B.T A₀ j (kmax j) < (probeLog N) ^ (-4 : ℝ) := by
              by_contra hge; push Not at hge
              exact hjS (Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_univ j, hji, hWgt, hkne, hge⟩))
            have hLle1 : (probeLog N) ^ (-4 : ℝ) ≤ 1 := by
              rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg hLpos.le,
                inv_le_one₀ (Real.rpow_pos_of_pos hLpos _)]
              exact Real.one_le_rpow (by linarith) (by norm_num)
            exact le_min (hltL.le.trans hLle1) le_rfl
          exact (Finset.sum_le_sum hle_min).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ =>
              le_min zero_le_one (mul_nonneg (hw0 i j (Finset.mem_filter.mp hj).2.1.symm)
                (hw0 j (kmax j) (hk_ne j).symm)))
        have h2 := bulkTwoEdgeRowSum_bound P B.T A₀ β Cstar hCstar.le hPN hL2 hβ i kmax hk_ne hk_max htree harm hw0
        linarith
      have hInt_f : ∀ j ∈ T_off, IntegrableOn (fun t : ℝ =>
          P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))) (Icc a b) volume := by
        intro j hj
        have hjS : j ∉ S_exc := (Finset.mem_filter.mp hj).2
        have hji : j ≠ i := fun h => hjS (h ▸ hiS)
        have hsub_s : Icc a b ⊆ Icc (0 : ℝ) s := Icc_subset_Icc ha hbs
        have hsub_T : Icc a b ⊆ Icc (0 : ℝ) B.T := hsub_s.trans (Icc_subset_Icc_right hsT)
        have hX_c : ContinuousOn (P.x i) (Icc a b) :=
          (by simpa [GroupSystem.J, ht0P, ht1P] using P.hx_cont i : ContinuousOn (P.x i) (Icc 0 s)).mono hsub_s
        have hY_c : ContinuousOn (fun t => S.Y j t ω) (Icc a b) := (S.continuousOn_Y j ω).mono hsub_T
        have hKY : ContinuousOn (fun t => P.N⁻¹ • coulombK (P.x i t - S.Y j t ω)) (Icc a b) := by
          unfold coulombK
          refine ContinuousOn.const_smul ?_ P.N⁻¹
          refine (((hX_c.sub hY_c).norm.pow 3).inv₀ fun t ht =>
            pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le (by positivity) (hNotHit j hjS t ht).2))).smul
              (M := ℝ) (hX_c.sub hY_c)
        have hF_int : IntegrableOn (fun t => bulkPairForce P i j t) (Icc a b) volume :=
          ((continuousOn_bulkPairForce hP hji.symm).mono hsub_s).integrableOn_Icc
        have hsub_eq : (fun t => P.N⁻¹ • (coulombK (P.x i t - P.x j t) - coulombK (P.x i t - S.Y j t ω))) =
            fun t => bulkPairForce P i j t - P.N⁻¹ • coulombK (P.x i t - S.Y j t ω) := by
          funext t; unfold bulkPairForce; rw [smul_sub]
        rw [hsub_eq]
        exact hF_int.sub hKY.integrableOn_Icc
      have hInt_g : ∀ j ∈ T_off, IntegrableOn (fun t : ℝ =>
          12 * G0 * (C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R +
            Cshift * (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
              Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ j (kmax j) / P.N) else 0)) /
            (P.N * ‖P.x i t - S.Y j t ω‖ ^ 3)) (Icc a b) volume := by
        intro j hj
        have hjS : j ∉ S_exc := (Finset.mem_filter.mp hj).2
        have hsub_s : Icc a b ⊆ Icc (0 : ℝ) s := Icc_subset_Icc ha hbs
        have hsub_T : Icc a b ⊆ Icc (0 : ℝ) B.T := hsub_s.trans (Icc_subset_Icc_right hsT)
        have hX_c : ContinuousOn (P.x i) (Icc a b) :=
          (by simpa [GroupSystem.J, ht0P, ht1P] using P.hx_cont i : ContinuousOn (P.x i) (Icc 0 s)).mono hsub_s
        have hY_c : ContinuousOn (fun t => S.Y j t ω) (Icc a b) := (S.continuousOn_Y j ω).mono hsub_T
        have hcont : ContinuousOn (fun t : ℝ =>
            12 * G0 * (C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R +
              Cshift * (if P.N ^ β < bulkWeight P B.T A₀ j (kmax j) then
                Real.sqrt (A₀ * probeLog N * bulkWeight P B.T A₀ j (kmax j) / P.N) else 0)) /
              (P.N * ‖P.x i t - S.Y j t ω‖ ^ 3)) (Icc a b) :=
          continuousOn_const.div (continuousOn_const.mul ((hX_c.sub hY_c).norm.pow 3)) fun t ht =>
            ne_of_gt (mul_pos P.hN (pow_pos (lt_of_lt_of_le (by positivity) (hNotHit j hjS t ht).2) 3))
        exact hcont.integrableOn_Icc
      have hoff := bulk_offS_secant_bound hP (β := β) (γ := γ) (A₀ := A₀) (C1 := C1)
        (Cshift := Cshift) (C3 := Cprobe) (C_row2 := (bulkK0 β : ℝ) * Real.exp (2 * Cstar))
        (G0 := G0) (R := R) hN3 hA₀ hC1 hG0_pos.le hCshift_nn hRpos.le i T_off hiT kmax
        ha hab hbs (fun t ht => (bulkRho_le_of_le hN1 ht.2).trans hρ_le_R)
        (fun j hj t ht => (hRatio j hj t ht).1)
        (fun j hj t ht => by simpa [G0, Cshift, hPN] using hShift j t ⟨ha.trans ht.1, ht.2⟩)
        (fun j hj t ht => lt_of_lt_of_le (by positivity) (hNotHit j (Finset.mem_filter.mp hj).2 t ht).2)
        hI_sum hID hRow2 hInt_f hInt_g
      have hsec1 : 12 * G0 * C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R *
          (Cprobe * probeLog N * probeH N) ≤ 1 * R * probeLog N * Real.sqrt (probeH N) := by
        have hh32 : (probeH N) ^ (3 / 2 : ℝ) = Real.sqrt (probeH N) * probeH N := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (ne_of_gt hhpos)]; congr 1; norm_num
        have hsqh_le1 : Real.sqrt (probeH N) ≤ 1 := Real.sqrt_le_one.mpr hh_le1
        have hsq : Real.sqrt (probeH N) * Real.sqrt (probeH N) = probeH N := Real.mul_self_sqrt hhpos.le
        have hle1 : 12 * G0 * C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R *
            (Cprobe * probeLog N * probeH N) ≤
            (12 * G0 * C1 * Cprobe * probeLog N * (probeH N) ^ (3 / 2 : ℝ)) *
              (R * probeLog N * Real.sqrt (probeH N)) := by
          rw [hh32]
          have h1 : 12 * G0 * C1 * probeLog N * Real.sqrt (probeH N) * probeH N * R *
              (Cprobe * probeLog N * probeH N) =
              ((12 * G0 * C1 * Cprobe * probeLog N * (Real.sqrt (probeH N) * probeH N)) *
                (R * probeLog N * Real.sqrt (probeH N))) * Real.sqrt (probeH N) := by
            calc _ = 12 * G0 * C1 * Cprobe * probeLog N * probeH N * probeH N * R * probeLog N * Real.sqrt (probeH N) := by ring
              _ = 12 * G0 * C1 * Cprobe * probeLog N * (Real.sqrt (probeH N) * Real.sqrt (probeH N)) * probeH N *
                    R * probeLog N * Real.sqrt (probeH N) := by rw [hsq]
              _ = _ := by ring
          rw [h1]
          exact mul_le_of_le_one_right (by positivity) hsqh_le1
        calc _ ≤ (12 * G0 * C1 * Cprobe * probeLog N * (probeH N) ^ (3 / 2 : ℝ)) *
              (R * probeLog N * Real.sqrt (probeH N)) := hle1
          _ ≤ 1 * (R * probeLog N * Real.sqrt (probeH N)) :=
              mul_le_mul_of_nonneg_right hsec1_abs (by positivity)
          _ = 1 * R * probeLog N * Real.sqrt (probeH N) := by ring
      have hsec2 : 12 * G0 * (8 * Cshift * A₀ * Real.sqrt (A₀ * probeLog N) * probeLog N *
            P.N ^ (-(1 + β) / 2) * (((bulkK0 β : ℝ) * Real.exp (2 * Cstar)) * probeLog N)) ≤
          1 * R * probeLog N * Real.sqrt (probeH N) := by
        rw [hPN]
        have h1 : 1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N) ≤
            1 * R * probeLog N * Real.sqrt (probeH N) := by
          have : 0 ≤ probeLog N * Real.sqrt (probeH N) := by positivity
          nlinarith [hR_range.1]
        exact hsec2_abs.trans h1
      calc ‖_‖ ≤ _ := hoff
        _ ≤ 1 * R * probeLog N * Real.sqrt (probeH N) + 1 * R * probeLog N * Real.sqrt (probeH N) :=
            add_le_add hsec1 hsec2
        _ = (1 + 1) * R * probeLog N * Real.sqrt (probeH N) := by ring
    -- Term 3: signed field bound from `hSigned`.
    have hTerm3 : ‖(N : ℝ)⁻¹ • (∑ j : Fin N, probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)) -
          ∫ t in Icc a b, B.E t (P.x i t)‖ ≤ Cprobe * R * probeLog N * Real.sqrt (probeH N) := by
      have h1 : Cprobe * R * probeLog N * probeH N ≤ Cprobe * R * probeLog N * Real.sqrt (probeH N) :=
        mul_le_mul_of_nonneg_left hsqrt_h_ge (by positivity)
      exact hSigned.trans h1
    -- Term 4: sample average over `S_exc` via `bulk_sample_S_bound`.
    have hTerm4 : (N : ℝ)⁻¹ * (∑ j ∈ S_exc, ‖probeFieldIntegral (P.x i) (P.v i)
          (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b)‖) ≤
        ((Cprobe + 1) * Cprobe) * R * probeLog N * Real.sqrt (probeH N) := by
      have hX_c : ContinuousOn (P.x i) (Icc (0 : ℝ) b) :=
        (by simpa [GroupSystem.J, ht0P, ht1P] using P.hx_cont i : ContinuousOn (P.x i) (Icc 0 s)).mono
          (Icc_subset_Icc le_rfl hbs)
      have hX'_c : ContinuousOn (P.v i) (Icc (0 : ℝ) b) :=
        (by simpa [GroupSystem.J, ht0P, ht1P] using P.hv_cont i : ContinuousOn (P.v i) (Icc 0 s)).mono
          (Icc_subset_Icc le_rfl hbs)
      have h1 := bulk_sample_S_bound S ω (P.x i) (P.v i) hN3 hRpos hb0 (hbs.trans hsT) hCprobe.le
        hX_c hX'_c (fun j => (hSingle j).1) (Icc_subset_Icc ha le_rfl) S_exc hS_card
      have h2 : (Cprobe + 1) * Cprobe * R * probeLog N * probeH N ≤
          ((Cprobe + 1) * Cprobe) * R * probeLog N * Real.sqrt (probeH N) :=
        mul_le_mul_of_nonneg_left hsqrt_h_ge (by positivity)
      exact h1.trans h2
    -- Combine all 4 terms and replace `R ≤ 2 * bulkRho N γ b`.
    have htot : ‖bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a‖ ≤
        C_base * R * probeLog N * Real.sqrt (probeH N) := by
      dsimp [C_base]
      linarith [hsplit, hTerm1, hTerm2, hTerm3, hTerm4]
    have hCbase_nn : 0 ≤ C_base := by
      dsimp [C_base, C_S]; positivity
    calc ‖bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a‖
        ≤ C_base * R * probeLog N * Real.sqrt (probeH N) := htot
      _ ≤ C_base * (2 * bulkRho N γ b) * probeLog N * Real.sqrt (probeH N) := by gcongr
      _ = (2 * C_base) * (probeLog N * Real.sqrt (probeH N)) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N) := by
          unfold bulkRho; ring
  · -- Conclusion 2: `∑_{j ∉ A ∪ {i}} P.I_int i j (Icc a b) ≤ 4 Cprobe h + 2 C_S L √h ρ(b)`.
    have hpart : Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i) = T_S ∪ T_off := by
      ext j; simp only [T_S, T_off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hjA, hji⟩
        by_cases hjS : j ∈ S_exc
        · exact Or.inl ⟨hjS, hjA, hji⟩
        · exact Or.inr hjS
      · rintro (⟨_, hjA, hji⟩ | hjS)
        · exact ⟨hjA, hji⟩
        · exact ⟨fun h => hjS (hAS h), fun h => hjS (h ▸ hiS)⟩
    have hdisj : Disjoint T_S T_off := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).1
    rw [hpart, Finset.sum_union hdisj]
    have hToff_I : (∑ j ∈ T_off, P.I_int i j (Icc a b)) ≤ 4 * Cprobe * probeH N := by
      have hterm : ∀ j ∈ T_off, P.I_int i j (Icc a b) ≤
          4 * ((N : ℝ)⁻¹ * probeSingularIntegral (P.x i) (P.v i)
            (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2) := by
        intro j hj
        have hjS : j ∉ S_exc := (Finset.mem_filter.mp hj).2
        have hji : j ≠ i := fun h => hjS (h ▸ hiS)
        have hdom : Icc a b ∩ {t | probeD R (P.v i) (fun u => S.U j u ω) t ≤
            probeR (P.x i) (fun u => S.Y j u ω) t} = Icc a b :=
          Set.inter_eq_left.mpr fun t ht => (hNotHit j hjS t ht).1
        have hsub_s : Icc a b ⊆ Icc (0 : ℝ) s := Icc_subset_Icc ha hbs
        have hsub_T : Icc a b ⊆ Icc (0 : ℝ) B.T := hsub_s.trans (Icc_subset_Icc_right hsT)
        have hX_c : ContinuousOn (P.x i) (Icc a b) :=
          (by simpa [GroupSystem.J, ht0P, ht1P] using P.hx_cont i : ContinuousOn (P.x i) (Icc 0 s)).mono hsub_s
        have hY_c : ContinuousOn (fun t => S.Y j t ω) (Icc a b) := (S.continuousOn_Y j ω).mono hsub_T
        have hint_r : IntegrableOn (fun t => (P.r i j t ^ 2)⁻¹) (Icc a b) volume :=
          (integrableOn_inv_bulkR_Icc hP hji.symm hb0 hbs).mono_set (Icc_subset_Icc ha le_rfl)
        have hint_q : IntegrableOn (fun t => 4 * (‖P.x i t - S.Y j t ω‖ ^ 2)⁻¹) (Icc a b) volume :=
          (ContinuousOn.const_mul (((hX_c.sub hY_c).norm.pow 2).inv₀ fun t ht =>
            pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by positivity) (hNotHit j hjS t ht).2))) 4).integrableOn_Icc
        have hmono : ∫ t in Icc a b, (P.r i j t ^ 2)⁻¹ ≤ ∫ t in Icc a b, 4 * (‖P.x i t - S.Y j t ω‖ ^ 2)⁻¹ := by
          refine setIntegral_mono_on hint_r hint_q measurableSet_Icc fun t ht => ?_
          have hqpos : 0 < ‖P.x i t - S.Y j t ω‖ :=
            lt_of_lt_of_le (by positivity) (hNotHit j hjS t ht).2
          have hr_ge : ‖P.x i t - S.Y j t ω‖ / 2 ≤ P.r i j t := (hRatio j hj t ht).1
          have hr_pos : 0 < P.r i j t := lt_of_lt_of_le (by positivity) hr_ge
          have hpow : ‖P.x i t - S.Y j t ω‖ ^ 2 ≤ 4 * P.r i j t ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hr_ge 2
            linarith [show (‖P.x i t - S.Y j t ω‖ / 2) ^ 2 = ‖P.x i t - S.Y j t ω‖ ^ 2 / 4 by ring]
          rw [inv_le_iff_one_le_mul₀ (pow_pos hr_pos 2)]
          have h1 := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_nonneg hqpos.le 2))
          have h2 : (‖P.x i t - S.Y j t ω‖ ^ 2)⁻¹ * ‖P.x i t - S.Y j t ω‖ ^ 2 = 1 :=
            inv_mul_cancel₀ (ne_of_gt (pow_pos hqpos 2))
          linarith
        unfold GroupSystem.I_int probeSingularIntegral probeRawIntegral
        rw [hdom, hPN]
        unfold probeR
        rw [integral_const_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hNpos.le)
        linarith
      calc ∑ j ∈ T_off, P.I_int i j (Icc a b)
          ≤ ∑ j ∈ T_off, 4 * ((N : ℝ)⁻¹ * probeSingularIntegral (P.x i) (P.v i)
              (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2) := Finset.sum_le_sum hterm
        _ ≤ ∑ j : Fin N, 4 * ((N : ℝ)⁻¹ * probeSingularIntegral (P.x i) (P.v i)
              (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by
              unfold probeSingularIntegral probeRawIntegral
              exact mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr hNpos.le)
                (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => by positivity)))
        _ = 4 * ((N : ℝ)⁻¹ * ∑ j : Fin N, probeSingularIntegral (P.x i) (P.v i)
              (fun t => S.Y j t ω) (fun t => S.U j t ω) R (Icc a b) 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 4 * (Cprobe * probeH N) := mul_le_mul_of_nonneg_left hAbs2 (by norm_num)
        _ = 4 * Cprobe * probeH N := by ring
    have hTS_le : ∑ j ∈ T_S, P.I_int i j (Icc a b) ≤
        (2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ b := by
      have hCS_nn : 0 ≤ C_S := by dsimp [C_S]; positivity
      calc ∑ j ∈ T_S, P.I_int i j (Icc a b)
          ≤ C_S * R * probeLog N * Real.sqrt (probeH N) := hTS_I_sum
        _ ≤ C_S * (2 * bulkRho N γ b) * probeLog N * Real.sqrt (probeH N) := by gcongr
        _ = (2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ b := by ring
    linarith

/-! ### Step 4: continuity bootstrap and true bounds -/

lemma bulk_continuity_bootstrap
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P)
    {β γ A₀ C₂ : ℝ} (hN1 : 1 < N) (hC₂ : 0 < C₂)
    (hstep : ∀ σ : ℝ, 0 ≤ σ → σ ≤ s →
      (∀ (i : Fin N) (A : Finset (Fin N)),
        IsBulkAdmissible (bulkStrongGraph P B.T A₀ β) (bulkK0 β) i A →
        ∀ t : ℝ, 0 ≤ t → t ≤ σ →
          ‖bulkRemainderIntegral B P i A t‖ ≤
            (2 * (C₂ / (1 - Real.exp (-1)))) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t) →
      ∀ (i : Fin N) (A : Finset (Fin N)),
        IsBulkAdmissible (bulkStrongGraph P B.T A₀ β) (bulkK0 β) i A →
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ σ → b - a ≤ probeH N →
          ‖bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a‖ ≤
            C₂ * (probeLog N * Real.sqrt (probeH N)) *
              ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N)) :
    ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible (bulkStrongGraph P B.T A₀ β) (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          (2 * (C₂ / (1 - Real.exp (-1)))) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t := by
  classical
  have hs0 : 0 ≤ s := (isPhysical_facts hP).1
  have h1e_pos : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith
  let C1 : ℝ := 2 * (C₂ / (1 - Real.exp (-1)))
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hLpos : 0 < probeLog N := probeLog_pos hN1
  have hhpos : 0 < probeH N := probeH_pos hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN1)
  let G := bulkStrongGraph P B.T A₀ β
  let E : Set ℝ := {σ ∈ Icc (0 : ℝ) s |
    ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ σ →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t}
  have h0E : (0 : ℝ) ∈ E := by
    refine ⟨⟨le_rfl, hs0⟩, fun i A _ t ht0 ht => ?_⟩
    have ht_eq : t = 0 := le_antisymm ht ht0
    subst ht_eq
    rw [bulkRemainderIntegral_zero, norm_zero]
    have := bulkRho_nonneg (N := N) (γ := γ) (t := 0) (by omega)
    positivity
  have hEbdd : BddAbove E := ⟨s, fun σ hσ => hσ.1.2⟩
  let σs : ℝ := sSup E
  have hσs0 : 0 ≤ σs := le_csSup hEbdd h0E
  have hσss : σs ≤ s := csSup_le ⟨0, h0E⟩ fun σ hσ => hσ.1.2
  -- Show `σs ∈ E` by continuity.
  have hσsE : σs ∈ E := by
    refine ⟨⟨hσs0, hσss⟩, fun i A hAdm t ht0 htσ => ?_⟩
    by_cases hlt : t < σs
    · obtain ⟨σ, hσE, htσ'⟩ := (lt_csSup_iff hEbdd ⟨0, h0E⟩).mp hlt
      exact hσE.2 i A hAdm t ht0 htσ'.le
    · have hteq : t = σs := le_antisymm htσ (le_of_not_gt hlt)
      subst hteq
      by_cases h0 : σs = 0
      · rw [h0]; exact h0E.2 i A hAdm 0 le_rfl le_rfl
      · have hσs_pos : 0 < σs := lt_of_le_of_ne hσs0 (Ne.symm h0)
        by_contra hgt; push Not at hgt
        let g : ℝ → ℝ := fun u => ‖bulkRemainderIntegral B P i A u‖ -
          C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ u
        have hg_cont : ContinuousOn g (Icc (0 : ℝ) s) :=
          (continuousOn_bulkRemainderIntegral hP i A).norm.sub
            ((continuous_const.mul (continuous_bulkRho N γ)).continuousOn)
        have hg_pos : 0 < g σs := by dsimp [g]; linarith
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hg_cont σs ⟨hσs0, hσss⟩ (g σs / 2) (by linarith)
        let u : ℝ := max 0 (σs - δ / 2)
        have hu_lt : u < σs := max_lt hσs_pos (by linarith)
        have hu_mem : u ∈ Icc (0 : ℝ) s := ⟨le_max_left _ _, hu_lt.le.trans hσss⟩
        have hdist : dist u σs < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
          have : σs - δ / 2 ≤ u := le_max_right _ _
          linarith
        have hgu := hδ u hu_mem hdist
        rw [Real.dist_eq] at hgu
        have hgu_pos : 0 < g u := by linarith [(abs_lt.mp hgu).1]
        obtain ⟨σ, hσE, huσ⟩ := (lt_csSup_iff hEbdd ⟨0, h0E⟩).mp hu_lt
        have hle := hσE.2 i A hAdm u (le_max_left _ _) huσ.le
        dsimp [g] at hgu_pos
        linarith
  -- Apply `hstep` and `geometric_bootstrap` on `[0, σs]` to get a strictly tighter bound `C1 / 2` at `σs`.
  have htight : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ‖bulkRemainderIntegral B P i A σs‖ ≤
        (C1 / 2) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ σs := by
    intro i A hAdm
    have hloc := hstep σs hσs0 hσss hσsE.2 i A hAdm
    have hA0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := (Real.rpow_pos_of_pos hNpos _).le
    have hC_nn : 0 ≤ C₂ * (probeLog N * Real.sqrt (probeH N)) := by positivity
    have hlocal' : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ σs → b - a ≤ probeH N →
        |‖bulkRemainderIntegral B P i A b‖ - ‖bulkRemainderIntegral B P i A a‖| ≤
          (C₂ * (probeLog N * Real.sqrt (probeH N))) *
            (((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N)) := by
      intro a b ha hab hbσ hlen
      calc |‖bulkRemainderIntegral B P i A b‖ - ‖bulkRemainderIntegral B P i A a‖|
          ≤ ‖bulkRemainderIntegral B P i A b - bulkRemainderIntegral B P i A a‖ :=
            abs_norm_sub_norm_le _ _
        _ ≤ C₂ * (probeLog N * Real.sqrt (probeH N)) *
              ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (b / probeH N) := hloc a b ha hab hbσ hlen
        _ = _ := by ring
    have hboot := geometric_bootstrap (h := probeH N) (A := (N : ℝ) ^ (-(1 / 2 : ℝ) + γ))
      (C := C₂ * (probeLog N * Real.sqrt (probeH N))) hhpos hA0 hC_nn
      (f := fun t => ‖bulkRemainderIntegral B P i A t‖)
      (by simp [bulkRemainderIntegral]) hlocal' σs hσs0 le_rfl
    calc ‖bulkRemainderIntegral B P i A σs‖
        = |‖bulkRemainderIntegral B P i A σs‖| := (abs_of_nonneg (norm_nonneg _)).symm
      _ ≤ (C₂ * (probeLog N * Real.sqrt (probeH N))) *
            (((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * Real.exp (σs / probeH N)) * (1 - Real.exp (-1))⁻¹ := hboot
      _ = (C1 / 2) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ σs := by
          dsimp [C1]; unfold bulkRho; field_simp [ne_of_gt h1e_pos]
  -- If `σs < s`, extend `E` past `σs` by continuity on the finite set of admissible pairs `(i, A)`.
  have hσs_eq : σs = s := by
    by_contra hne
    have hlt : σs < s := lt_of_le_of_ne hσss hne
    let Adm : Finset (Fin N × Finset (Fin N)) :=
      Finset.univ.filter (fun p => IsBulkAdmissible G (bulkK0 β) p.1 p.2)
    have hδ_ex : ∀ p : Fin N × Finset (Fin N), p ∈ Adm →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) s, |t - σs| < δ →
          ‖bulkRemainderIntegral B P p.1 p.2 t‖ ≤
            C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t := by
      intro p hp
      have hAdm : IsBulkAdmissible G (bulkK0 β) p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hρ_pos : 0 < bulkRho N γ σs := by
        unfold bulkRho; exact mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.exp_pos _)
      let g : ℝ → ℝ := fun u => C1 * probeLog N * Real.sqrt (probeH N) * bulkRho N γ u -
        ‖bulkRemainderIntegral B P p.1 p.2 u‖
      have hg_cont : ContinuousOn g (Icc (0 : ℝ) s) :=
        ((continuous_const.mul (continuous_bulkRho N γ)).continuousOn).sub
          (continuousOn_bulkRemainderIntegral hP p.1 p.2).norm
      have hg_pos : 0 < g σs := by
        have ht := htight p.1 p.2 hAdm
        have hpos : 0 < (C1 / 2) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ σs := by positivity
        dsimp [g]; linarith
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hg_cont σs ⟨hσs0, hσss⟩ (g σs / 2) (by linarith)
      refine ⟨δ, hδpos, fun t ht hdist => ?_⟩
      have hgt := hδ t ht (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at hgt
      have : 0 < g t := by linarith [(abs_lt.mp hgt).1]
      dsimp [g] at this; linarith
    choose δf hδf_pos hδf using hδ_ex
    let δ : ℝ := if hneA : Adm.Nonempty then
        min (s - σs) (Adm.inf' hneA fun p => if hp : p ∈ Adm then δf p hp else 1) / 2
      else (s - σs) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hneA
      · have hinf : 0 < Adm.inf' hneA (fun p => if hp : p ∈ Adm then δf p hp else 1) := by
          rw [Finset.lt_inf'_iff]; intro p hp; simp only [hp, ↓reduceDIte]; exact hδf_pos p hp
        exact half_pos (lt_min (sub_pos.mpr hlt) hinf)
      · exact half_pos (sub_pos.mpr hlt)
    have hδ_le : δ ≤ s - σs := by
      dsimp [δ]
      split_ifs with hneA
      · have : 0 < s - σs := sub_pos.mpr hlt
        linarith [min_le_left (s - σs) (Adm.inf' hneA fun p => if hp : p ∈ Adm then δf p hp else 1)]
      · linarith
    have hmem_ext : σs + δ ∈ E := by
      refine ⟨⟨by linarith, by linarith⟩, fun i A hAdm t ht0 ht_le => ?_⟩
      by_cases htσ : t ≤ σs
      · exact hσsE.2 i A hAdm t ht0 htσ
      · push Not at htσ
        have hp : (i, A) ∈ Adm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdm⟩
        have hneA : Adm.Nonempty := ⟨(i, A), hp⟩
        have hδ_lt_p : δ < δf (i, A) hp := by
          have h1 : Adm.inf' hneA (fun p => if hp : p ∈ Adm then δf p hp else 1) ≤ δf (i, A) hp :=
            (Finset.inf'_le (fun p => if hp : p ∈ Adm then δf p hp else 1) hp).trans_eq (dif_pos hp)
          have h2 : min (s - σs) (Adm.inf' hneA fun p => if hp : p ∈ Adm then δf p hp else 1) ≤ δf (i, A) hp :=
            (min_le_right _ _).trans h1
          have hpos_p : 0 < δf (i, A) hp := hδf_pos (i, A) hp
          dsimp [δ]; rw [dif_pos hneA]; linarith
        have habs : |t - σs| < δf (i, A) hp := by
          rw [abs_of_pos (sub_pos.mpr htσ)]; linarith
        exact hδf (i, A) hp t ⟨ht0, ht_le.trans (by linarith)⟩ habs
    have hle_sup : σs + δ ≤ σs := le_csSup hEbdd hmem_ext
    linarith
  rw [← hσs_eq]
  exact hσsE.2

/-- Total variation of `P.v i` on `[0, s]` is finite and bounded by `∑_{j ≠ i} P.I_int i j (Icc 0 s)`. -/
lemma bulk_totalVariation_le_sum_I_int
    {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P) (i : Fin N) :
    BoundedVariationOn (P.v i) (Icc (0 : ℝ) s) ∧
      bulkTotalVariation (P.v i) s ≤ ∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s) := by
  classical
  have hs0 : 0 ≤ s := (isPhysical_facts hP).1
  let Fnorm : ℝ → ℝ := fun t => ∑ j ∈ Finset.univ.erase i, ‖bulkPairForce P i j t‖
  have hFnorm_cont : ContinuousOn Fnorm (Icc (0 : ℝ) s) :=
    continuousOn_finset_sum_real _ fun j hj =>
      (continuousOn_bulkPairForce hP (Finset.mem_erase.mp hj).1.symm).norm
  have hFnorm_int : IntervalIntegrable Fnorm volume (0 : ℝ) s := by
    rw [← uIcc_of_le hs0] at hFnorm_cont
    exact hFnorm_cont.intervalIntegrable
  have hFnorm_nn : ∀ t, 0 ≤ Fnorm t := fun t => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hInt_eq : ∫ t in (0 : ℝ)..s, Fnorm t = ∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s) := by
    dsimp [Fnorm]
    rw [integral_finset_sum_real _ fun j hj =>
      ((continuousOn_bulkPairForce hP (Finset.mem_erase.mp hj).1.symm).norm).intervalIntegrable_of_Icc hs0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_of_le hs0, setIntegral_congr_set Ioc_ae_eq_Icc]
    calc ∫ t in Icc (0 : ℝ) s, ‖bulkPairForce P i j t‖
        = ∫ t in Icc (0 : ℝ) s, P.N⁻¹ * (P.r i j t ^ 2)⁻¹ :=
          integral_congr_ae (Filter.Eventually.of_forall fun t => norm_bulkPairForce P i j t)
      _ = P.I_int i j (Icc (0 : ℝ) s) := by unfold GroupSystem.I_int; rw [integral_const_mul]
  have heVar_le : eVariationOn (P.v i) (Icc (0 : ℝ) s) ≤
      ENNReal.ofReal (∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s)) := by
    unfold eVariationOn
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ => ?_
    have hfilt : (Finset.univ.filter fun j : Fin N => j ≠ i) = Finset.univ.erase i := by ext j; simp
    have hstep : ∀ k : ℕ, k < n →
        edist (P.v i (u (k + 1))) (P.v i (u k)) ≤
          ENNReal.ofReal (∫ t in u k..u (k + 1), Fnorm t) := by
      intro k hk
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : u k ≤ u (k + 1) := hu_mono (Nat.le_succ k)
      rw [physical_v_sub_eq hP i (hu_mem k) (hu_mem (k + 1)), hfilt]
      have hint_sum : IntervalIntegrable (fun t => ∑ j ∈ Finset.univ.erase i, bulkPairForce P i j t)
          volume (u k) (u (k + 1)) :=
        (intervalIntegrable_bulkPairForce_sum hP i (Finset.univ.erase i) (Finset.notMem_erase i _)).mono_set
          (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact hu_mem k)
            (by rw [uIcc_of_le hs0]; exact hu_mem (k + 1)))
      have hint_fn : IntervalIntegrable Fnorm volume (u k) (u (k + 1)) :=
        hFnorm_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact hu_mem k)
          (by rw [uIcc_of_le hs0]; exact hu_mem (k + 1)))
      calc ‖∫ t in u k..u (k + 1), ∑ j ∈ Finset.univ.erase i, bulkPairForce P i j t‖
          ≤ ∫ t in u k..u (k + 1), ‖∑ j ∈ Finset.univ.erase i, bulkPairForce P i j t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle
        _ ≤ ∫ t in u k..u (k + 1), Fnorm t :=
            intervalIntegral.integral_mono_on hle hint_sum.norm hint_fn fun t _ => norm_sum_le _ _
    have hsum_le : ∑ k ∈ Finset.range n, edist (P.v i (u (k + 1))) (P.v i (u k)) ≤
        ENNReal.ofReal (∑ k ∈ Finset.range n, ∫ t in u k..u (k + 1), Fnorm t) := by
      calc ∑ k ∈ Finset.range n, edist (P.v i (u (k + 1))) (P.v i (u k))
          ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (∫ t in u k..u (k + 1), Fnorm t) :=
            Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
        _ = ENNReal.ofReal (∑ k ∈ Finset.range n, ∫ t in u k..u (k + 1), Fnorm t) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ =>
              intervalIntegral.integral_nonneg (hu_mono (Nat.le_succ k)) fun t _ => hFnorm_nn t).symm
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have htelesc : ∑ k ∈ Finset.range n, ∫ t in u k..u (k + 1), Fnorm t =
        ∫ t in u 0..u n, Fnorm t :=
      intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
        hFnorm_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hs0]; exact hu_mem k)
          (by rw [uIcc_of_le hs0]; exact hu_mem (k + 1)))
    rw [htelesc, ← hInt_eq]
    have h0_u0 : IntervalIntegrable Fnorm volume 0 (u 0) :=
      hFnorm_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact ⟨le_rfl, hs0⟩)
        (by rw [uIcc_of_le hs0]; exact hu_mem 0))
    have hu0_un : IntervalIntegrable Fnorm volume (u 0) (u n) :=
      hFnorm_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact hu_mem 0)
        (by rw [uIcc_of_le hs0]; exact hu_mem n))
    have hun_s : IntervalIntegrable Fnorm volume (u n) s :=
      hFnorm_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact hu_mem n)
        (by rw [uIcc_of_le hs0]; exact ⟨hs0, le_rfl⟩))
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals h0_u0 hu0_un
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (h0_u0.trans hu0_un) hun_s
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..u 0, Fnorm t :=
      intervalIntegral.integral_nonneg (hu_mem 0).1 fun t _ => hFnorm_nn t
    have hnn2 : 0 ≤ ∫ t in u n..s, Fnorm t :=
      intervalIntegral.integral_nonneg (hu_mem n).2 fun t _ => hFnorm_nn t
    linarith
  refine ⟨ne_of_lt (lt_of_le_of_lt heVar_le ENNReal.ofReal_lt_top), ?_⟩
  unfold bulkTotalVariation
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s) :=
    Finset.sum_nonneg fun j _ => P.I_int_nonneg i j _
  calc (eVariationOn (P.v i) (Icc (0 : ℝ) s)).toReal
      ≤ (ENNReal.ofReal (∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top heVar_le
    _ = ∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s) := ENNReal.toReal_ofReal hsum_nn

set_option maxHeartbeats 1200000 in
/-- **Proposition `p:bulk`** (Section 1.4, *A comparison on prefixes of the exact system*). -/
theorem proposition_bulk_proof
    (B : VlasovBackground) (β γ : ℝ) (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (Cstar : ℝ) (hCstar : 0 < Cstar) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (Cprobe : ℝ) (hCprobe : 0 < Cprobe) :
    ∃ C₁ C : ℝ, 0 < C₁ ∧ 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
          (ω : Ω) (s : ℝ) (P : GroupSystem N),
          IsPhysicalSystem B S ω s P →
          (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
          (∀ i j : Fin N, i ≠ j →
            (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
          probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ)
            (dyadicScaleList N γ) ω →
          bulkTreeCondition P B.T A₀ (bulkK0 β) →
          bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
          let G := bulkStrongGraph P B.T A₀ β
          (∀ i : Fin N, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
            (∀ U : Finset (Fin N),
              IsUnionOfOneOrTwoStrongComponents G U →
                FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
            (∀ (i : Fin N) (A : Finset (Fin N)),
              IsBulkAdmissible G (bulkK0 β) i A →
                ∀ t : ℝ, 0 ≤ t → t ≤ s →
                  ‖bulkRemainderIntegral B P i A t‖ ≤
                    C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t) ∧
            (∀ i : Fin N, bulkTrueBounds P s i C) := by
  classical
  -- Fix constants depending ONLY on `(B, β, γ, Cstar, A₀, Cprobe)`.
  let Ct : ℝ := bulkTraceConst B β
  have hCt_pos : 0 < Ct := bulkTraceConst_pos B β
  let G0 : ℝ := 1 + B.L0 * Real.exp B.L0
  have hG0_pos : 0 < G0 := by
    have : 0 ≤ B.L0 * Real.exp B.L0 := mul_nonneg B.hL0 (Real.exp_pos _).le; linarith
  let Cshift : ℝ := (bulkK0 β : ℝ) * Ct
  have hCshift_nn : 0 ≤ Cshift := mul_nonneg (Nat.cast_nonneg _) hCt_pos.le
  let Cinv : ℝ := Real.sqrt Ct
  have hCinv_pos : 0 < Cinv := Real.sqrt_pos.mpr hCt_pos
  let C_S : ℝ := Ct * Real.sqrt (A₀ * (Cprobe + 1) * Real.exp (2 * Cstar)) + 1
  have hCS_pos : 0 < C_S := by dsimp [C_S]; positivity
  let C_base : ℝ := C_S + 1 + 1 + Cprobe + (Cprobe + 1) * Cprobe
  have hCbase_pos : 0 < C_base := by dsimp [C_base]; positivity
  let C₂ : ℝ := 2 * C_base
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have h1e_pos : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith
  let C₁ : ℝ := 2 * (C₂ / (1 - Real.exp (-1)))
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let Cgm : ℝ := TestGroup.gmConst (bulkKStar β) 1 B.C0 B.Emax
  have hCgm_pos : 0 < Cgm := by
    unfold Cgm TestGroup.gmConst
    have hC0 : 0 < B.C0 := lt_of_lt_of_le zero_lt_one B.hC0
    have hE : 0 ≤ B.Emax := B.hEmax
    positivity
  let C_I : ℝ := (bulkK0 β : ℝ) * Cgm + 8 * Cprobe + 1
  let C : ℝ := Cgm + C_I + C_I + Cgm
  have hC_pos : 0 < C := by dsimp [C, C_I]; positivity
  -- Helper: `probeLog N → ∞` as `N → ∞`.
  have hlog_tend : Tendsto (fun N : ℕ => probeLog N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Helper: `exp (L^(4/5)) ≤ N^ε` for any `ε > 0` and large `N`.
  have hexp_subpoly : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Real.exp (1 / probeH N) ≤ (N : ℝ) ^ ε := by
    intro ε hε
    have hevL : ∀ᶠ N : ℕ in atTop, max 2 (ε⁻¹ ^ 5) ≤ probeLog N :=
      hlog_tend.eventually (eventually_ge_atTop _)
    filter_upwards [hevL, eventually_ge_atTop 3] with N hL hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL2 : 2 ≤ probeLog N := (le_max_left _ _).trans hL
    have hLpos : 0 < probeLog N := by linarith
    have hLε : ε⁻¹ ^ 5 ≤ probeLog N := (le_max_right _ _).trans hL
    have hL15 : ε⁻¹ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hLε (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have h1h_eq : 1 / probeH N = (probeLog N) ^ (4 / 5 : ℝ) := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, one_div, inv_inv]
    have h1h_le : 1 / probeH N ≤ ε * probeLog N := by
      rw [h1h_eq]
      have hmul := mul_le_mul_of_nonneg_left hL15 (mul_nonneg hε.le (Real.rpow_nonneg hLpos.le (4 / 5 : ℝ)))
      have hL1 : (probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ) = probeLog N := by
        rw [← Real.rpow_add hLpos]; norm_num
      calc (probeLog N) ^ (4 / 5 : ℝ)
          = (ε * (probeLog N) ^ (4 / 5 : ℝ)) * ε⁻¹ := by field_simp [ne_of_gt hε]
        _ ≤ (ε * (probeLog N) ^ (4 / 5 : ℝ)) * (probeLog N) ^ (1 / 5 : ℝ) := hmul
        _ = ε * ((probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ)) := by ring
        _ = ε * probeLog N := by rw [hL1]
    calc Real.exp (1 / probeH N)
        ≤ Real.exp (ε * probeLog N) := Real.exp_le_exp.mpr h1h_le
      _ = (N : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hNpos]; unfold probeLog; ring_nf
  -- Collect all 11 asymptotic conditions as `∀ᶠ N in atTop`.
  have hev1 : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 2 ≤ probeLog N :=
    (eventually_ge_atTop 3).and (hlog_tend.eventually (eventually_ge_atTop 2))
  have hev2 : ∀ᶠ N : ℕ in atTop, 1 / probeH N + Real.log 2 ≤ γ * probeLog N := by
    have hγpos : 0 < γ := lt_trans hβ hβγ
    have h1 : ∀ᶠ N : ℕ in atTop, (2 / γ) ^ 5 ≤ probeLog N := hlog_tend.eventually (eventually_ge_atTop _)
    have h2 : ∀ᶠ N : ℕ in atTop, 2 * Real.log 2 / γ ≤ probeLog N := hlog_tend.eventually (eventually_ge_atTop _)
    filter_upwards [hev1, h1, h2] with N ⟨_, hL2⟩ hL1 hL2'
    have hLpos : 0 < probeLog N := by linarith
    have h15 : 2 / γ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have h1h : 1 / probeH N ≤ (γ / 2) * probeLog N := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, one_div, inv_inv]
      have hL1eq : (probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ) = probeLog N := by
        rw [← Real.rpow_add hLpos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h15 (mul_nonneg (by positivity : 0 ≤ γ / 2) (Real.rpow_nonneg hLpos.le (4 / 5 : ℝ)))
      calc (probeLog N) ^ (4 / 5 : ℝ)
          = ((γ / 2) * (probeLog N) ^ (4 / 5 : ℝ)) * (2 / γ) := by field_simp [ne_of_gt hγpos]
        _ ≤ ((γ / 2) * (probeLog N) ^ (4 / 5 : ℝ)) * (probeLog N) ^ (1 / 5 : ℝ) := hmul
        _ = (γ / 2) * probeLog N := by rw [mul_assoc, hL1eq]
    have hlog2 : Real.log 2 ≤ (γ / 2) * probeLog N := by
      have := mul_le_mul_of_nonneg_left hL2' (by positivity : 0 ≤ γ / 2)
      have heq : (γ / 2) * (2 * Real.log 2 / γ) = Real.log 2 := by field_simp [ne_of_gt hγpos]
      linarith
    linarith
  have hev3 : ∀ᶠ N : ℕ in atTop,
      C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hgap : 0 < (1 / 6 : ℝ) - γ := by linarith
    obtain ⟨N_a, hNa⟩ := bulk_exists_log_pow_le_rpow (a := ((1 / 6 : ℝ) - γ) / 2) (by linarith) 1 C₁ hC₁_pos.le
    filter_upwards [hev1, hexp_subpoly (((1 / 6 : ℝ) - γ) / 2) (by linarith), eventually_ge_atTop N_a] with N ⟨hN3, hL2⟩ hexp hN_a
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < probeLog N := by linarith
    have hh_le1 : probeH N ≤ 1 := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hLpos _)]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    have hsqh : Real.sqrt (probeH N) ≤ 1 := Real.sqrt_le_one.mpr hh_le1
    have hC1L : C₁ * probeLog N ≤ (N : ℝ) ^ (((1 / 6 : ℝ) - γ) / 2) := by
      simpa [probeLog] using hNa N hN_a
    unfold bulkRho
    calc C₁ * probeLog N * Real.sqrt (probeH N) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * Real.exp (1 / probeH N))
        ≤ (C₁ * probeLog N * 1) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (N : ℝ) ^ (((1 / 6 : ℝ) - γ) / 2)) := by
          gcongr
      _ ≤ (N : ℝ) ^ (((1 / 6 : ℝ) - γ) / 2) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (N : ℝ) ^ (((1 / 6 : ℝ) - γ) / 2)) := by
          rw [mul_one]; gcongr
      _ = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
  have hev4 : ∀ᶠ N : ℕ in atTop, C₁ * Real.sqrt (probeH N) ≤ probeLog N := by
    filter_upwards [hev1, hlog_tend.eventually (eventually_ge_atTop C₁)] with N ⟨_, hL2⟩ hLC1
    have hLpos : 0 < probeLog N := by linarith
    have hh_le1 : probeH N ≤ 1 := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hLpos _)]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    have hsqh : Real.sqrt (probeH N) ≤ 1 := Real.sqrt_le_one.mpr hh_le1
    nlinarith [hC₁_pos]
  have hev5 : ∀ᶠ N : ℕ in atTop,
      ((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) * probeLog N +
        (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 ≤
        (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 * probeH N := by
    let K5 : ℝ := ((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) + (bulkK0 β : ℝ) * Real.exp (2 * Cstar)
    have hK5_nn : 0 ≤ K5 := by dsimp [K5]; positivity
    obtain ⟨N5, hN5⟩ := bulk_exists_log_pow_le_rpow (a := 2 * γ) (by linarith) 6 K5 hK5_nn
    filter_upwards [hev1, eventually_ge_atTop N5] with N ⟨hN3, hL2⟩ hN5'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < probeLog N := by linarith
    have hL1 : 1 ≤ probeLog N := by linarith
    have hhpos : 0 < probeH N := probeH_pos (by omega)
    have hpow_rhs : (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) ^ 2 = (N : ℝ) ^ (2 * γ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) 2, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_one_add' hNpos.le (by push_cast; linarith)]
      congr 1; push_cast; ring
    have hL45 : (probeLog N) ^ (4 / 5 : ℝ) ≤ probeLog N := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (4 / 5 : ℝ) ≤ 1)
    have hLHS_le : (((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) * probeLog N +
        (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5) * (probeLog N) ^ (4 / 5 : ℝ) ≤
        K5 * (probeLog N) ^ 6 := by
      have h1 : (1 : ℝ) ≤ (probeLog N) ^ 5 := one_le_pow₀ hL1
      have h2 : probeLog N ≤ (probeLog N) ^ 5 := by
        calc probeLog N = (probeLog N) ^ 1 := (pow_one _).symm
          _ ≤ (probeLog N) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
      have h3 : ((2 * bulkK0 β : ℝ) + 1) + Real.exp (2 * Cstar) * probeLog N +
          (bulkK0 β : ℝ) * Real.exp (2 * Cstar) * (probeLog N) ^ 5 ≤ K5 * (probeLog N) ^ 5 := by
        dsimp [K5]
        have he_nn : 0 ≤ Real.exp (2 * Cstar) := (Real.exp_pos _).le
        have hk_nn : 0 ≤ (2 * bulkK0 β : ℝ) + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hk_nn, mul_le_mul_of_nonneg_left h2 he_nn]
      calc _ ≤ (K5 * (probeLog N) ^ 5) * probeLog N :=
            mul_le_mul h3 hL45 (Real.rpow_nonneg hLpos.le _) (by positivity)
        _ = K5 * (probeLog N) ^ 6 := by ring
    rw [hpow_rhs]; unfold probeH; rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    exact hLHS_le.trans (by simpa [probeLog] using hN5 N hN5')
  have hev6 : ∀ᶠ N : ℕ in atTop,
      Ct * Real.sqrt (A₀ * probeLog N / (N : ℝ)) *
        (Real.exp (2 * Cstar) * probeLog N * (N : ℝ) ^ (β / 2)) ≤
        1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N) := by
    obtain ⟨N6, hN6⟩ := bulk_strongTerm_absorption (β := β) (γ := γ) (A₀ := A₀) (Cstar := Cstar)
      (Ct := Ct) (C := 1) hβ hβγ hA₀.le hCstar.le hCt_pos.le one_pos
    filter_upwards [eventually_ge_atTop N6] with N hN
    exact hN6 N hN _ le_rfl
  have hev7 : ∀ᶠ N : ℕ in atTop,
      G0 * C₁ * probeLog N * Real.sqrt (probeH N) * probeH N ≤ 1 := by
    filter_upwards [hev1, hlog_tend.eventually (eventually_ge_atTop ((G0 * C₁) ^ 5))] with N ⟨_, hL2⟩ hL
    have hLpos : 0 < probeLog N := by linarith
    have hhpos : 0 < probeH N := probeH_pos (by omega)
    have hL15 : G0 * C₁ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have hprod : probeLog N * Real.sqrt (probeH N) * probeH N = (probeLog N) ^ (-(1 / 5 : ℝ)) := by
      unfold probeH
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le, ← Real.rpow_one_add' hLpos.le (by norm_num),
        ← Real.rpow_add hLpos]
      congr 1; norm_num
    rw [show G0 * C₁ * probeLog N * Real.sqrt (probeH N) * probeH N =
      (G0 * C₁) * (probeLog N * Real.sqrt (probeH N) * probeH N) by ring, hprod,
      Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
    exact hL15
  have hev8 : ∀ᶠ N : ℕ in atTop, G0 * Cshift * Cinv * A₀ / probeLog N ≤ 1 / 4 := by
    filter_upwards [hev1, hlog_tend.eventually (eventually_ge_atTop (4 * G0 * Cshift * Cinv * A₀))] with N ⟨_, hL2⟩ hL
    have hLpos : 0 < probeLog N := by linarith
    rw [div_le_iff₀ hLpos]; linarith
  have hev9 : ∀ᶠ N : ℕ in atTop,
      12 * G0 * C₁ * Cprobe * probeLog N * (probeH N) ^ (3 / 2 : ℝ) ≤ 1 := by
    filter_upwards [hev1, hlog_tend.eventually (eventually_ge_atTop ((12 * G0 * C₁ * Cprobe) ^ 5))] with N ⟨_, hL2⟩ hL
    have hLpos : 0 < probeLog N := by linarith
    have hL15 : 12 * G0 * C₁ * Cprobe ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have hprod : probeLog N * (probeH N) ^ (3 / 2 : ℝ) = (probeLog N) ^ (-(1 / 5 : ℝ)) := by
      unfold probeH
      rw [← Real.rpow_mul hLpos.le, ← Real.rpow_one_add' hLpos.le (by norm_num)]
      congr 1; norm_num
    rw [show 12 * G0 * C₁ * Cprobe * probeLog N * (probeH N) ^ (3 / 2 : ℝ) =
      (12 * G0 * C₁ * Cprobe) * (probeLog N * (probeH N) ^ (3 / 2 : ℝ)) by ring, hprod,
      Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
    exact hL15
  have hev10 : ∀ᶠ N : ℕ in atTop,
      12 * G0 * (8 * Cshift * A₀ * Real.sqrt (A₀ * probeLog N) * probeLog N *
        (N : ℝ) ^ (-(1 + β) / 2) * ((bulkK0 β : ℝ) * Real.exp (2 * Cstar) * probeLog N)) ≤
      1 * ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ)) * probeLog N * Real.sqrt (probeH N) := by
    let K10 : ℝ := 12 * G0 * (8 * Cshift * A₀ * Real.sqrt A₀ * ((bulkK0 β : ℝ) * Real.exp (2 * Cstar)))
    have hK10_nn : 0 ≤ K10 := by dsimp [K10]; positivity
    obtain ⟨N10, hN10⟩ := bulk_exists_log_pow_le_rpow (a := γ + β / 2) (by linarith) 3 K10 hK10_nn
    filter_upwards [hev1, eventually_ge_atTop N10] with N ⟨hN3, hL2⟩ hN10'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < probeLog N := by linarith
    have hL1 : 1 ≤ probeLog N := by linarith
    have hsqrt_eq : Real.sqrt (A₀ * probeLog N) = Real.sqrt A₀ * Real.sqrt (probeLog N) :=
      Real.sqrt_mul hA₀.le _
    have hLpow : Real.sqrt (probeLog N) * probeLog N * (probeLog N) ^ (2 / 5 : ℝ) ≤ (probeLog N) ^ 3 := by
      have h1 : Real.sqrt (probeLog N) ≤ probeLog N := by
        calc Real.sqrt (probeLog N) ≤ Real.sqrt ((probeLog N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = probeLog N := Real.sqrt_sq hLpos.le
      have h2 : (probeLog N) ^ (2 / 5 : ℝ) ≤ probeLog N := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_right h1 hLpos.le) h2 (Real.rpow_nonneg hLpos.le _) (by positivity)
      linarith [show probeLog N * probeLog N * probeLog N = (probeLog N) ^ 3 by ring]
    have hsqrt_h : Real.sqrt (probeH N) = ((probeLog N) ^ (2 / 5 : ℝ))⁻¹ := by
      unfold probeH; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le,
        show -(4 / 5 : ℝ) * (1 / 2 : ℝ) = -(2 / 5 : ℝ) by norm_num, Real.rpow_neg hLpos.le]
    rw [hsqrt_h, one_mul, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    have hNpow : (N : ℝ) ^ (-(1 + β) / 2) * (N : ℝ) ^ (γ + β / 2) = (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hLHS : 12 * G0 * (8 * Cshift * A₀ * Real.sqrt (A₀ * probeLog N) * probeLog N *
          (N : ℝ) ^ (-(1 + β) / 2) * ((bulkK0 β : ℝ) * Real.exp (2 * Cstar) * probeLog N)) *
          (probeLog N) ^ (2 / 5 : ℝ) =
        (K10 * (Real.sqrt (probeLog N) * probeLog N * (probeLog N) ^ (2 / 5 : ℝ))) *
          ((N : ℝ) ^ (-(1 + β) / 2) * probeLog N) := by
      rw [hsqrt_eq]; dsimp [K10]; ring
    rw [hLHS]
    calc (K10 * (Real.sqrt (probeLog N) * probeLog N * (probeLog N) ^ (2 / 5 : ℝ))) *
            ((N : ℝ) ^ (-(1 + β) / 2) * probeLog N)
        ≤ (K10 * (probeLog N) ^ 3) * ((N : ℝ) ^ (-(1 + β) / 2) * probeLog N) := by gcongr
      _ ≤ (N : ℝ) ^ (γ + β / 2) * ((N : ℝ) ^ (-(1 + β) / 2) * probeLog N) := by
            have := hN10 N hN10'; unfold probeLog; gcongr
      _ = ((N : ℝ) ^ (-(1 + β) / 2) * (N : ℝ) ^ (γ + β / 2)) * probeLog N := by ring
      _ = (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * probeLog N := by rw [hNpow]
  have hev11 : ∀ᶠ N : ℕ in atTop,
      (1 / probeH N + 1) * (2 * C_S * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) ≤ 1 := by
    obtain ⟨N11, hN11⟩ := bulk_exists_log_pow_le_rpow (a := 1 / 3) (by norm_num) 1 (4 * C_S / C₁) (by positivity)
    filter_upwards [hev1, hev3, eventually_ge_atTop N11] with N ⟨hN3, hL2⟩ h3 hN11'
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < probeLog N := by linarith
    have hL1 : 1 ≤ probeLog N := by linarith
    have h1h : 1 / probeH N + 1 ≤ 2 * probeLog N := by
      unfold probeH; rw [Real.rpow_neg hLpos.le, one_div, inv_inv]
      have : (probeLog N) ^ (4 / 5 : ℝ) ≤ probeLog N := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (4 / 5 : ℝ) ≤ 1)
      linarith
    have hrho_le : 2 * C_S * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 ≤
        (2 * C_S / C₁) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * C_S / C₁)
      have heq : (2 * C_S / C₁) * (C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) =
          2 * C_S * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 := by
        field_simp [ne_of_gt hC₁_pos]
      rwa [heq] at h
    calc (1 / probeH N + 1) * (2 * C_S * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1)
        ≤ (2 * probeLog N) * ((2 * C_S / C₁) * (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul h1h hrho_le (by have := bulkRho_nonneg (N := N) (γ := γ) (t := 1) (by omega); positivity) (by positivity)
      _ = ((4 * C_S / C₁) * probeLog N) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
          have := hN11 N hN11'; simp only [pow_one] at this; unfold probeLog; gcongr
      _ = 1 := by rw [← Real.rpow_add hNpos]; norm_num
  -- Combine all 11 eventual conditions to obtain `N₀`.
  have hall := (((((((((hev1.and hev2).and hev3).and hev4).and hev5).and hev6).and
    hev7).and hev8).and hev9).and hev10).and hev11
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨C₁, C, hC₁_pos, hC_pos, N₀, ?_⟩
  intro N hN Ω _ S ω s P hP hSupport hSep0 hgood htree harm G
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN3, hL2⟩, hscale⟩, hsmall1⟩, hRsmall1⟩, hcard_abs⟩, hstrong_abs⟩,
    hg0_abs⟩, hε_abs⟩, hsec1_abs⟩, hsec2_abs⟩, hI11⟩ := hN₀ N hN
  rcases isPhysical_facts hP with ⟨hs0, hsT, ht0P, ht1P, hPN, hcls⟩
  have hN1 : 1 < N := by omega
  have hhpos : 0 < probeH N := probeH_pos hN1
  have hLpos : 0 < probeLog N := by linarith
  have hh_le1 : probeH N ≤ 1 := by
    unfold probeH; rw [Real.rpow_neg hLpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hLpos _)]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  -- Item 1: Strong component size bound.
  have hcomp : ∀ i : Fin N, (bulkStrongComponent G i).card ≤ bulkK0 β :=
    bulkStrongComponent_card_le P B.T A₀ β (by rw [hPN]; exact_mod_cast hN1) hβ htree
  -- Item 3: Global remainder bound via Step 3 + continuity bootstrap!
  have hrem_global : ∀ (i : Fin N) (A : Finset (Fin N)),
      IsBulkAdmissible G (bulkK0 β) i A →
      ∀ t : ℝ, 0 ≤ t → t ≤ s →
        ‖bulkRemainderIntegral B P i A t‖ ≤
          C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t :=
    bulk_continuity_bootstrap hP (β := β) (γ := γ) (A₀ := A₀) (C₂ := C₂) hN1 hC₂_pos
      (fun σ hσ0 hσs hremσ i A hAdm a b ha hab hbσ hlen =>
        (bulk_step3_short_interval hP hβ hβγ hγ hCstar hA₀ hCprobe hC₁_pos.le
          hSupport hSep0 hgood htree harm hN3 hL2 hscale hsmall1 hRsmall1
          hcard_abs hstrong_abs hg0_abs hε_abs hsec1_abs hsec2_abs hσ0 hσs hremσ
          i A hAdm a b ha hab hbσ hlen).1)
  have hsmall_s : C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ s ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (bulkRho_le_of_le hN1 (hsT.trans B.hT_le_one)) (by positivity)).trans hsmall1
  -- Item 2: Unions of one or two strong components form test groups on `[0, s]`.
  have hTestGroups : ∀ U : Finset (Fin N),
      IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s (bulkKStar β) U :=
    fun U hU => formsBulkTestGroupOn_of_remainderBound hP hN3 hU hcomp hC₁_pos.le
      hrem_global hsmall_s hSupport hSep0
  -- Item 4: True bounds `bulkTrueBounds P s i C` for every `i : Fin N`.
  have hTrue : ∀ i : Fin N, bulkTrueBounds P s i C := by
    intro i
    -- (a) `bulkSupOn (‖P.x i t‖ + ‖P.v i t‖) s ≤ Cgm` via `TG` on `comp(i) ∪ comp(i)`.
    obtain ⟨m, e, TG, he, hmle, hmem, hTGt0, hTGt1, hTGN, hTGL0, hTGC0, hTGEmax, hTGG, hTGcls,
      hxagree, hvagree, _, _⟩ := hTestGroups (bulkStrongComponent G i ∪ bulkStrongComponent G i) ⟨i, i, rfl⟩
    obtain ⟨a0, hea0⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
    have hapr := TG.apriori_bounds hmle
    have hCgm_eq : TestGroup.gmConst (bulkKStar β) TG.G TG.C₀ TG.Emax = Cgm := by
      simp [Cgm, hTGG, hTGC0, hTGEmax]
    rw [hCgm_eq] at hapr
    have hsup_xv : bulkSupOn (fun t => ‖P.x i t‖ + ‖P.v i t‖) s ≤ Cgm := by
      unfold bulkSupOn
      refine csSup_le ⟨‖P.x i 0‖ + ‖P.v i 0‖, 0, ⟨le_rfl, hs0⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have htJ : t ∈ TG.J := by rw [GroupSystem.J, hTGt0, hTGt1]; exact ht
      rw [← hea0, ← hxagree a0 t ht, ← hvagree a0 t ht]
      exact hapr.1 a0 t htJ
    -- (b) `bulkMaxPairInverseSep P i s ≤ Cgm` via `TG` on `comp(i) ∪ comp(j)` for each `j ≠ i`.
    have hmax_inv : bulkMaxPairInverseSep P i s ≤ Cgm := by
      unfold bulkMaxPairInverseSep
      by_cases hne : ({x : ℝ | ∃ j : Fin N, j ≠ i ∧ ∃ t ∈ Icc (0 : ℝ) s, x = (P.N * P.r i j t)⁻¹}).Nonempty
      · refine csSup_le hne ?_
        rintro _ ⟨j, hji, t, ht, rfl⟩
        obtain ⟨m', e', TG', _, hmle', hmem', hTGt0', hTGt1', hTGN', _, hTGC0', hTGEmax', hTGG', hTGcls',
          hxagree', _, _, _⟩ := hTestGroups (bulkStrongComponent G i ∪ bulkStrongComponent G j) ⟨i, j, rfl⟩
        obtain ⟨ai, hai⟩ := (hmem' i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
        obtain ⟨aj, haj⟩ := (hmem' j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
        have hsim' : TG'.sim ai aj := ⟨by simp [hTGcls'], fun h => hji (by rw [← hai, ← haj, h])⟩
        have hapr' := TG'.apriori_bounds hmle'
        have hCgm_eq' : TestGroup.gmConst (bulkKStar β) TG'.G TG'.C₀ TG'.Emax = Cgm := by
          simp [Cgm, hTGG', hTGC0', hTGEmax']
        rw [hCgm_eq'] at hapr'
        have hr_eq : TG'.r ai aj t = P.r i j t := by
          unfold GroupSystem.r; rw [hxagree' ai t ht, hxagree' aj t ht, hai, haj]
        have htJ' : t ∈ TG'.J := by rw [GroupSystem.J, hTGt0', hTGt1']; exact ht
        simpa [hTGN', hr_eq] using hapr'.2.2.1 ai aj hsim' t htJ'
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hCgm_pos.le
    -- (c) `∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc 0 s) ≤ C_I`.
    have hsum_I : ∑ j ∈ Finset.univ.erase i, P.I_int i j (Icc (0 : ℝ) s) ≤ C_I := by
      let A : Finset (Fin N) := bulkStrongNeighbors G i
      have hAdmA : IsBulkAdmissible G (bulkK0 β) i A := isBulkAdmissible_bulkStrongNeighbors G β hβ hcomp i
      have hpart : Finset.univ.erase i = A ∪ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
        constructor
        · intro hji; by_cases hjA : j ∈ A; exact Or.inl hjA; exact Or.inr ⟨hjA, hji⟩
        · rintro (hjA | ⟨_, hji⟩)
          · exact fun h => hAdmA.1 (h ▸ hjA)
          · exact hji
      have hdisj : Disjoint A (Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i)) := by
        rw [Finset.disjoint_left]; intro j hjA h2; exact (Finset.mem_filter.mp h2).2.1 hjA
      rw [hpart, Finset.sum_union hdisj]
      -- Strong neighbors `j ∈ A`: each has `P.I_int i j (Icc 0 s) ≤ Cgm`.
      have hA_sum : ∑ j ∈ A, P.I_int i j (Icc (0 : ℝ) s) ≤ (bulkK0 β : ℝ) * Cgm := by
        have hterm : ∀ j ∈ A, P.I_int i j (Icc (0 : ℝ) s) ≤ Cgm := by
          intro j hj
          have hAdj : G.Adj i j := (Finset.mem_filter.mp hj).2
          have hjU : j ∈ bulkStrongComponent G i ∪ bulkStrongComponent G i :=
            Finset.mem_union_left _ ((mem_bulkStrongComponent G i j).mpr hAdj.reachable)
          obtain ⟨aj, haj⟩ := (hmem j).mp hjU
          have hsim : TG.sim a0 aj := ⟨by simp [hTGcls], fun h => G.ne_of_adj hAdj (by rw [← hea0, ← haj, h])⟩
          have hIeq : P.I_int i j (Icc (0 : ℝ) s) = TG.I_int a0 aj TG.J := by
            unfold GroupSystem.I_int TestGroup.I_int
            rw [GroupSystem.J, hTGt0, hTGt1, hTGN]
            congr 1
            refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            have hr : TG.r a0 aj t = P.r i j t := by
              unfold GroupSystem.r; rw [hxagree a0 t ht, hxagree aj t ht, hea0, haj]
            rw [hr]
          rw [hIeq]; exact hapr.2.2.2 a0 aj hsim
        have hAsub : A ⊆ bulkStrongComponent G i := fun j hj =>
          (mem_bulkStrongComponent G i j).mpr (Finset.mem_filter.mp hj).2.reachable
        have hAcard : (A.card : ℝ) ≤ (bulkK0 β : ℝ) := by
          exact_mod_cast (Finset.card_le_card hAsub).trans (hcomp i)
        calc ∑ j ∈ A, P.I_int i j (Icc (0 : ℝ) s)
            ≤ ∑ _j ∈ A, Cgm := Finset.sum_le_sum hterm
          _ = (A.card : ℝ) * Cgm := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (bulkK0 β : ℝ) * Cgm := mul_le_mul_of_nonneg_right hAcard hCgm_pos.le
      -- Remaining `j ∉ A ∧ j ≠ i`: cover `[0, s]` by `M = ⌈s / h⌉` intervals of length `≤ h`.
      have hoffA_sum : ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i), P.I_int i j (Icc (0 : ℝ) s) ≤
          8 * Cprobe + 1 := by
        let M : ℕ := Nat.ceil (s / probeH N)
        let a_k : ℕ → ℝ := fun k => min s ((k : ℝ) * probeH N)
        have ha_mono : ∀ k, a_k k ≤ a_k (k + 1) := fun k =>
          min_le_min le_rfl (by push_cast; nlinarith [hhpos])
        have ha_nn : ∀ k, 0 ≤ a_k k := fun k => le_min hs0 (by positivity)
        have ha_le_s : ∀ k, a_k k ≤ s := fun k => min_le_left _ _
        have ha_len : ∀ k, a_k (k + 1) - a_k k ≤ probeH N := by
          intro k; dsimp [a_k]
          by_cases h1 : s ≤ (k : ℝ) * probeH N
          · have h2 : s ≤ ((k + 1 : ℕ) : ℝ) * probeH N := by push_cast; nlinarith [hhpos]
            rw [min_eq_left h1, min_eq_left h2]; linarith
          · push Not at h1
            rw [min_eq_right h1.le]
            have : min s (((k + 1 : ℕ) : ℝ) * probeH N) ≤ ((k + 1 : ℕ) : ℝ) * probeH N := min_le_right _ _
            push_cast at this ⊢; linarith
        have haM : a_k M = s := by
          dsimp [a_k]; apply min_eq_left
          have h := Nat.le_ceil (s / probeH N)
          have h1 := mul_le_mul_of_nonneg_right h hhpos.le
          rwa [div_mul_cancel₀ _ (ne_of_gt hhpos)] at h1
        have hI_cover : ∀ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i),
            P.I_int i j (Icc (0 : ℝ) s) ≤ ∑ k ∈ Finset.range M, P.I_int i j (Icc (a_k k) (a_k (k + 1))) := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_filter.mp hj).2.2
          have hint : IntegrableOn (fun t => (P.r i j t ^ 2)⁻¹) (Icc (0 : ℝ) s) volume :=
            integrableOn_inv_bulkR_Icc hP hji.symm hs0 le_rfl
          have hsub_u : ∀ k : ℕ, P.I_int i j (Icc (0 : ℝ) (a_k k)) ≤
              ∑ m ∈ Finset.range k, P.I_int i j (Icc (a_k m) (a_k (m + 1))) := by
            intro k
            induction k with
            | zero =>
              have h0 : a_k 0 = 0 := by simp [a_k, hs0]
              rw [h0]; simp [GroupSystem.I_int]
            | succ k ih =>
              rw [Finset.sum_range_succ]
              have hsplit_I : P.I_int i j (Icc (0 : ℝ) (a_k (k + 1))) =
                  P.I_int i j (Icc (0 : ℝ) (a_k k)) + P.I_int i j (Icc (a_k k) (a_k (k + 1))) := by
                unfold GroupSystem.I_int
                rw [← mul_add]; congr 1
                rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (ha_nn (k + 1)),
                  ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (ha_nn k),
                  ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (ha_mono k)]
                have hint_s : IntervalIntegrable (fun t => (P.r i j t ^ 2)⁻¹) volume (0 : ℝ) s := by
                  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0]; exact hint
                exact (intervalIntegral.integral_add_adjacent_intervals
                  (hint_s.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact ⟨le_rfl, hs0⟩)
                    (by rw [uIcc_of_le hs0]; exact ⟨ha_nn k, ha_le_s k⟩)))
                  (hint_s.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hs0]; exact ⟨ha_nn k, ha_le_s k⟩)
                    (by rw [uIcc_of_le hs0]; exact ⟨ha_nn (k + 1), ha_le_s (k + 1)⟩)))).symm
              linarith
          simpa [haM] using hsub_u M
        have hM_le : (M : ℝ) ≤ 1 / probeH N + 1 := by
          have h1 : (M : ℝ) < s / probeH N + 1 := Nat.ceil_lt_add_one (div_nonneg hs0 hhpos.le)
          have h2 : s / probeH N ≤ 1 / probeH N := div_le_div_of_nonneg_right (hsT.trans B.hT_le_one) hhpos.le
          linarith
        calc ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i), P.I_int i j (Icc (0 : ℝ) s)
            ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i),
                ∑ k ∈ Finset.range M, P.I_int i j (Icc (a_k k) (a_k (k + 1))) := Finset.sum_le_sum hI_cover
          _ = ∑ k ∈ Finset.range M, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i),
                P.I_int i j (Icc (a_k k) (a_k (k + 1))) := Finset.sum_comm
          _ ≤ ∑ k ∈ Finset.range M, (4 * Cprobe * probeH N +
                (2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hstep_k := (bulk_step3_short_interval hP hβ hβγ hγ hCstar hA₀ hCprobe hC₁_pos.le
                hSupport hSep0 hgood htree harm hN3 hL2 hscale hsmall1 hRsmall1
                hcard_abs hstrong_abs hg0_abs hε_abs hsec1_abs hsec2_abs hs0 le_rfl hrem_global
                i A hAdmA (a_k k) (a_k (k + 1)) (ha_nn k) (ha_mono k) (ha_le_s (k + 1)) (ha_len k)).2
              have hrho_le : bulkRho N γ (a_k (k + 1)) ≤ bulkRho N γ 1 :=
                bulkRho_le_of_le hN1 ((ha_le_s (k + 1)).trans (hsT.trans B.hT_le_one))
              have hcoef_nn : 0 ≤ (2 * C_S) * probeLog N * Real.sqrt (probeH N) := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hrho_le hcoef_nn]
          _ = (M : ℝ) * (4 * Cprobe * probeH N) +
                (M : ℝ) * ((2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
          _ ≤ (1 / probeH N + 1) * (4 * Cprobe * probeH N) +
                (1 / probeH N + 1) * ((2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) := by
              have hnn1 : 0 ≤ 4 * Cprobe * probeH N := by positivity
              have hnn2 : 0 ≤ (2 * C_S) * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1 := by
                have := bulkRho_nonneg (N := N) (γ := γ) (t := 1) (by omega); positivity
              exact add_le_add (mul_le_mul_of_nonneg_right hM_le hnn1) (mul_le_mul_of_nonneg_right hM_le hnn2)
          _ ≤ 8 * Cprobe + 1 := by
              have h1 : (1 / probeH N + 1) * (4 * Cprobe * probeH N) = 4 * Cprobe * (1 + probeH N) := by
                field_simp [ne_of_gt hhpos]
              rw [h1]
              nlinarith [hh_le1, hCprobe, hI11]
      dsimp [C_I]; linarith
    -- (d) Total variation bound + `BoundedVariationOn`.
    obtain ⟨hbv, htv⟩ := bulk_totalVariation_le_sum_I_int hP i
    refine ⟨hbv, ?_⟩
    unfold bulkTrueBoundsLHS
    dsimp [C]
    linarith [hsup_xv, hmax_inv, hsum_I, htv]
  exact ⟨hcomp, hTestGroups, hrem_global, hTrue⟩

/-- **Proposition `p:bulk`** (Section 1.4, *A comparison on prefixes of the exact system*). -/
alias proposition_bulk := proposition_bulk_proof

end Section1
end CoulombR3
