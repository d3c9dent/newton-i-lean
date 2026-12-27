import CoulombR3.Section2.LocalMain
import CoulombR3.Section1.BulkProof

/-! The exact primitive of the exterior force of a physical pair. -/

open Set MeasureTheory
open scoped BigOperators Classical Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Remove the primitive of the forces exterior to the designated pair,
with the mean field subtracted in the definition of the remainder. -/
noncomputable def localPairCorrection (B : VlasovBackground) {N : ℕ}
    (P : GroupSystem N) (i j : Fin N) (t : ℝ) : R3 :=
  bulkRemainderIntegral B P i {j} t - bulkRemainderIntegral B P j {i} t

/-- The one-particle corrected velocity has just the mutual interaction and
the background field in its integral equation. -/
private theorem local_corrected_velocity_sub {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω}
    {s : ℝ} {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {i j : Fin N} (hij : i ≠ j) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    let u := fun t => P.v i t - bulkRemainderIntegral B P i {j} t
    u b - u a = ∫ t in a..b, (bulkPairForce P i j t + B.E t (P.x i t)) := by
  have ht₀ := (isPhysical_facts hP).1
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) s := by
    rw [uIcc_of_le ht₀]
    exact uIcc_subset_Icc ha hb
  have hr :
      bulkRemainderIntegral B P i {j} b - bulkRemainderIntegral B P i {j} a =
        ∫ t in a..b, bulkRemainderIntegrand B P i {j} t := by
    rcases le_total a b with h | h
    · exact bulkRemainderIntegral_sub_eq hP i {j} ha.1 h hb.2
    · have hh := bulkRemainderIntegral_sub_eq hP i {j} hb.1 h ha.2
      calc
        _ = -(bulkRemainderIntegral B P i {j} a - bulkRemainderIntegral B P i {j} b) := by abel
        _ = _ := by rw [hh, intervalIntegral.integral_symm, neg_neg]
  have hPij : IntervalIntegrable (bulkPairForce P i j) volume a b := by
    have hh := intervalIntegrable_bulkPairForce_sum hP i ({j} : Finset (Fin N)) (by simp [hij])
    simpa only [Finset.sum_singleton] using hh.mono_set hsub
  have hEi : IntervalIntegrable (fun t => B.E t (P.x i t)) volume a b := by
    have h0 := (isPhysical_facts hP).2.2.1
    have h1 := (isPhysical_facts hP).2.2.2.1
    have hx : ContinuousOn (P.x i) (Icc 0 s) := by simpa only [h0, h1] using P.hx_cont i
    have hc : ContinuousOn (fun t => B.E t (P.x i t)) (Icc 0 s) :=
      B.hE_cont.comp (continuousOn_id.prodMk hx) (fun t ht => ⟨⟨ht.1, ht.2.trans hP.2.1⟩, trivial⟩)
    exact (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hRi := (intervalIntegrable_bulkRemainderIntegrand hP i {j}).mono_set hsub
  have hsplit (t : ℝ) :
      (∑ l ∈ Finset.univ.filter (fun l : Fin N => l ≠ i), bulkPairForce P i l t) =
        bulkRemainderIntegrand B P i {j} t + (bulkPairForce P i j t + B.E t (P.x i t)) := by
    have h := bulkRemainderIntegrand_eq_add_of_subset B P i
      (show (∅ : Finset (Fin N)) ⊆ {j} from Finset.empty_subset _) (by simp [hij]) t
    have h' : (∑ l ∈ Finset.univ.filter (fun l : Fin N => l ≠ i), bulkPairForce P i l t) -
        B.E t (P.x i t) = bulkRemainderIntegrand B P i {j} t + bulkPairForce P i j t := by
      simpa [bulkRemainderIntegrand] using h
    calc
      _ = ((∑ l ∈ Finset.univ.filter (fun l : Fin N => l ≠ i), bulkPairForce P i l t) -
          B.E t (P.x i t)) + B.E t (P.x i t) := by abel
      _ = _ := by rw [h']; abel
  have hv := physical_v_sub_eq hP i ha hb
  simp_rw [hsplit] at hv
  rw [intervalIntegral.integral_add hRi (hPij.add hEi)] at hv
  dsimp only
  rw [show P.v i b - bulkRemainderIntegral B P i {j} b -
      (P.v i a - bulkRemainderIntegral B P i {j} a) =
        (P.v i b - P.v i a) -
          (bulkRemainderIntegral B P i {j} b - bulkRemainderIntegral B P i {j} a) by abel,
    hv, hr]
  abel

/-- The actual relative trajectory satisfies the corrected integral equation
of isolation, with the external primitive specified explicitly. -/
theorem local_pair_corrected_equation {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω}
    {s : ℝ} {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {i j : Fin N} (hij : i ≠ j) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    let u := fun t => (P.v i t - P.v j t) - localPairCorrection B P i j t
    u b - u a = ∫ t in a..b, ((2 / P.N) • coulombK (P.x i t - P.x j t) +
      (B.E t (P.x i t) - B.E t (P.x j t))) := by
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) s := by
    rw [uIcc_of_le hP.1]
    exact uIcc_subset_Icc ha hb
  have hi := local_corrected_velocity_sub hP hij ha hb
  have hj := local_corrected_velocity_sub hP hij.symm ha hb
  have hi' (i j : Fin N) (hne : i ≠ j) :
      IntervalIntegrable (fun t => bulkPairForce P i j t + B.E t (P.x i t)) volume a b := by
    have hf := intervalIntegrable_bulkPairForce_sum hP i ({j} : Finset (Fin N)) (by simp [hne])
    have hx : ContinuousOn (P.x i) (Icc 0 s) := by
      simpa only [hP.2.2.1, hP.2.2.2.1] using P.hx_cont i
    have hc : ContinuousOn (fun t => B.E t (P.x i t)) (Icc 0 s) :=
      B.hE_cont.comp (continuousOn_id.prodMk hx) (fun t ht => ⟨⟨ht.1, ht.2.trans hP.2.1⟩, trivial⟩)
    have hE := hc.intervalIntegrable_of_Icc (μ := volume) hP.1
    simpa only [Finset.sum_singleton] using (hf.add hE).mono_set hsub
  have h := congrArg₂ (· - ·) hi hj
  rw [← intervalIntegral.integral_sub (hi' i j hij) (hi' j i hij.symm)] at h
  dsimp only [localPairCorrection]
  calc
    _ = (P.v i b - bulkRemainderIntegral B P i {j} b -
          (P.v i a - bulkRemainderIntegral B P i {j} a)) -
        (P.v j b - bulkRemainderIntegral B P j {i} b -
          (P.v j a - bulkRemainderIntegral B P j {i} a)) := by abel
    _ = ∫ t in a..b, (bulkPairForce P i j t + B.E t (P.x i t) -
        (bulkPairForce P j i t + B.E t (P.x j t))) := h
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp only [bulkPairForce]
      rw [← neg_sub (P.x i t) (P.x j t), coulombK_neg, smul_neg]
      rw [show 2 / P.N = P.N⁻¹ + P.N⁻¹ by ring, add_smul]
      abel


/-- For any retained sets containing the opposite endpoints, the exact
primitive is bounded by the exterior remainders and the integrated
impulses of every other retained neighbour. -/
theorem local_pair_correction_bound {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω}
    {s : ℝ} {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {i j : Fin N} {Aᵢ Aⱼ : Finset (Fin N)}
    (hi : i ∉ Aᵢ) (hj : j ∉ Aⱼ) (hji : j ∈ Aᵢ) (hij : i ∈ Aⱼ)
    {t : ℝ} (ht : t ∈ Icc 0 s) :
    ‖localPairCorrection B P i j t‖ ≤
      (‖bulkRemainderIntegral B P i Aᵢ t‖ + ∑ l ∈ Aᵢ.erase j, P.I_int i l (Icc 0 t)) +
      (‖bulkRemainderIntegral B P j Aⱼ t‖ + ∑ l ∈ Aⱼ.erase i, P.I_int j l (Icc 0 t)) := by
  classical
  have hbound {i j : Fin N} {A : Finset (Fin N)} (hi : i ∉ A) (hj : j ∈ A) :
      ‖bulkRemainderIntegral B P i {j} t‖ ≤ ‖bulkRemainderIntegral B P i A t‖ +
        ∑ l ∈ A.erase j, P.I_int i l (Icc 0 t) := by
    have heq := bulkRemainderIntegral_eq_add_of_subset hP i (Finset.singleton_subset_iff.mpr hj) hi ht
    have hfilter : A.filter (fun l => l ∉ ({j} : Finset (Fin N))) = A.erase j := by
      ext l
      simp [and_comm]
    rw [hfilter] at heq
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (norm_integral_bulkPairForce_sum_le hP i (A.erase j)
        (fun h => hi (Finset.mem_of_mem_erase h)) ht.1 ht.2))
  unfold localPairCorrection
  exact (norm_sub_le ..).trans (add_le_add (hbound hi hji) (hbound hj hij))

end CoulombR3.Section2
