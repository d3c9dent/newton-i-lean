import CoulombR3.Section3.PinsSelection
import CoulombR3.Section3.WordsJoin
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000

open Section2.Repeat Section2.Sync
variable {T N a A s : ℝ}

lemma bin_negative (ht : 0 < T) (hn : 3 ≤ N) {b : ℝ} (hb : 0 < b)
    (l : Fin (blockCount N)) :
    volume.real ({t | wordBin T hn t = l} ∩ Icc (-b) 0) = if l.val = 0 then b else 0 := by
  have m (t : ℝ) (ht' : t ∈ Icc (-b) 0) : wordBin T hn t = l ↔ l.val = 0 := by
    have z : ⌊t / blockLen T N⌋₊ = 0 := Nat.floor_eq_zero.mpr
      (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg ht'.2 (blockLen_pos ht hn).le) zero_lt_one)
    rw [Fin.ext_iff]
    simp [wordBin,z,eq_comm]
  split
  next h =>
    rw [inter_eq_right.mpr (fun _ ht => (m _ ht).mpr h),Real.volume_real_Icc]
    simp [hb.le]
  next h =>
    rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr
      (fun t ht u => h ((m t u).mp ht)))]
    simp

lemma bin_positive (ht : 0 < T) (hn : 3 ≤ N) (hs : s ≤ T)
    (l : Fin (blockCount N)) :
    {t | wordBin T hn t = l} ∩ Ioc 0 s =ᵐ[volume] blockTrunc T N s (l.val+1) := by
  have b := blockLen_pos ht hn
  have ne (r : ℝ) : ∀ᵐ t ∂volume, t ≠ r := by simp [ae_iff]
  filter_upwards [ne 0,ne (((l.val:ℝ)+1)*blockLen T N)] with t z x
  constructor
  · rintro ⟨h,q⟩
    exact (bin_law ht hn).2.2 s hs l ⟨Ioc_subset_Icc_self q,h⟩
  rintro ⟨⟨u,v⟩,w⟩
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at u v
  refine ⟨?_,lt_of_le_of_ne w.1 (Ne.symm z),w.2⟩
  have q : ⌊t / blockLen T N⌋₊ = l.val :=
    Nat.floor_eq_iff (div_nonneg w.1 b.le) |>.mpr
      ⟨(le_div_iff₀ b).mpr u,(div_lt_iff₀ b).mpr (lt_of_le_of_ne v x)⟩
  apply Fin.ext
  exact (congrArg (min · (blockCount N-1)) q).trans (min_eq_left (by omega))

variable {n : ℕ} {P : GroupSystem n}

lemma block_density (e : LocalEdge P) (h0 : P.t₀ = 0)
    {S : Set ℝ} (sub : S ⊆ Icc 0 P.t₁) :
    (∫ t in S, P.pulseWeightDensity e.left e.right T t) =
      (blockLen T P.N)⁻¹ * P.I_int e.left e.right S + P.W_int e.left e.right S := by
  have hr := ((P.hx_cont e.left).sub (P.hx_cont e.right)).norm
  rw [h0] at hr
  have sep := (regular e h0 le_rfl).pos
  have hi : ContinuousOn (fun t => (P.r e.left e.right t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    (hr.pow 2).inv₀ (fun t ht => pow_ne_zero _ (sep t ht).ne')
  have hw := P.continuousOn_W_integrand (i:=e.left) (j:=e.right) h0 e.property.2 sep
  have i := (hi.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set sub
  have j := (hw.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set sub
  have d : P.pulseWeightDensity e.left e.right T = fun t =>
      ((blockLen T P.N)⁻¹ * P.N⁻¹) * (P.r e.left e.right t ^ 2)⁻¹ +
        P.N⁻¹ * ((1 + |Real.log (P.qScale e.left e.right t)|) ^ 2 /
          (P.r e.left e.right t ^ 3 * P.qScale e.left e.right t)) := by
    funext t
    simp only [GroupSystem.pulseWeightDensity,div_eq_mul_inv,mul_inv]
    ring
  simp only [d]
  erw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul]
  unfold GroupSystem.I_int GroupSystem.W_int
  ring

lemma actual_bin (e : LocalEdge P) (h0 : P.t₀ = 0) (ht : 0 < T) (hs : P.t₁ ≤ T)
    (ha : 0 < a) (hA : 0 < A) (hn : 3 ≤ P.N) (l : Fin (blockCount P.N)) :
    (e.omega T a A).real {t | wordBin T hn t = l} =
      P.blockWeight e.left e.right T A (l.val+1) := by
  have m : MeasurableSet {t | wordBin T hn t = l} := (bin_law ht hn).1 (measurableSet_singleton l)
  have sep := (regular e h0 le_rfl).pos
  have den := P.pulseWeightDensity_continuousOn e.left e.right h0 e.property.2 sep T
  have nn := fun (t : ℝ) (h : t ∈ Icc 0 P.t₁) => P.pulseWeightDensity_nonneg e.left e.right h sep ht hn
  have r : 0 < P.r e.left e.right 0 := sep 0 ⟨le_rfl,h0 ▸ P.ht⟩
  have q := P.qScale_pos_of_r_pos r
  have bp : 0 < P.pulseInitialWindow e.left e.right a := lt_min ha (div_pos r q)
  have n := P.hN
  have ln := log_pos_of_three_le hn
  have small : blockTrunc T P.N P.t₁ (l.val+1) ⊆ Icc 0 P.t₁ := inter_subset_right
  rw [LocalEdge.omega,GroupSystem.pulseWeightMeasure,measureReal_def,smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← measureReal_def,
    pulseTimeMeasure_real_apply m nn den,bin_negative ht hn bp,
    setIntegral_congr_set (bin_positive ht hn hs l),block_density e h0 small,
    max_eq_left (by positivity),GroupSystem.blockWeight]
  simp only [Nat.succ_ne_zero,↓reduceIte,Nat.succ.injEq]
  by_cases z : l.val = 0
  · simp only [z,↓reduceIte,div_mul_cancel₀ _ bp.ne']
    ring
  simp only [z,↓reduceIte,mul_zero,zero_add]

end
end CoulombR3.Section3.Pins
