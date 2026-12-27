import CoulombR3.Section2.FanCatalogProbability

/-! The uniform expectation of paths at the deterministic endpoint entries. -/

open Set MeasureTheory
open scoped BigOperators Classical

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem fan_scale_powers {N : ℝ} (hN : 1 ≤ N) :
    0 < fanScale N ∧ fanScale N ≤ 1 ∧ fanInner N ≤ Real.sqrt (fanScale N) ∧
      N⁻¹ ≤ Real.sqrt (fanScale N) ∧ Real.sqrt (fanScale N) ≤ N ^ (-(1 / 50 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have heq : Real.sqrt (fanScale N) = N ^ ((-(1 / 2 : ℝ) + 3 * gamma0) * (1 / 2)) := by
    rw [fanScale, Real.sqrt_eq_rpow, Real.rpow_mul hN0.le]
  refine ⟨Real.rpow_pos_of_pos hN0 _, fanScale_le_one hN, ?_, ?_, ?_⟩
  · rw [fanInner, heq]
    apply Real.rpow_le_rpow_of_exponent_le hN
    norm_num [gamma0]
  · rw [← Real.rpow_neg_one, heq]
    apply Real.rpow_le_rpow_of_exponent_le hN
    norm_num [gamma0]
  · rw [heq]
    apply Real.rpow_le_rpow_of_exponent_le hN
    norm_num [gamma0]

/-- Absorb the dyadic scale count and the gain in the all-large class
together, uniformly over every admitted word length. -/
theorem eventually_fan_catalog_scale_budget :
    ∃ N₀ A : ℝ, 3 ≤ N₀ ∧ 1 ≤ A ∧ ∀ N ≥ N₀, ∀ d : ℕ, d ≤ 300 →
      ((⌊Real.logb 2 (1 / Real.sqrt (fanScale N))⌋₊ : ℕ) + 2 : ℝ) ^ d *
        (fanScale N * N ^ (1 / 3 : ℝ)) ≤ A * N ^ (-(1 / 50 : ℝ)) := by
  obtain ⟨N₀, _, hlog⟩ := eventually_log_le_fanInner_power
  let L := 2 + (Real.log 2)⁻¹
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 1 ≤ L := by dsimp [L]; linarith [inv_pos.mpr hlog2]
  refine ⟨max 3 N₀, L ^ (300 : ℕ), le_max_left .., one_le_pow₀ hL, ?_⟩
  intro N hN d hd
  have hN1 : 1 ≤ N := by linarith [(le_max_left 3 N₀).trans hN]
  have hN0 : 0 < N := by linarith
  obtain ⟨hb, hb1, _, hbs, _⟩ := fan_scale_powers hN1
  have hS := Real.sqrt_pos.mpr hb
  have hS1 : Real.sqrt (fanScale N) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb1
  have hratio : 1 / Real.sqrt (fanScale N) ≤ N := by
    simpa only [one_div, inv_inv] using inv_anti₀ (inv_pos.mpr hN0) hbs
  have hlogratio : Real.logb 2 (1 / Real.sqrt (fanScale N)) ≤ Real.log N / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hratio) hlog2.le
  have hlognonneg : 0 ≤ Real.logb 2 (1 / Real.sqrt (fanScale N)) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg ((one_le_div hS).mpr hS1)) hlog2.le
  have hNpow : 1 ≤ N ^ gamma0 := Real.one_le_rpow hN1 gamma0_pos.le
  have hcount :
      ((⌊Real.logb 2 (1 / Real.sqrt (fanScale N))⌋₊ : ℕ) + 2 : ℝ) ≤ L * N ^ gamma0 := by
    have hfloor := (Nat.floor_le hlognonneg).trans hlogratio
    have hlog' := div_le_div_of_nonneg_right (hlog N ((le_max_right ..).trans hN)) hlog2.le
    dsimp [L]
    rw [add_mul, ← div_eq_inv_mul]
    push_cast
    linarith
  calc
    _ ≤ (L * N ^ gamma0) ^ d * (fanScale N * N ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcount d) (by positivity)
    _ = L ^ d * N ^ (gamma0 * (d : ℝ) + (-(1 / 2 : ℝ) + 3 * gamma0) + 1 / 3) := by
      rw [mul_pow, fanScale, ← Real.rpow_natCast (N ^ gamma0), ← Real.rpow_mul hN0.le,
        mul_assoc (L ^ d), ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      congr 1
      ring
    _ ≤ L ^ (300 : ℕ) * N ^ (-(1 / 50 : ℝ)) := by
      apply mul_le_mul (pow_le_pow_right₀ hL hd) _ (by positivity) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hd' : (d : ℝ) ≤ 300 := by exact_mod_cast hd
      norm_num [gamma0]
      linarith

/-- The expectation input for the Borel bootstrap follows from the
endpoint-directory conditions and the characteristic product law. -/
theorem fan_catalog_hpath (B : ExtendedBackground) (kmax : ℕ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B.toVlasovBackground N Ω)
        (e : FanEndpointPair), e.size ≤ kmax → e.time ∈ Icc 0 B.T →
        IsNetGroup B.E B.L0 B.C0 B.Emax (fanInner N) N e.time e.group.cls e.group →
      (∑ a : FanCandidate N, S.P.real
        ((fun ω (l : a.walk.sampleLabels) => S.Z l.1 ω) ⁻¹'
          (if e.valid a then a.walk.hitTest B.toVlasovBackground e.time (fanScale N)
            e.leftPhase e.rightPhase else ∅))) ≤ (N : ℝ) ^ (-(1 / 80 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hword⟩ := fan_catalog_word_probability B kmax
  obtain ⟨N₁, A, _, hA, hscale⟩ := eventually_fan_catalog_scale_budget
  let C := C₁ + C₂ * A
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N₂, _, hsum⟩ := fan_ordered_expectation_bound C hC
  refine ⟨max 3 (max ⌈N₁⌉₊ ⌈N₂⌉₊), le_max_left .., ?_⟩
  intro N hN Ω _ S e hsize hs he
  have hN3 : 3 ≤ N := (le_max_left ..).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₁ : N₁ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast
    (show ⌈N₁⌉₊ ≤ N from (le_max_left ..).trans ((le_max_right ..).trans hN)))
  have h₂ : N₂ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast
    (show ⌈N₂⌉₊ ≤ N from (le_max_right ..).trans ((le_max_right ..).trans hN)))
  have ht := he.2.1
  have hl : ContinuousOn e.leftPhase (Icc 0 e.time) := by
    exact ((e.group.hx_cont e.left).prodMk (e.group.hv_cont e.left)).mono
      (by rw [e.group.ht₀, ht])
  have hr : ContinuousOn e.rightPhase (Icc 0 e.time) := by
    exact ((e.group.hx_cont e.right).prodMk (e.group.hv_cont e.right)).mono
      (by rw [e.group.ht₀, ht])
  refine hsum N h₂ S hs.1 hs.2 hl hr e.valid fun a ha => ?_
  obtain ⟨hb, hb1, hb₀, _, hroot⟩ := fan_scale_powers hN1
  have hw := hword hN3 S e hsize hs he a.walk ha hb hb1 hb₀
  refine hw.trans ?_
  have hl := hscale N h₁ a.walk.nEdge a.walk.hn.2
  have hsum' : C₁ * Real.sqrt (fanScale N) +
      C₂ * ((⌊Real.logb 2 (1 / Real.sqrt (fanScale N))⌋₊ : ℕ) + 2 : ℝ) ^ a.walk.nEdge *
        (fanScale N * (N : ℝ) ^ (1 / 3 : ℝ)) ≤ C * (N : ℝ) ^ (-(1 / 50 : ℝ)) := by
    rw [mul_assoc C₂]
    exact (add_le_add (mul_le_mul_of_nonneg_left hroot hC₁)
      (mul_le_mul_of_nonneg_left hl hC₂)).trans_eq (by dsimp [C]; ring)
  have hbextra : 0 ≤ fanScale N * (N : ℝ) ^ (6 / 50 : ℝ) := by positivity
  calc
    _ ≤ fanScale N ^ (2 * (a.walk.nEdge - 1)) * (C * (N : ℝ) ^ (-(1 / 50 : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = C * fanScale N ^ (2 * (a.walk.nEdge - 1)) * (N : ℝ) ^ (-(1 / 50 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbextra) (by positivity)

end CoulombR3.Section2
