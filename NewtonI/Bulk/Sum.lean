import NewtonI.Bulk.Split

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Bulk
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D G L h ρ : ℝ}

open Physical.Trial
def band (n : ℕ) (r : ℝ) := r * probeLog n * Real.sqrt (probeH n)
def costTrue (K : ℕ) (H M G C : ℝ) :=
  Real.sqrt (64*distCost K H M) * (Real.sqrt ((C+1)*rowCost G)+rowCost G)
lemma costTrue_nn (K : ℕ) (H M G C : ℝ) : 0 ≤ costTrue K H M G C :=
  mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (rowCost_pos _).le)

lemma sum_le {m X B S c : ℝ} (_hX : 0 < X) (hl : 1 ≤ L) (hc : 0 ≤ c)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hG : 0 ≤ G) (hC : 0 ≤ C) (_hm : 0 ≤ m)
    (hu : 0 ≤ U) (h₁ : m ≤ (C+1)*S^2) (h₂ : B ≤ G*L)
    (hb : L*U ≤ S) :
    c * Real.sqrt (L/X) * (Real.sqrt (m*B) + B*U) ≤
      c * (Real.sqrt ((C+1)*G)+G) * (S*L / Real.sqrt X) := by
  have hL := zero_lt_one.trans_le hl
  have ht : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hl
  have he : Real.sqrt (m*B) ≤ Real.sqrt ((C+1)*G)*S*Real.sqrt L := by
    apply (Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ hB (by positivity))).trans_eq
    rw [show (C+1)*S^2*(G*L) = (C+1)*G*S^2*L by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq hS]
  have hh : B*U ≤ G*S*Real.sqrt L := by
    apply (mul_le_mul_of_nonneg_right h₂ hu).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb hG).trans (le_mul_of_one_le_right (by positivity) ht)
  apply (mul_le_mul_of_nonneg_left (add_le_add he hh)
    (mul_nonneg hc (Real.sqrt_nonneg _))).trans_eq
  rw [Real.sqrt_div hL.le,← add_mul,← add_mul]
  calc
    _ = c * (Real.sqrt ((C+1)*G)+G) * (S*(Real.sqrt L)^2 / Real.sqrt X) := by ring
    _ = _ := by rw [Real.sq_sqrt hL.le]

lemma span_band (hn : 0 < (n:ℝ)) (r : ℝ) :
    span n r * probeLog n / Real.sqrt n = band n r := by
  rw [band,span]
  field_simp

lemma single_le {r m : ℝ} (hn : 0 < (n:ℝ)) (hl : 0 ≤ probeLog n)
    (hh : 0 ≤ probeH n) (hu : probeH n ≤ Real.sqrt (probeH n)) (hr : 0 < r)
    (hd : 0 ≤ D) (hc : 0 ≤ C) (hm : m ≤ (C+1)*span n r^2) :
    m*((n:ℝ)⁻¹ * (D*probeLog n/r)) ≤ (C+1)*D*band n r := by
  rw [span_sq n hh] at hm
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (n:ℝ)⁻¹ * (D*probeLog n/r))).trans
  rw [show (C+1)*(n*r^2*probeH n)*((n:ℝ)⁻¹*(D*probeLog n/r)) =
    (C+1)*D*(r*probeLog n*probeH n) by field_simp]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)


end
end NewtonI.Bulk
