import NewtonI.Weights.Multiplier
import NewtonI.Transfer.Profile

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

namespace Pulse
open Transfer
variable {ι : Type*} (P : Pulse) {b M : ℝ} {p : ℕ}

def physical (c D : ℝ) (edges : Finset ι) (card : edges.card ≤ 2)
    (U : {i // i ∈ edges} → Profile P.T b M p) : Extra P where
  Λ := P.multiplier b c D
  B t := ∑ i ∈ edges.attach, (U i).Ω t ^ 2
  R := 1 + P.N^D + 2*b^(2*p)
  one := (P.mult_bounds b c D).1
  c := continuousOn_finsetSum _ (fun i _ =>
    (((U i).cont.mono (Icc_subset_Icc_right P.duration)).pow 2))
  nn t _ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  bound t ht := by
    refine add_le_add (P.mult_bounds b c D).2 ?_
    rw [mul_comm 2 p,pow_mul]
    have hh := Icc_subset_Icc_right P.duration ht
    calc
      _ ≤ ∑ _ ∈ edges.attach, (b^p)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (zero_le_one.trans ((U i).lower _ hh))
          ((U i).upper _ hh) 2
      _ = (edges.card:ℝ)*(b^p)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (sq_nonneg _)

lemma physical_integral (c D : ℝ) (edges : Finset ι) (card : edges.card ≤ 2)
    (U : {i // i ∈ edges} → Profile P.T b M p) (hM : 0 ≤ M) :
    (∫ t in Icc 0 P.T, (P.physical c D edges card U).B t) ≤ 2*M := by
  change (∫ t in Icc 0 P.T, ∑ i ∈ edges.attach, (U i).Ω t ^ 2) ≤ _
  have h (i : {i // i ∈ edges}) : IntegrableOn (fun t => (U i).Ω t ^ 2) (Icc 0 P.T) := by
    exact (show ContinuousOn (fun t => (U i).Ω t ^ 2) (Icc 0 P.T) from
      (U i).cont.pow 2).integrableOn_Icc
  rw [integral_finsetSum (f:=fun i t => (U i).Ω t ^ 2) edges.attach (fun i _ => h i)]
  calc
    _ ≤ ∑ _ ∈ edges.attach, M := Finset.sum_le_sum fun i _ => (U i).square
    _ = (edges.card:ℝ)*M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) hM

lemma physical_cap (c D : ℝ) (edges : Finset ι) (card : edges.card ≤ 2)
    (U : {i // i ∈ edges} → Profile P.T b M p) (hb : 2 ≤ b) (hD : P.N^D ≤ b) :
    (P.physical c D edges card U).R ≤ b^(2*p+3) := by
  change 1+P.N^D+2*b^(2*p) ≤ _
  have hp : 1 ≤ b^(2*p) := one_le_pow₀ (by linarith)
  have he : b+3 ≤ b^3 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hb 2) (show 0 ≤ b by linarith)]
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_left he (zero_le_one.trans hp),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ b by linarith)]

lemma physical_zero (c D : ℝ) (edges : Finset ι) (card : edges.card ≤ 2)
    (U : {i // i ∈ edges} → Profile P.T b M p) (hs : P.s = 0) :
    (P.physical c D edges card U).ω.μ = P.raw.μ := by
  have hw : P.raw.pos ≤ P.N^(0.06:ℝ) := by
    have h (f : ℝ → ℝ) : (∫ x in (0:ℝ)..P.s, f x) = 0 := by rw [hs,intervalIntegral.integral_same]
    rw [Density.pos,h]
    exact Real.rpow_nonneg P.nn.le _
  have he : (P.physical c D edges card U).ω.init = P.raw.init := by
    change P.multiplier b c D * P.raw.init = _
    rw [P.mult_low hw,one_mul]
  unfold Density.μ pulseTimeMeasure
  rw [he,show Ioc 0 P.s = ∅ by rw [hs,Ioc_self],Measure.restrict_empty]
  simp

end Pulse

end
end NewtonI.Weights
