import NewtonI.Start.Small
import NewtonI.Start.StarKernel

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

lemma tiny_bound {ν : ℝ} (hn : 1 < N) (hv : ν ≤ 1/100) (ha : 0 < A)
    (l : A*Real.log N ≤ N^(1/20:ℝ))
    (hr : 0 < r) (hu : 0 ≤ u) (h : FreePin.q N r u ≤ N^(-1/3+ν)) :
    level N (1/10) ≤ (A * r^2 * FreePin.q N r u ^ 2)⁻¹ := by
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  have rp := scale_small hn hv h hr hu
  have qp := (Real.rpow_pos_of_pos np _).trans_le (floor_scale hn.le hr hu)
  rw [← one_div,le_div_iff₀ (by positivity)]
  calc
    _ = (A*Real.log N) * N^(1+1/10:ℝ) * r^2 * FreePin.q N r u ^ 2 := by
      rw [level,Real.rpow_add np,Real.rpow_one]; ring
    _ ≤ N^(1/20:ℝ) * N^(1+1/10:ℝ) * (N^(-1/3+ν))^2 * (N^(-1/3+ν))^2 := by gcongr
    _ ≤ 1 := by
      rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_add np,←Real.rpow_add np]
      apply Real.rpow_le_one_of_one_le_of_nonpos hn.le
      push_cast; linarith

lemma star_heavy {ν : ℝ} (hn : 1 < N) (hv : ν ≤ 1/100) (ha : 0 < A)
    (l : A*Real.log N ≤ N^(1/20:ℝ)) (r : Regular F x) :
    ∀ e ∈ special N ν x, N^(1/10:ℝ) ≤ W F N A x e := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨a,d⟩ := Finset.mem_filter.mp he
    have ne : i ≠ j := (show (⊤ : SimpleGraph V).Adj i j from SimpleGraph.mem_edgeFinset.mp a).ne
    have t : 0 < ‖(x i).1 - (x j).1‖ := norm_sub_pos_iff.mpr (r.2.ne ne)
    rw [W,pairs_eq,weight_iff hn,energy,indicator_of_mem (difference (r.1 i) (r.1 j))]
    exact tiny_bound hn hv ha l t (norm_nonneg _) d

lemma star_bump (hn : 1 < N) (hv : ν ≤ 1/100) (he : e ∈ special N ν x) :
    bump (N^(-1/3+ν)) t x e = t := by
  induction e using Sym2.ind with
  | _ i j =>
    have lt : N^(-1/3+ν) < (1:ℝ) := Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)
    have q := (Finset.mem_filter.mp he).2
    change min 1 (‖(x i-x j).1‖ + ‖(x i-x j).2‖ +
      (Real.sqrt (N*‖(x i-x j).1‖))⁻¹) ≤ N^(-1/3+ν) at q
    have k := (min_le_iff.mp q).resolve_left lt.not_ge
    rw [bump,pairs_eq,surplus,indicator_of_mem]
    simp only [Descent.box,Set.mem_prod,Metric.mem_closedBall,dist_zero_right]
    have h := inv_nonneg.mpr (Real.sqrt_nonneg (N*‖(x i-x j).1‖))
    constructor <;> linarith [norm_nonneg (x i-x j).1,norm_nonneg (x i-x j).2]

lemma tiny_fee (F : NewtonBackground) (hn : 1 < N)
    (hs : F.Cf * Pair.ballC^2 * Real.log N ≤ N^(ξ/2-6*κ)) :
    allowance F (N^(-1/3+κ)) (N^(1-ξ/2)) ≤ 1 / (N*Real.log N) := by
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (F.Cf * Pair.ballC^2 * Real.log N) * (N^(1-ξ/2) * (N^(-1/3+κ))^6 * N) := by
      unfold allowance
      ring
    _ ≤ N^(ξ/2-6*κ) * (N^(1-ξ/2) * (N^(-1/3+κ))^6 * N) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 1 := by
      rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←mul_assoc,←Real.rpow_add np]
      push_cast
      rw [show ξ/2-6*κ+(1-ξ/2+(-1/3+κ)*6) = -1 by ring,Real.rpow_neg_one,
        inv_mul_cancel₀ np.ne']

end
end NewtonI.Start

