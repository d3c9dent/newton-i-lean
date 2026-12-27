import NewtonI.Rates.Gronwall
import CoulombR3.Section3.StartTheorem

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Rates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open CoulombR3.Section4.Rates (edgeConst)
open CoulombR3.Section3.Start (eventual_log_cost)

/-- Summing over labels here only spends the maximum incident weight once. -/
lemma sum_budget (P : Trial A) {r : Trial.Ranks} (ctrl : P.rankControl r c B) (hc : 0 < c)
    (M : ℝ) :
    (∑ i, (M * budget P i)^2) ≤
     2*M^2 * (P.N * allowance A.n P.q.γ P.q.C₁ A.T ^ 2 +
       (P.q.K:ℝ)^2*A.b^200*(Real.log P.N/P.N)*(edgeConst c * P.N^(1+r.δ))) := by
  let F := (P.q.K:ℝ)^2*A.b^200*(Real.log P.N/P.N)
  let u := allowance A.n P.q.γ P.q.C₁ A.T
  have hl : 0 < Real.log P.N := P.log_pos
  have hp := P.nn
  have hf : 0 ≤ F := by unfold F; positivity
  have one (i : Fin A.n) : (M * budget P i)^2 ≤ 2*M^2*(u^2+F*P.topW i) := by
    let v := (P.q.K:ℝ)*charge P.N A.b (P.topW i)
    have eq : v^2 = F*P.topW i := by
      have w := P.Wp i
      unfold v F Prefix.charge
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      ring
    change (M*(u+v))^2 ≤ _
    rw [← eq,mul_pow,mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (u-v)]) (sq_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => one i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (edge_cost ctrl hc) hf)) (by positivity)

lemma elementary {a b c L : ℝ} (hp : 0 < N) (pa : 0 ≤ a) (pl : 0 ≤ L)
    (small : L ≤ N^(-(1/2:ℝ)+2*γ))
    (h : 2*a ≤ N^(ε-4*γ))
    (g : 2*a*b*c * Real.log N ≤ N^(ε-(200*κ+δ))) :
    a * (N * L^2 + b * (N^κ)^200 * (Real.log N / N) * (c * N ^ (1+δ))) ≤ N ^ ε := by
  have v : N * L^2 ≤ N^(4*γ) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pl small 2) hp.le).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le,mul_comm,← Real.rpow_add_one hp.ne']
    norm_num
    ring_nf
  have w : b * (N^κ)^200 * (Real.log N / N) * (c * N ^ (1+δ)) =
      b*c*Real.log N * N^(200*κ+δ) := by
    rw [← Real.rpow_mul_natCast hp.le,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
    push_cast
    rw [mul_comm κ]
    field_simp
  rw [w]
  have x := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (4*γ))
  have y := mul_le_mul_of_nonneg_right g (Real.rpow_nonneg hp.le (200*κ+δ))
  rw [← Real.rpow_add hp,sub_add_cancel] at x y
  linarith only [x,y,mul_le_mul_of_nonneg_left v pa]

lemma exponents (bg : Physical.Background) (h₀ : 0 < err) :
    4*gamma bg err < err ∧ 200*kappa bg err + dRank bg err < err := by
  have e := eps_err bg h₀
  have q := four_gamma bg h₀
  have k := kappa_beta bg h₀
  have d := dTree_eps bg h₀
  unfold beta at k
  unfold dRank
  constructor <;> linarith only [e,q,k,d,h₀]


end
end NewtonI.Rates

