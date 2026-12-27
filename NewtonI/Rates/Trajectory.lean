import NewtonI.Rates.Average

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

lemma uniform_budget (ch : FixedChoice bg err h₀) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err h₀ → P.rankControl (ranks bg err h₀) ch.c ch.B →
        (∑ i, (multiplier A.D.B.L0 * budget P i)^2) ≤ P.N^err := by
  let q := qChoice bg err h₀
  let a := 2*(multiplier bg.L0)^2
  let b := (q.K:ℝ)^2
  have pa : 0 ≤ a := by unfold a;positivity
  obtain ⟨x,y⟩ := exponents bg h₀
  have ag : q.γ < 2*gamma bg err := by
    change gamma bg err < _
    linarith only [gamma_pos bg h₀]
  filter_upwards [allowance_limit bg.T q.cost ag,
    ((tendsto_rpow_atTop (sub_pos.mpr x)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*a),
    eventual_log_cost (2*a*b*edgeConst ch.c) (sub_pos.mpr y)] with n l j k
  intro A hn m P e ctrl
  subst n
  have v : P.N = (A.n:ℝ) := rfl
  have pl : 0 ≤ allowance A.n q.γ q.C₁ bg.T :=
    mul_nonneg (mul_nonneg (mul_pos q.cost P.log_pos).le (Real.sqrt_nonneg _))
      (mul_pos (Real.rpow_pos_of_pos P.nn _) (Real.exp_pos _)).le
  have lg : allowance A.n q.γ q.C₁ bg.T ≤ P.N^(-(1/2:ℝ)+2*gamma bg err) :=
    (le_mul_of_one_le_left pl (by norm_num : (1:ℝ) ≤ 4)).trans l
  refine (sum_budget P ctrl ch.hc (multiplier A.D.B.L0)).trans ?_
  rw [P.scale,e,m.2.1,m.2.2.2.2.2.2]
  exact elementary P.nn pa pl lg j k

lemma trajectory (ch : FixedChoice bg err h₀) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
      ∀ P : Trial A, Stop.Usable P ch C₀ C → P.P.s = A.T →
        ∀ hn : 0 < A.n, A.D.B.labelMean hn P.P.x ≤ mean A.D.B P.P.x ∧
          mean A.D.B P.P.x ≤ errorLevel err A.n := by
  filter_upwards [uniform_budget ch] with n r
  intro A hs m P v last hn
  have h := r hs m P v.choice v.rankOK
  have nn (i) : 0 ≤ A.D.B.err hn P.P.x i := norm_nonneg _
  have a (i) := strong P v.stop last i
  refine ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (nn i) (a i).1 2) P.nn.le,?_⟩
  have q := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    pow_le_pow_left₀ ((nn i).trans (a i).1) (a i).2 2)).trans h
  apply (div_le_div_of_nonneg_right q P.nn.le).trans_eq
  change P.N^err / P.N = P.N^(-1+err)
  rw [Real.rpow_add P.nn,Real.rpow_neg_one,div_eq_mul_inv,mul_comm]


end
end NewtonI.Rates
