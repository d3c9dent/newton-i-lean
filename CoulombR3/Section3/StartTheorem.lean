import CoulombR3.Section3.StartOutcome
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Start
open Section1 Section2 SimpleGraph Counting
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : ExtendedBackground}


variable {b σ ζ T d : ℝ} {P : GroupSystem n} {p : LocalTestParams}

lemma eventual_log_cost (A : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, A * Real.log n ≤ (n:ℝ)^a := by
  have h := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have q := (h.const_mul A).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [mul_zero] at q
  filter_upwards [q.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop (0:ℕ)] with n hn hp
  change A * (Real.log n / (n:ℝ)^a) < 1 at hn
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
  exact hn.le

lemma failure_bound (F : ExtendedBackground) (p : LocalTestParams) {δ : ℝ}
    (ha : 0 < A) (hb : 0 < b) (hd : δ ≤ 1/10) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, iid F (Fin n) {x | ¬ Outcome F p A b δ k x} ≤
      ENNReal.ofReal (eventFee F n A (barrier p b) p.sigma) +
      ENNReal.ofReal (graphFee k * (n:ℝ)^(-δ)) := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ), h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (2*labelRate k * boostFee F A)),
    eventual_log_cost A (div_pos p.sigma_pos (by norm_num : (0:ℝ) < 4)),
    eventual_log_cost A (by norm_num : (0:ℝ) < 1/20)] with n hn hl budget l a
  have np : 1 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨b₀,b₁,t⟩ := barrier_range p hb
  have g := good_prob F np hl ha b₀.le b₁ p.sigma_pos.le t
  have m := markov F (δ:=δ) np hl ha k budget
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add g m))
  filter_upwards [regular_ae F (Fin n)] with x reg
  intro fail
  by_cases hg : Good F n A (barrier p b) p.sigma x
  · exact Or.inr (Classical.byContradiction fun low => fail (outcome np ha hd l a reg hg low))
  · exact Or.inl hg

/-- §3.10 p:start for the iid law. Outer measure is used so even the universal
    quantifiers over test intervals, graph parameters and trajectories are literal. -/
theorem proposition_3_12_start (F : ExtendedBackground) (p : LocalTestParams) {δ : ℝ}
    (ha : 0 < A) (hb : 0 < b) (hδ : 0 < δ) (hd : δ ≤ 1/10) (k : ℕ) :
    Tendsto (fun n : ℕ => iid F (Fin n) {x | ¬ Outcome F p A b δ k x}) atTop (𝓝 0) := by
  obtain ⟨b₀,_,t⟩ := barrier_range p hb
  have u := (event_limit F A b₀ t).comp tendsto_natCast_atTop_atTop
  have v := ((tendsto_rpow_neg_atTop hδ).const_mul (graphFee k)).comp
    tendsto_natCast_atTop_atTop
  rw [mul_zero] at v
  have z := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp u).add
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp v)
  rw [ENNReal.ofReal_zero,zero_add] at z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall fun _ => bot_le) (failure_bound F p ha hb hd k)

end
end CoulombR3.Section3.Start
