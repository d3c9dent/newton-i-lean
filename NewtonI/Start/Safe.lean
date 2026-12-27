import NewtonI.Start.StarBound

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

structure Safe (F : NewtonBackground) (n k : ℕ) (A b σ δ κ ξ : ℝ)
    (x : Fin n → Pt) : Prop where
  big : 1 < (n:ℝ)
  a : 0 < A
  b₀ : 0 < b
  b₁ : b ≤ 1/10
  small : κ ≤ 1/100
  d : δ ≤ 1/10
  log : A * Real.log n ≤ (n:ℝ)^(1/20:ℝ)
  regular : Regular F x
  good : Good F n A b σ x
  base : x ∉ largeSum F n k A δ
  star : x ∉ starEvent F n k A ((n:ℝ)^(-1/3+κ)) ((n:ℝ)^(1-ξ/2)) (ξ/2)

def startFee (F : NewtonBackground) (k : ℕ) (A b σ δ ξ N : ℝ) :=
  ENNReal.ofReal (eventFee F N A b σ) + (ENNReal.ofReal (graphFee k * N^(-δ)) +
    ENNReal.ofReal (graphFee k * N^(-(ξ/2))))

variable {x₀ : Fin n → Pt}
lemma Safe.ranks (s : Safe F n k A b σ δ κ ξ x₀)
    (G : SimpleGraph (Fin n)) (m : ℕ) (c B ζ ν : ℝ) (K g : ℕ)
    (hz : ζ ≤ 1/100) (hv : ν ≤ 1/100) (hk : 200 ≤ K) (h : g ≤ k) :
    Z G m ((n:ℝ)^ζ) c B (Real.log n) (W F n A x₀) (special n ν x₀) g <
      (n:ℝ)^rankThreshold K δ g := by
  apply lt_of_not_ge
  intro hit
  exact s.base ((rank_large hk s.d s.big.le G m (W_nn s.big.le s.a F x₀) (special n ν x₀) h hit).trans
    (rank_envelope G m k c B s.big.le hz s.good s.a _ (special_heavy s.big hv s.a s.log s.regular)))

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

theorem failure_bound (F : NewtonBackground) (k : ℕ) (ha : 0 < A) (hb : 0 < b)
    (h₁ : b ≤ 1/10) (hs : 0 ≤ σ) (hs' : σ ≤ 1/10) (hd : δ ≤ 1/10)
    (hk : κ ≤ 1/100) (gap : 6*κ < ξ/2) :
    ∀ᶠ n : ℕ in atTop, iid F (Fin n) {x | ¬ Safe F n k A b σ δ κ ξ x} ≤
      startFee F k A b σ δ ξ n := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ), h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (2*labelRate k * boostFee F A)),
    h.eventually (eventually_ge_atTop (2*labelRate k * (boostFee F A+1))),
    eventual_log_cost (F.Cf*Pair.ballC^2) (sub_pos.mpr gap),
    eventual_log_cost A (by norm_num : (0:ℝ) < 1/20)] with n hn hl budget bud t a
  have np : 1 < (n:ℝ) := by exact_mod_cast hn
  have g := good_prob F np hl ha hb.le (by linarith) hs hs'
  have m := markov F (δ:=δ) np hl ha k budget
  have p := star_markov (δ:=ξ/2) F np hl ha (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) k bud (tiny_fee F np t)
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    (add_le_add g ((measure_union_le _ _).trans (add_le_add m p))))
  filter_upwards [regular_ae F (Fin n)] with x reg
  intro fail
  exact or_iff_not_imp_left.mpr fun v => or_iff_not_imp_left.mpr fun f =>
    Classical.byContradiction fun r => fail
      ⟨np,ha,hb,h₁,hk,hd,a,reg,not_not.mp v,f,r⟩

theorem fee_limit (F : NewtonBackground) (k : ℕ) (A : ℝ) (hb : 0 < b)
    (hs : σ ≤ 1/10) (hd : 0 < δ) (hx : 0 < ξ) :
    Tendsto (fun N : ℝ => startFee F k A b σ δ ξ N) atTop (𝓝 0) := by
  have r (y : ℝ) (hy : 0 < y) :
      Tendsto (fun N : ℝ => ENNReal.ofReal (graphFee k * N^(-y))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_rpow_neg_atTop hy).const_mul (graphFee k))
  simpa [Function.comp_def,startFee] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (event_limit F A hb hs)).add
      ((r δ hd).add (r (ξ/2) (half_pos hx)))

end
end NewtonI.Start

