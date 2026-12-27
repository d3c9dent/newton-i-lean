import CoulombR3.Section4.RatesStopped
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size

structure Ranks (M₀ K r₀ : ℕ) : Prop where
  cap : 200 ≤ K
  star : 40 ≤ roughD0*r₀
  threshold : 10^4*(largeRank r₀ M₀:ℝ)/roughD0 < (K:ℝ)
  visible : 4/(K:ℝ) < alpha0

lemma ranks (M₀ : ℕ) : ∃ K r₀, Ranks M₀ K r₀ := by
  obtain ⟨r₀,u⟩ := exists_nat_gt (40 / roughD0)
  obtain ⟨K,w⟩ := exists_nat_gt (max 200 (max (10^4*(largeRank r₀ M₀:ℝ)/roughD0) (4/alpha0)))
  obtain ⟨a,b⟩ := max_lt_iff.mp w
  have kp : 0 < (K:ℝ) := by linarith
  obtain ⟨s,t⟩ := max_lt_iff.mp b
  exact ⟨K,r₀,by exact_mod_cast a.le,by linarith [(div_lt_iff₀ rough_pos).mp u],s,
    (div_lt_iff₀ kp).mpr (by linarith [(div_lt_iff₀ alpha0_pos).mp t])⟩

lemma Ranks.hk (q : Ranks M₀ K r₀) : 10 ≤ K := (by decide : 10 ≤ 200).trans q.cap

def coarseRank (hk : 10 ≤ K) (δ : ℝ) := firstRank (K:=K) (by omega) δ (-30)
def lastRank (hk : 10 ≤ K) (δ : ℝ) := firstRank (K:=K) (by omega) δ (-64)

/-- Beyond K the threshold does not contain δ. The rank used to choose
λ therefore also works for every subsequent choice of the Markov exponent. -/
lemma rank_cap (hk : 10 ≤ K) (δ : ℝ) :
    coarseRank hk δ ≤ coarseRank hk (1/20) := by
  let G := coarseRank hk (1/20)
  have a : K < G := (rank_range29 hk (by norm_num : (0:ℝ) < 1/20) (by norm_num)).1
  have b : rankThreshold K (1/20) G ≤ -30 := (first_spec _ _ _).1
  have d : rankThreshold K δ G ≤ -30 := by
    rw [rankThreshold_eq_top K (by omega) δ G a.le,← rankThreshold_eq_top K
      (by omega) (1/20) G a.le]
    exact b
  exact le_of_not_gt fun h => (not_lt_of_ge d)
    ((first_spec (K:=K) (by omega) δ (-30)).2 G h)

lemma positive : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin

lemma below {x : ℝ} (h : 0 < x) : ∀ᶠ u : ℝ in 𝓝[>] 0, u < x :=
  mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)

lemma linear {x : ℝ} (h : 0 < x) (c : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, c*u < x := by
  have a : Tendsto (fun u : ℝ => c*u) (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using u.const_mul c
  exact a.eventually (gt_mem_nhds h)

lemma rank_gaps (hk : 10 ≤ K) (dp : 0 < δ) (du : δ < 1/10) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ j < lastRank hk δ,
      x < rankThreshold K δ j - rankThreshold K δ (j+1) := by
  simp_rw [←Finset.mem_range]
  exact (Finset.eventually_all _).mpr fun j _ => below (rank_step29 hk dp du j).1

end
end CoulombR3.Section4.Rates
