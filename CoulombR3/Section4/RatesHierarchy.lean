import CoulombR3.Section4.RatesRanks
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

variable {G : ℕ} {p : LocalTestParams}

/-- Bounds independent of all fine group, selection and probe constants. -/
structure Early (r : Coordinates.Range) (M₀ r₀ : ℕ) (τ : ℝ) : Prop where
  ranks : Ranks M₀ r.K r₀
  delta : r.δ' ≤ r.p.deltaStar
  rate : r.δ < τ
  slim : r.p.lamStar < mu₁/10^6
  narrow : 10^6*((r.g:ℝ)+1)^2*r.ζ < mu₁
  gaps : Gaps r
  reach : r.α < 1/10^7*((r.g:ℝ)+1)^(-4:ℤ)
  tiny : 10^8*((r.g:ℝ)+1)^4*r.α < r.p.a
  vis : 4*r.α ≤ alpha0
  plain : (r.g:ℝ)*(r.ζ+24*r.p.lam+13*r.p.nu) < roughD0/100
  seed : (r.α+r.ζ+48*r.p.lam)*r.g ≤ roughD0/2
  slow : 13*r.p.nu*r.g ≤ roughD0/2

structure WeightBudget (G : ℕ) (lam : ℝ) : Prop where
  pos : 0 < lam
  first : lam < 10^(-8:ℤ)
  scaled : 100*lam < 10^(-5:ℤ)
  slim : 100*lam < mu₁/10^6
  narrow : 10^6*((G:ℝ)+1)^2*(10*lam) < mu₁
  cost : (G:ℝ)*(100*lam) < roughD0/100

lemma weights (G : ℕ) : ∃ lam, WeightBudget G lam := by
  have e : ∀ᶠ lam : ℝ in 𝓝[>] 0, WeightBudget G lam := by
    filter_upwards [positive,below (by norm_num : (0:ℝ)<10^(-8:ℤ)),
      linear (by norm_num : (0:ℝ)<10^(-5:ℤ)) 100,
      linear (by positivity [mu₁_pos] : (0:ℝ)< mu₁/10^6) 100,
      linear mu₁_pos (10^6*((G:ℝ)+1)^2*10),
      linear (by positivity [rough_pos] : (0:ℝ)<roughD0/100) ((G:ℝ)*100)]
      with l a b c d h j
    exact ⟨a,b,c,d,by rwa [←mul_assoc],by rwa [←mul_assoc]⟩
  exact e.exists

lemma WeightBudget.restrict (w : WeightBudget G lam) (p : g ≤ G) :
    WeightBudget g lam := by
  have h : (g:ℝ) ≤ G := by exact_mod_cast p
  refine ⟨w.pos,w.first,w.scaled,w.slim,?_,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add_left h 1) 2) (by positivity)) (by positivity [w.pos])) w.narrow
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity [w.pos])) w.cost

structure FineBudget (g : ℕ) (lam α : ℝ) : Prop where
  pos : 0 < α
  small : α < lam
  reach : α < 1/10^7*((g:ℝ)+1)^(-4:ℤ)
  tiny : 10^8*((g:ℝ)+1)^4*α < lam/1000000
  vis : 4*α ≤ alpha0

lemma fineBudget (g : ℕ) (lp : 0 < lam) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, FineBudget g lam α := by
  filter_upwards [positive,below lp,
    below (by positivity : (0:ℝ) < 1/10^7*((g:ℝ)+1)^(-4:ℤ)),
    linear (by positivity : (0:ℝ) < lam/1000000) (10^8*((g:ℝ)+1)^4),
    linear alpha0_pos 4] with x a b c d e
  exact ⟨a,b,c,d,e.le⟩

lemma three_costs (w : WeightBudget g lam) (f : FineBudget g lam α)
    (p : LocalTestParams) (e : p.lam = lam) :
    (g:ℝ)*(10*lam+24*p.lam+13*p.nu) < roughD0/100 ∧
    (α+10*lam+48*p.lam)*g ≤ roughD0/2 ∧ 13*p.nu*g ≤ roughD0/2 := by
  have h := p.hnu_lt
  rw [e] at h ⊢
  have t : 0 ≤ (g:ℝ) := by positivity
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ t) w.cost,?_,?_⟩
  · linarith [w.pos]
  · rw [mul_comm];exact (mul_le_mul_of_nonneg_left (by linarith [f.small,w.pos] :
      α+10*lam+48*lam ≤ 100*lam) t).trans (by linarith [w.cost,rough_pos])
  · rw [mul_comm];exact (mul_le_mul_of_nonneg_left (by linarith [w.pos] :
      13*p.nu ≤ 100*lam) t).trans (by linarith [w.cost,rough_pos])

end
end CoulombR3.Section4.Rates
