import CoulombR3.Section4.RatesHierarchy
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

lemma choose_early (M₀ : ℕ) (tp : 0 < τ) :
    ∃ r₀ r, Early r M₀ r₀ τ := by
  obtain ⟨K,r₀,q⟩ := ranks M₀
  obtain ⟨lam,w⟩ := weights (coarseRank q.hk (1/20))
  have cube : 0 < lam / 1000000 / 100 := by positivity [w.pos]
  obtain ⟨δ',dp,du,ds,dt⟩ := (positive.and
    ((below (by norm_num : (0:ℝ) < 1/10)).and ((below cube).and (below tp)))).exists
  let δ := δ'/2
  have pd : 0 < δ := half_pos dp
  have lt : δ < δ' := half_lt_self dp
  let g := coarseRank q.hk δ
  let R := lastRank q.hk δ
  have wl : WeightBudget g lam := w.restrict (rank_cap q.hk δ)
  obtain ⟨α,f,gaps,ar⟩ := ((fineBudget g w.pos).and ((rank_gaps q.hk pd (lt.trans du)).and
    (linear (zero_lt_one' ℝ) R))).exists
  obtain ⟨ν,vp,vs,va⟩ := (positive.and
    ((below cube).and (below (show 0 < α/100 by positivity [f.pos])))).exists
  let p : LocalTestParams := ⟨lam,100*lam,δ',ν,w.pos,w.first,le_rfl,w.scaled,dp,ds,vp,vs⟩
  have z : 10*lam < 1/100 := by
    have e := w.first
    norm_num at e
    linarith
  let r : Coordinates.Range := {
    K := K, δ := δ, δ' := δ', α := α, ζ := 10*lam
    β := 1/80, γ := 1/40, C := 1, c := 1, p := p
    hk := q.hk, hd := pd, hd' := lt, hu := du, ha := f.pos, hz := le_rfl, hu' := z
    hβ := by norm_num, hβγ := by norm_num, hγ := by norm_num
    hC := zero_lt_one, hc := zero_lt_one, hα := va
    ar := by change α*(R:ℝ) < 1; rwa [mul_comm] }
  obtain ⟨plain,seed,slow⟩ := three_costs wl f p rfl
  exact ⟨r₀,r,q,le_rfl,lt.trans dt,w.slim,wl.narrow,gaps,f.reach,
    f.tiny.trans_eq p.a_eq.symm,f.vis,plain,seed,slow⟩

lemma fine_slack (r : Coordinates.Range) (i j : ℕ) :
    4 * r.lo i j ≤ r.hi i j := by
  have a : 0 < r.ν i := Pins.Powers.levels_pos r.ha r.p.hnu_pos _ _
  have bp : 0 < r.hi i j := Pins.Powers.wide_pos r.ha a _ _
  have f := Pins.Powers.fine_bounds r.ha a r.g j
  have z : r.lo i j * (Sync.size r.g (r.hi i j) : ℝ) < 1/100 :=
    f.2.2.2.trans_le (min_le_right ..)
  have m : 1 ≤ (Sync.size r.g (r.hi i j):ℝ)*r.hi i j :=
    le_trans (show (1:ℝ) ≤ 10^4*((r.g:ℝ)+1)^2 from by
      nlinarith [Nat.cast_nonneg (α:=ℝ) r.g])
      ((div_le_iff₀ bp).mp (by unfold Sync.size; exact Nat.le_ceil _))
  have e : 0 < r.lo i j := f.1
  have l := mul_le_mul_of_nonneg_left m e.le
  nlinarith [mul_lt_mul_of_pos_right z bp]

def Listed (r : Coordinates.Range) (b₀ : ℝ) (k : ℕ) :=
  0 < b₀ ∧ ∀ i ≤ r.g, ∀ j < r.J,
    0 < r.lo i j ∧ r.lo i j < r.α ∧ b₀ ≤ r.hi i j ∧ 0 < r.hi i j ∧
    r.hi i j < r.p.lam/10 ∧ Sync.size r.g (r.hi i j) ≤ k ∧
    r.lo i j * (Sync.size r.g (r.hi i j):ℝ) < min r.α (1/100)

lemma listed (r : Coordinates.Range) : ∃ b₀ k, Listed r b₀ k := by
  obtain ⟨b₀,bp,k,t⟩ := Pins.Powers.tests r.g r.ha r.p
  refine ⟨b₀,k,bp,?_⟩
  intro i u j v
  obtain ⟨a,b,c,d,e,f,_,h⟩ := t i u j v
  exact ⟨a,b,c,d,e,f,h⟩

lemma Listed.test (q : Listed r b₀ k) : r.Tests b₀ k := by
  refine ⟨q.1,?_⟩
  intro i u j v
  obtain ⟨a,b,c,d,e,f,_⟩ := q.2 i u j (by unfold Range.J Pins.Powers.count;omega)
  exact ⟨a,b,c,d,e,f⟩

lemma Listed.indices (q : Listed r b₀ k) (t : 26*θ ≤ b₀) :
    ∀ i ≤ r.g, ∀ j < r.J, Indices r b₀ θ k i j := by
  intro i u j v
  obtain ⟨a,b,c,d,e,f,h⟩ := q.2 i u j v
  exact ⟨u,v,a,b,c,d,e,f,h,by linarith [fine_slack r i j]⟩

end
end CoulombR3.Section4.Rates
