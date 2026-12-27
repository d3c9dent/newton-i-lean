import CoulombR3.Section3.PinsCoverage
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2500000


theorem selection_windows {K : ℕ} {δ α ε d : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (hp : 0 < α) (he : 0 < ε) (he' : ε < α/10) (k : ℕ)
    (hd1 : 0 < d) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    α*(r:ℝ) < 1 →
    (∀ j < r, α < rankThreshold K δ j - rankThreshold K δ (j+1)) →
    ∀ᶠ B : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧ selectionCut29 ε ≤ c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
    ∀ᶠ N : ℝ in atTop,
    ∀ (hn : 3 ≤ N) (T₀ : ℝ), 0 < T₀ →
    ∀ {U : Type} [Fintype U] {G : SimpleGraph U}
    (F : Finset (Sym2 U)), (F : Set (Sym2 U)) ⊆ G.edgeSet →
    ∀ (ζ : ℝ) (μ : Sym2 U → Measure ℝ) [∀ e, IsFiniteMeasure (μ e)]
      (E : Sym2 U → Set ℝ),
    (∀ e ∈ G.edgeSet, ∀ t ∉ E e, t ≤ T₀) → (∀ e, MeasurableSet (E e)) →
    (∀ e ∈ G.edgeSet, 0 < (μ e).real univ) →
    (∀ e ∈ G.edgeSet, (μ e).real (E e) ≤ N^(-d) * (μ e).real univ) →
    let κ := bins U T₀ hn
    let M := N^ζ
    let w := fun e => if e ∈ G.edgeSet then (μ e).real univ else 1
    let wl := fun e l => if e ∈ G.edgeSet then (μ e).real {t | κ e t = l}
      else if κ e 0 = l then (1:ℝ) else 0
    let W := weightP (G:=G) M c B (Real.log N) w wl
    (∀ j ≤ r, rankSum F W j ≤ N ^ rankThreshold K δ j) →
    ∀ (A : G.Subgraph) (a s : ℕ → ℝ),
    ((∃ i ≤ r, A = ⊥ ∧ rankSum F W i = N ^ rankThreshold K δ i ∧
      a = plain29 i ∧ s = fun _ => N^(-4/(K:ℝ))) ∨
      (A.Connected ∧ A.edgeSet.ncard ≤ k ∧ seedRank29 F A ≤ r ∧
       N^(-2:ℝ) ≤ capFactor M w A * ∏ e ∈ (Set.toFinite A.edgeSet).toFinset, w e ∧
       a = tilt29 N α (seedRank29 F A) ∧ s = fun _ => N^(-4*α))) →
    let n := ⌊300*c*Real.log N⌋₊
    let T := cutoff29 N α ε (rankThreshold K δ)
    let Good : ConnStampedSubgraph G (Fin (blockCount N)) → Prop := fun H =>
      A ≤ H.1.sub ∧ stampedRank F H.1 < g ∧ graphSizeD c B (Real.log N) H.1 ≤ 100 ∧
      (∀ j ≤ r - stampedRank F H.1, extensionWeight F W n H j ≤ T (stampedRank F H.1) j) ∧
      (∀ e ∈ cyclicEdgesOutside A H, s (stampedRank F H.1) ≤ w e)
    Coverage μ E T₀ hn B (selectionZ F A r a W) M w F a (fun X => Good X ∧ 0 < W X) := by
  intro g r ar gaps
  filter_upwards [proposition_2_9_selection_paper hk hd hu hp he he' k hd1 ar gaps,
    eventually_gt_atTop (0:ℝ)] with B choice hb
  obtain ⟨c₀,p,floor,q⟩ := choice
  refine ⟨min c₀ 1,lt_min p zero_lt_one,le_min floor (selectionCut29_one ε),?_⟩
  intro c hc h
  obtain ⟨x,y⟩ := lt_min_iff.mp h
  filter_upwards [q c hc x,(tendsto_rpow_atTop hd1).eventually
    (eventually_ge_atTop 120)] with N sel big
  intro hn T₀ ht U _ G F f ζ μ _ E limit me pos rare κ M w wl W sums A a s alt n T Good
  have np : 0 < N := by linarith
  have an (j) : 0 ≤ a j := by
    rcases alt with ⟨i,_,_,_,rfl,_⟩|⟨_,_,_,_,rfl,_⟩
    · unfold plain29; split <;> norm_num
    unfold tilt29; positivity
  have z (e) (he : e ∈ G.edgeSet) : 120*(μ e).real (E e) ≤ (μ e).real univ := by
    apply (mul_le_mul_of_nonneg_left (rare e he) (by norm_num : (0:ℝ) ≤ 120)).trans
    rw [Real.rpow_neg np.le,← mul_assoc]
    exact mul_le_of_le_one_left measureReal_nonneg
      ((mul_inv_le_iff₀ (by positivity : 0 < N^d)).mpr (by simpa using big))
  refine coverage ht hn hb hc y.le F A r a an w me pos z limit Good
    (fun X hx => hx.2.2.1) ?_
  refine (sel F f ζ μ κ E (bins_meas ht hn) me pos rare sums A a s alt).trans_eq ?_
  apply Finset.sum_congr rfl
  intro X _
  split <;> rfl

end
end CoulombR3.Section3.Pins
