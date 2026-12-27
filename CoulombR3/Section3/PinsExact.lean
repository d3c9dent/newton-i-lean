import CoulombR3.Section3.PinsCosts
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



variable {U : Type} [Fintype U] {G : SimpleGraph U}

def Mode (K k r : ℕ) (N δ α M : ℝ) (F : Finset (Sym2 U)) (w : Sym2 U → ℝ)
    (W : ConnStampedSubgraph G (Fin (blockCount N)) → ℝ)
    (A : G.Subgraph) (a s : ℕ → ℝ) :=
    ((∃ i ≤ r, A = ⊥ ∧ rankSum F W i = N ^ rankThreshold K δ i ∧
      a = plain29 i ∧ s = fun _ => N^(-4/(K:ℝ))) ∨
      (A.Connected ∧ A.edgeSet.ncard ≤ k ∧ seedRank29 F A ≤ r ∧
       N^(-2:ℝ) ≤ capFactor M w A * ∏ e ∈ (Set.toFinite A.edgeSet).toFinset, w e ∧
       a = tilt29 N α (seedRank29 F A) ∧ s = fun _ => N^(-4*α)))

def Witness (K g r : ℕ) (N δ α ε c B : ℝ) (F : Finset (Sym2 U)) (w : Sym2 U → ℝ)
    (W : ConnStampedSubgraph G (Fin (blockCount N)) → ℝ) (A : G.Subgraph)
    (s : ℕ → ℝ) (H : ConnStampedSubgraph G (Fin (blockCount N))) :=
    let n := ⌊300*c*Real.log N⌋₊
    let T := cutoff29 N α ε (rankThreshold K δ)
    A ≤ H.1.sub ∧ stampedRank F H.1 < g ∧ graphSizeD c B (Real.log N) H.1 ≤ 100 ∧
      (∀ j ≤ r - stampedRank F H.1, extensionWeight F W n H j ≤ T (stampedRank F H.1) j) ∧
      (∀ e ∈ cyclicEdgesOutside A H, s (stampedRank F H.1) ≤ w e) ∧ 0 < W H

theorem selection_exact {K : ℕ} {δ α ε d : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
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
    ∀ (w : Sym2 U → ℝ) (wl : Sym2 U → Fin (blockCount N) → ℝ),
    (∀ e ∈ G.edgeSet, (μ e).real univ = w e) →
    (∀ e ∈ G.edgeSet, ∀ j, (μ e).real {t | κ e t = j} = wl e j) →
    let W := weightP (G:=G) M c B (Real.log N) w wl
    (∀ j ≤ r, rankSum F W j ≤ N ^ rankThreshold K δ j) →
    ∀ (A : G.Subgraph) (a s : ℕ → ℝ),
    Mode K k r N δ α M F w W A a s →
    Coverage μ E T₀ hn B (selectionZ F A r a W) M w F a
      (Witness K g r N δ α ε c B F w W A s) := by
  intro g r ar gaps
  filter_upwards [selection_windows hk hd hu hp he he' k hd1 ar gaps] with B pick
  obtain ⟨c₀,p,floor,q⟩ := pick
  refine ⟨c₀,p,floor,?_⟩
  intro c hc h
  filter_upwards [q c hc h] with N sel
  intro hn T ht U _ G F sub ζ μ _ E lim me pos rare κ M w wl eq bins W sums A a s alt
  let v := fun e => if e ∈ G.edgeSet then (μ e).real univ else 1
  let vl := binMass G μ κ
  have hm : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  have same (e) (h : e ∈ G.edgeSet) : v e = w e := by simp [v,h,eq e h]
  have sm (e) (h : e ∈ G.edgeSet) (l) : vl e l = wl e l := by simp [vl,binMass,h,bins e h]
  have vp (e) (h : e ∈ G.edgeSet) : 0 ≤ v e := by simp [v,h]
  have cap (H : G.Subgraph) := cap_same hm H (fun e he => vp e (H.edgeSet_subset he))
    (fun e he => same e (H.edgeSet_subset he))
  have pro (H : G.Subgraph) :
      (∏ e ∈ (Set.toFinite H.edgeSet).toFinset, v e) =
        ∏ e ∈ (Set.toFinite H.edgeSet).toFinset, w e :=
    Finset.prod_congr rfl (fun e he => same e (H.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he)))
  have cost : weightP (G:=G) M c B (Real.log N) v vl = W :=
    costs_same hm _ _ _ vp same sm
  have raw := sel hn T ht F sub ζ μ E lim me pos rare
  dsimp only at raw
  erw [cost] at raw
  have mode : Mode K k r N δ α M F v W A a s := by
    unfold Mode; rw [cap,pro]
    exact alt
  have out := raw sums A a s mode
  let ok := Witness K g r N δ α ε c B F w W A s
  have ww : (fun X : ConnStampedSubgraph G (Fin (blockCount N)) =>
      (A ≤ X.1.sub ∧ stampedRank F X.1 < g ∧ graphSizeD c B (Real.log N) X.1 ≤ 100 ∧
        (∀ j ≤ r - stampedRank F X.1, extensionWeight F W ⌊300*c*Real.log N⌋₊ X j ≤
          cutoff29 N α ε (rankThreshold K δ) (stampedRank F X.1) j) ∧
        (∀ e ∈ cyclicEdgesOutside A X, s (stampedRank F X.1) ≤ v e)) ∧ 0 < W X) = ok := by
    funext X
    have ce : (∀ e ∈ cyclicEdgesOutside A X, s (stampedRank F X.1) ≤ v e) ↔
        (∀ e ∈ cyclicEdgesOutside A X, s (stampedRank F X.1) ≤ w e) := by
      apply forall_congr'
      intro e
      apply forall_congr'
      intro he
      rw [same e (X.1.sub.edgeSet_subset he.1)]
    simp only [ce,ok,Witness,and_assoc]
  erw [ww] at out
  intro b Q hQ
  refine (out b Q hQ).trans_eq ?_
  apply Finset.sum_congr rfl
  intro H _
  unfold retainedCost outerWeight
  erw [cap]


end
end CoulombR3.Section3.Pins
