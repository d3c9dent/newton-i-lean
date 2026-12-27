import CoulombR3.Section2.RoughShortGroups
import CoulombR3.Section2.RoughActualHit

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators Sym2

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

set_option maxHeartbeats 1200000 in
/-- A near-witness path pin gives a small separation of its endpoints in
the original, uncut pin array. Both orbits may use forces depending on
the whole array. -/
theorem rough_short_actual_edge_gap {a b : ℝ} (g : RoughVertexForces V a b)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) (p : V → RoughPin) (α : V → PhasePoint)
    {v : V} (hv : 0 < U.dist root v) (t : Icc a b)
    (hs : (p v).1 ∈ Icc a b) {W : ℝ} (hW : 0 ≤ W)
    (speed : let F := roughArrayForest U hU root g h0 ∅ p
      ∀ w ∈ ({v,treeParent U hU root v hv} : Set V), ∀ s ∈ Icc a b,
        ‖(F.vertexAt B h0 (g.integrable w) α w s).2‖ ≤ W) :
    let F := roughArrayForest U hU root g h0 ∅ p
    let w := treeParent U hU root v hv
    ‖(F.vertexAt B h0 (g.integrable v) α v t).1 -
      (F.vertexAt B h0 (g.integrable w) α w t).1‖ ≤
      2 * W * |(p v).1 - t| + ‖(p v).2.1‖ := by
  let F := roughArrayForest U hU root g h0 ∅ p
  let w := treeParent U hU root v hv
  let s : Icc a b := ⟨(p v).1,hs⟩
  let Z (q : V) (r : Icc a b) := (F.vertexAt B h0 (g.integrable q) α q r).1
  have hmove (q : V) (hq : q ∈ ({v,w} : Set V)) :
      ‖Z q t - Z q s‖ ≤ W * |(s : ℝ) - t| := by
    rw [abs_sub_comm]
    exact B.position_speed h0 (g.integrable q) _ (speed q hq) t s
  have hs₀ : Z v s - Z w s = (p v).2.1 := by
    have h := roughArrayForest_child_at_raw U hU root g B h0 p α hv hs hs
      (p v).2.1 (p v).2.2 rfl
    change F.vertexAt B h0 (g.integrable v) α v s =
      (B.flow hs (g.integrable v)).atPhase
        (F.vertexAt B h0 (g.integrable w) α w s + ((p v).2.1,(p v).2.2)) s at h
    rw [(B.flow hs (g.integrable v)).initial hs] at h
    unfold Z
    rw [h]
    change (Z w s + (p v).2.1) - Z w s = _
    abel
  change ‖Z v t - Z w t‖ ≤ _
  have he : Z v t - Z w t = (Z v t - Z v s) + (Z v s - Z w s) - (Z w t - Z w s) := by abel
  rw [he]
  calc
    _ ≤ ‖(Z v t - Z v s) + (Z v s - Z w s)‖ + ‖Z w t - Z w s‖ := norm_sub_le _ _
    _ ≤ (‖Z v t - Z v s‖ + ‖Z v s - Z w s‖) + ‖Z w t - Z w s‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ _ := by
      rw [hs₀]
      have h₁ := hmove v (by simp)
      have h₂ := hmove w (by simp)
      change _ ≤ 2 * W * |(s : ℝ) - t| + _
      linarith



set_option maxHeartbeats 1500000 in
/-- The original short-path hit, speed, offset, and hard separation
conditions give a last-active route on one of the two real branches. -/
theorem rough_short_actual_route {a b : ℝ} (g : RoughVertexForces V a b)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) (p : V → RoughPin) (α : V → PhasePoint)
    (n : Fin 2 → ℕ) (path : (k : Fin 2) → Fin (n k+1) → V)
    (hStart : path 0 0 = path 1 0)
    (hDepth : ∀ k (i : Fin (n k)), 0 < U.dist root (path k i.succ))
    (hParent : ∀ k (i : Fin (n k)), treeParent U hU root (path k i.succ) (hDepth k i) =
      path k i.castSucc)
    (hard : (Σ k, Fin (n k)) → Prop)
    {δ η W C : ℝ} (hδ : 0 < δ) (hδ3 : 2*δ^3 < δ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hsize : C*((2*W*δ^3+η)+η)+η < δ*(δ-δ^3))
    (hcard : 2 ≤ Fintype.card (Σ k, Fin (n k)))
    (hHard : ∀ i j, hard i → hard j → i = j)
    (hTime : ∀ k (i : Fin (n k)), (p (path k i.succ)).1 ∈ Icc a b)
    (hSep : ∀ i j : Σ k, Fin (n k), i ≠ j →
      δ ≤ |(p (path i.1 i.2.succ)).1 - (p (path j.1 j.2.succ)).1|)
    (hOffset : ∀ k (i : Fin (n k)), ‖(p (path k i.succ)).2.1‖ ≤ η)
    (t : Icc a b)
    (speed : let F := roughArrayForest U hU root g h0 ∅ p
      ∀ k i s, s ∈ Icc a b → ‖(F.vertexAt B h0 (g.integrable (path k i)) α (path k i) s).2‖ ≤ W)
    (hHit : let F := roughArrayForest U hU root g h0 ∅ p
      let l := path 0 (Fin.last (n 0))
      let r := path 1 (Fin.last (n 1))
      ‖(F.vertexAt B h0 (g.integrable l) α l t).1 -
        (F.vertexAt B h0 (g.integrable r) α r t).1‖ ≤ η)
    (hGap : let F := roughArrayForest U hU root g h0 ∅ p
      ∀ k (i : Fin (n k)), hard ⟨k,i⟩ →
        δ * |(p (path k i.succ)).1 - t| ≤
        C * ‖(F.vertexAt B h0 (g.integrable (path k i.succ)) α (path k i.succ) t).1 -
             (F.vertexAt B h0 (g.integrable (path k i.castSucc)) α (path k i.castSucc) t).1‖ + η) :
    ∃ (k : Fin 2) (i : Fin (n k)) (stop : ℝ) (route : Fin 4),
      let τ := fun j : Fin (n k) => (p (path k j.succ)).1
      δ^3 < |τ i - t| ∧ RoughShortStop τ δ t i stop ∧
        RoughShortRoute τ (fun j => hard ⟨k,j⟩) i stop route := by
  let F := roughArrayForest U hU root g h0 ∅ p
  let τ (k : Fin 2) (i : Fin (n k)) := (p (path k i.succ)).1
  let Z (k : Fin 2) (i : Fin (n k+1)) :=
    (F.vertexAt B h0 (g.integrable (path k i)) α (path k i) t).1
  have hStart' : Z 0 0 = Z 1 0 := by simp only [Z,hStart]
  have hNear (k : Fin 2) (i : Fin (n k)) (hi : |τ k i-t| ≤ δ^3) :
      ‖Z k i.succ - Z k i.castSucc‖ ≤ 2*W*δ^3+η := by
    have hspeed w (hw : w ∈ ({path k i.succ,treeParent U hU root (path k i.succ) (hDepth k i)} : Set V))
        (s : ℝ) (hs : s ∈ Icc a b) :
        ‖(F.vertexAt B h0 (g.integrable w) α w s).2‖ ≤ W := by
      rw [hParent k i] at hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact speed k i.succ s hs
      · rw [Set.mem_singleton_iff.mp hw]
        exact speed k i.castSucc s hs
    have h := rough_short_actual_edge_gap g B h0 p α (hDepth k i) t (hTime k i) hW hspeed
    dsimp only at h
    rw [hParent k i] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) (hOffset k i))
  obtain ⟨k,i,hi,hcase⟩ := rough_short_active_cover n τ hard Z hδ hδ3 hC hsize hcard
    hSep hHard hStart' hHit hNear hGap
  obtain ⟨stop,hstop⟩ := rough_short_stop_of_last hi
  obtain ⟨route,hroute⟩ := rough_short_route_of_active (τ := τ k) (b := stop)
    (fun i j hi hj => (Sigma.mk.inj_iff.mp (hHard ⟨k,i⟩ ⟨k,j⟩ hi hj)).2.eq) hcase
  exact ⟨k,i,stop,route,hi.1,hstop,hroute⟩


set_option maxHeartbeats 2000000 in
/-- Cover the original short-cycle integral by the bad-pin set and
the actual last-active terminal/successor branches. The measurable
branch envelopes may discard other restrictions from the integrand. -/
theorem rough_short_actual_volume {a b : ℝ}
    (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (B : RoughSpatialField) (g : (V → RoughPin) → RoughVertexForces V a b)
    (h0 : 0 ∈ Icc a b) (α : V → PhasePoint)
    (n : Fin 2 → ℕ) (path : (k : Fin 2) → Fin (n k+1) → V)
    (hStart : path 0 0 = path 1 0)
    (hDepth : ∀ k (i : Fin (n k)), 0 < U.dist root (path k i.succ))
    (hParent : ∀ k (i : Fin (n k)), treeParent U hU root (path k i.succ) (hDepth k i) =
      path k i.castSucc)
    (hard : (Σ k, Fin (n k)) → Prop)
    {δ η W C : ℝ} (hδ : 0 < δ) (hδ3 : 2*δ^3 < δ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hsize : C*((2*W*δ^3+η)+η)+η < δ*(δ-δ^3))
    (hcard : 2 ≤ Fintype.card (Σ k, Fin (n k)))
    (hHard : ∀ i j, hard i → hard j → i = j)
    (E bad : Set (V → RoughPin)) (Bbad : ℝ≥0∞) (hBad : Measure.pi ν bad ≤ Bbad)
    {T : ℝ} (hTb : T ≤ b)
    (test : (Σ k, Fin (n k)) → Fin 4 → Set (V → RoughPin))
    (hm : ∀ i r, MeasurableSet (test i r))
    (charge : (Σ k, Fin (n k)) → Fin 4 → V) (cost : (Σ k, Fin (n k)) → Fin 4 → ℝ≥0∞)
    (hf : ∀ i r base, ν (charge i r) {pin | Function.update base (charge i r) pin ∈ test i r} ≤ cost i r) :
    let τ (p : V → RoughPin) (k : Fin 2) (i : Fin (n k)) := (p (path k i.succ)).1
    let X (p : V → RoughPin) (v : V) (t : ℝ) :=
      (roughArrayForest U hU root (g p) h0 ∅ p).vertexAt B h0 ((g p).integrable v) α v t
    let hit (p : V → RoughPin) (t : ℝ) :=
      t ∈ Icc 0 T ∧
      ‖(X p (path 0 (Fin.last (n 0))) t).1 - (X p (path 1 (Fin.last (n 1))) t).1‖ ≤ η ∧
      ∀ k (i : Fin (n k)), hard ⟨k,i⟩ →
        δ * |τ p k i - t| ≤ C * ‖(X p (path k i.succ) t).1 - (X p (path k i.castSucc) t).1‖ + η
    (∀ p ∈ E, p ∉ bad →
      (∀ k (i : Fin (n k)), τ p k i ∈ Icc a b ∧ ‖(p (path k i.succ)).2.1‖ ≤ η) ∧
      (∀ i j : Σ k, Fin (n k), i ≠ j → δ ≤ |τ p i.1 i.2 - τ p j.1 j.2|) ∧
      (∀ k i s, s ∈ Icc a b → ‖(X p (path k i) s).2‖ ≤ W) ∧
      ∃ t, hit p t) →
    (∀ p ∈ E, p ∉ bad → ∀ t k (i : Fin (n k)) stop route, hit p t →
      δ^3 < |τ p k i-t| → RoughShortStop (τ p k) δ t i stop →
      RoughShortRoute (τ p k) (fun j => hard ⟨k,j⟩) i stop route → p ∈ test ⟨k,i⟩ route) →
    Measure.pi ν E ≤ Bbad + ∑ i, ∑ r,
      cost i r * ∏ v ∈ Finset.univ.erase (charge i r), ν v univ := by
  intro τ X hit hSupport hTest
  have cover : E ⊆ bad ∪ ⋃ i, ⋃ r, test i r := by
    intro p hp
    by_cases hbad : p ∈ bad
    · exact Or.inl hbad
    · obtain ⟨hTime,hSep,hSpeed,t,ht⟩ := hSupport p hp hbad
      obtain ⟨k,i,stop,r,hd,hs,hr⟩ := rough_short_actual_route (g p) B h0 p α n path
        hStart hDepth hParent hard hδ hδ3 hW hC hsize hcard hHard
        (fun k i => (hTime k i).1) hSep (fun k i => (hTime k i).2)
        ⟨t,h0.1.trans ht.1.1,ht.1.2.trans hTb⟩ hSpeed ht.2.1 ht.2.2
      exact Or.inr (mem_iUnion.mpr ⟨⟨k,i⟩,mem_iUnion.mpr ⟨r,hTest p hp hbad t k i stop r ht hd hs hr⟩⟩)
  refine (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add hBad ?_))
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  exact roughPi_update_fiber ν (charge i r) (cost i r) (hm i r) (hf i r)

set_option maxHeartbeats 1400000 in
/-- Integrate packed short paths in the original pin product. Earlier
blocks can change their incident hard forces, provided a vertex force
depends only on its stated local pin coordinates. -/
theorem rough_short_actual_packed_bound {a b : ℝ} {k : ℕ}
    {J : Fin k → Type*} [∀ i, Fintype (J i)]
    (index : (Σ i, J i) ≃ V) (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (B : RoughSpatialField) (g : (V → RoughPin) → RoughVertexForces V a b)
    (h0 : 0 ∈ Icc a b) (α : V → PhasePoint)
    (path : Fin k → Finset V) (incident : V → Finset V)
    (hForce : ∀ p q w, (∀ u ∈ incident w, p u = q u) → (g p).force w = (g q).force w)
    (horder : ∀ i j, j < i → ∀ x : J j, ∀ v ∈ path i,
      ∀ w ∈ (treePath U hU root v).support, index ⟨j,x⟩ ≠ w ∧ index ⟨j,x⟩ ∉ incident w)
    (test : Fin k → Set (V → RoughPin)) (hm : ∀ i, MeasurableSet (test i))
    (hTest : ∀ i p q,
      (∀ v ∈ path i, p v = q v ∧ ∀ t : ℝ,
        (roughArrayForest U hU root (g p) h0 ∅ p).vertexAt B h0 ((g p).integrable v) α v t =
        (roughArrayForest U hU root (g q) h0 ∅ q).vertexAt B h0 ((g q).integrable v) α v t) →
      (p ∈ test i ↔ q ∈ test i))
    (cost : Fin k → ℝ≥0∞)
    (hf : ∀ (i : Fin k) (p : V → RoughPin),
      (Measure.pi fun j : J i => ν (index ⟨i,j⟩))
        {z | (fun v => if h : (index.symm v).1 = i then
          z (h ▸ (index.symm v).2) else p v) ∈ test i} ≤ cost i) :
    Measure.pi ν (⋂ i, test i) ≤ ∏ i, cost i := by
  refine rough_short_packed_product_bound index ν test hm cost ?_ hf
  intro i p q hsame
  apply hTest i p q
  intro v hv
  have hPin (w : V) (hw : w ∈ (treePath U hU root v).support) : p w = q w := by
    obtain ⟨⟨j,x⟩,rfl⟩ := index.surjective w
    by_cases hj : i ≤ j
    · exact hsame j hj x
    · exact ((horder i j (lt_of_not_ge hj) x v hv _ hw).1 rfl).elim
  have hF (w : V) (hw : w ∈ (treePath U hU root v).support) : (g p).force w = (g q).force w := by
    apply hForce p q w
    intro u hu
    obtain ⟨⟨j,x⟩,rfl⟩ := index.surjective u
    by_cases hj : i ≤ j
    · exact hsame j hj x
    · exact ((horder i j (lt_of_not_ge hj) x v hv w hw).2 hu).elim
  have hv' := (treePath U hU root v).end_mem_support
  refine ⟨hPin v hv',fun t => ?_⟩
  unfold RoughRootedForest.vertexAt
  rw [roughArrayForest_ancestor_forces U hU root (g p) (g q) B h0 ∅ p q α v hPin hF]
  have hFlow {f f' : ℝ → R3} (h : f = f') (hf : IntegrableOn f (Icc a b))
      (hf' : IntegrableOn f' (Icc a b)) (z : PhasePoint) :
      (B.flow h0 hf).atPhase z t = (B.flow h0 hf').atPhase z t := by subst f'; rfl
  exact hFlow (hF v hv') _ _ _

end CoulombR3.Section2
