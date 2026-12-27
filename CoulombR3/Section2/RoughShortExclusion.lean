import CoulombR3.Section2.RoughShortActualCover
import CoulombR3.Section2.RoughPinSections

open Set SimpleGraph MeasureTheory
open scoped ENNReal BigOperators

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three measurable single-pin windows used for a hard pin. -/
def roughShortHardWindows (T δ K : ℝ) : Set RoughPin :=
  {p | p.1 ∈ Icc (-δ) δ} ∪ {p | p.1 ∈ Icc (T-δ) T} ∪
  {p | p.1 ∈ Icc (-δ) T ∧ p.2.2 ∈ Metric.closedBall 0 (K*δ)}

/-- Exclude close clocks on the tested path and the hard-pin windows. -/
def roughShortExcluded (path hard : Finset V) (T δ K : ℝ) : Set (V → RoughPin) :=
  {p | ∃ i ∈ path, ∃ j ∈ path, j ≠ i ∧ |(p i).1 - (p j).1| ≤ δ} ∪
    ⋃ i : Subtype (· ∈ hard), (fun p : V → RoughPin => p i) ⁻¹' roughShortHardWindows T δ K

theorem rough_short_excluded_clocks {path hard : Finset V} {T δ K : ℝ} {p : V → RoughPin}
    (hp : p ∉ roughShortExcluded path hard T δ K) {i j : V}
    (hi : i ∈ path) (hj : j ∈ path) (hne : i ≠ j) :
    δ < |(p i).1 - (p j).1| := by
  exact lt_of_not_ge (fun h => hp (Or.inl ⟨i,hi,j,hj,hne.symm,h⟩))

theorem rough_short_excluded_hard {path hard : Finset V} {T δ K Q : ℝ} {p : V → RoughPin}
    (hp : p ∉ roughShortExcluded path hard T δ K) {i : V} (hi : i ∈ hard)
    (hK : 0 ≤ K) (ht : (p i).1 ∈ Icc (-δ) T) (hu : ‖(p i).2.2‖ ≤ K * Q) :
    (p i).1 ∈ Icc δ (T-δ) ∧ δ ≤ Q := by
  have hx (h : p i ∈ roughShortHardWindows T δ K) : False :=
    hp (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩))
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact le_of_not_ge (fun h => hx (Or.inl (Or.inl ⟨ht.1,h⟩)))
  · exact le_of_not_ge (fun h => hx (Or.inl (Or.inr ⟨h,ht.2⟩)))
  · apply le_of_not_ge
    intro h
    apply hx
    exact Or.inr ⟨ht,mem_closedBall_zero_iff.mpr (hu.trans (mul_le_mul_of_nonneg_left h hK))⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Bound the excluded set on the original product, with every
uncharged marginal contributing only its total mass. -/
theorem rough_short_excluded_product (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (path hard : Finset V) {T δ K R : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hR : 0 < R)
    (m : V → Measure R3) [∀ v, IsProbabilityMeasure (m v)] (A : V → ℝ≥0∞)
    (hν : ∀ v ∈ path ∪ hard, ν v ≤ A v • volume.prod ((m v).prod (roughPinVelocityLaw R))) :
    let C := ENNReal.ofReal (257 * unitBallVolumeR3 * R ^ 2)
    let rest (v : V) := ∏ w ∈ Finset.univ.erase v, ν w univ
    Measure.pi ν (roughShortExcluded path hard T δ K) ≤
      (∑ ij : {ij : V × V // ij.1 ∈ path ∧ ij.2 ∈ path ∧ ij.2 ≠ ij.1},
        (A ij.val.1 * ENNReal.ofReal (2*δ) * C) * rest ij.val.1) +
      ∑ i : Subtype (· ∈ hard), (A i * ENNReal.ofReal (2*δ) * C +
          A i * ENNReal.ofReal δ * C +
          A i * ENNReal.ofReal (T+δ) * ENNReal.ofReal (257 * unitBallVolumeR3 * (K*δ)^2)) * rest i := by
  intro C rest
  have htime (v : V) (hv : v ∈ path) (t : ℝ) :
      ν v {p | p.1 ∈ Icc (t-δ) (t+δ)} ≤ A v * ENNReal.ofReal (2*δ) * C := by
    simpa only [show (t+δ)-(t-δ) = 2*δ by ring] using
      roughPin_time_window (a := t-δ) (b := t+δ) hR (hν v (Finset.mem_union_left _ hv))
  refine (measure_union_le _ _).trans (add_le_add (roughPi_path_close_times ν path _ htime) ?_)
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi := hν i (Finset.mem_union_right _ i.property)
  have htMeas (l r : ℝ) : MeasurableSet {p : RoughPin | p.1 ∈ Icc l r} :=
    (measurable_fst : Measurable (Prod.fst : RoughPin → ℝ)) measurableSet_Icc
  have hvMeas : MeasurableSet {p : RoughPin | p.2.2 ∈ Metric.closedBall 0 (K*δ)} :=
    ((measurable_snd : Measurable (Prod.snd : R3 × R3 → R3)).comp
      (measurable_snd : Measurable (Prod.snd : RoughPin → R3 × R3)))
      Metric.isClosed_closedBall.measurableSet
  have hMeas : MeasurableSet (roughShortHardWindows T δ K) :=
    ((htMeas _ _).union (htMeas _ _)).union ((htMeas _ _).inter hvMeas)
  have hBound : ν i (roughShortHardWindows T δ K) ≤
      A i * ENNReal.ofReal (2*δ) * C + A i * ENNReal.ofReal δ * C +
        A i * ENNReal.ofReal (T+δ) * ENNReal.ofReal (257 * unitBallVolumeR3 * (K*δ)^2) := by
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · simpa only [show δ - -δ = 2*δ by ring] using
        roughPin_time_window (a := -δ) (b := δ) hR hi
    · simpa only [show T - (T-δ) = δ by ring] using
        roughPin_time_window (a := T-δ) (b := T) hR hi
    · simpa only [sub_neg_eq_add] using
        roughPin_velocity_window (a := -δ) (b := T) hR (mul_pos hK hδ) 0 hi
  let S := roughShortHardWindows T δ K
  have hSection (base : V → RoughPin) :
      {pin | Function.update base (i : V) pin (i : V) ∈ S} = S := by
    ext pin
    simp only [mem_setOf_eq,Function.update_self]
  have hb := roughPi_update_fiber ν (i : V)
    (A i * ENNReal.ofReal (2*δ) * C + A i * ENNReal.ofReal δ * C +
      A i * ENNReal.ofReal (T+δ) * ENNReal.ofReal (257 * unitBallVolumeR3 * (K*δ)^2))
    ((measurable_pi_apply (i : V)) hMeas) (fun base => by
      change ν i {pin | Function.update base (i : V) pin (i : V) ∈ S} ≤ _
      rw [hSection]
      exact hBound)
  exact hb


set_option maxHeartbeats 1400000 in
/-- On the original pin array surviving Part I's exclusions, a
manuscript witness with the actual hard parameter supplies one of the
short-cycle integration routes. -/
theorem rough_short_route_after_exclusion
    {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
    {a b : ℝ} (g : RoughVertexForces V a b) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (p : V → RoughPin) (α : V → PhasePoint)
    (n : Fin 2 → ℕ) (path : (k : Fin 2) → Fin (n k+1) → V)
    (hStart : path 0 0 = path 1 0)
    (hDepth : ∀ k (i : Fin (n k)), 0 < U.dist root (path k i.succ))
    (hParent : ∀ k (i : Fin (n k)), treeParent U hU root (path k i.succ) (hDepth k i) =
      path k i.castSucc)
    (hInjective : Function.Injective (fun x : Σ k, Fin (n k) => path x.1 x.2.succ))
    (pathPins hardPins : Finset V)
    (hPath : ∀ k (i : Fin (n k)), path k i.succ ∈ pathPins)
    (hard : (Σ k, Fin (n k)) → Prop)
    (hHardPin : ∀ k (i : Fin (n k)), hard ⟨k,i⟩ → path k i.succ ∈ hardPins)
    {T δ η K W C : ℝ} (hδ : 0 < δ) (hδ3 : 2*δ^3 < δ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hsize : C*((2*W*δ^3+η)+η)+η < δ*(δ-δ^3))
    (hcard : 2 ≤ Fintype.card (Σ k, Fin (n k)))
    (hHard : ∀ i j, hard i → hard j → i = j)
    (hp : p ∉ roughShortExcluded pathPins hardPins T δ K)
    (Q : RoughPin → ℝ)
    (hTime : ∀ k (i : Fin (n k)), (p (path k i.succ)).1 ∈ Icc a b)
    (hOffset : ∀ k (i : Fin (n k)), ‖(p (path k i.succ)).2.1‖ ≤ η)
    (hQ : ∀ k (i : Fin (n k)), hard ⟨k,i⟩ → (p (path k i.succ)).1 ∈ Icc (-δ) T ∧
      ‖(p (path k i.succ)).2.2‖ ≤ K * Q (p (path k i.succ)))
    (t : Icc a b) :
    let F := roughArrayForest U hU root g h0 ∅ p
    let X (v : V) (s : ℝ) := F.vertexAt B h0 (g.integrable v) α v s
    (∀ k i s, s ∈ Icc a b → ‖(X (path k i) s).2‖ ≤ W) →
    ‖(X (path 0 (Fin.last (n 0))) t).1 - (X (path 1 (Fin.last (n 1))) t).1‖ ≤ η →
    (∀ k (i : Fin (n k)), hard ⟨k,i⟩ →
        Q (p (path k i.succ)) * |(p (path k i.succ)).1 - t| ≤
        C * ‖(X (path k i.succ) t).1 - (X (path k i.castSucc) t).1‖ + η) →
    ∃ (k : Fin 2) (i : Fin (n k)) (stop : ℝ) (route : Fin 4),
      let τ := fun j : Fin (n k) => (p (path k j.succ)).1
      δ^3 < |τ i - t| ∧ RoughShortStop τ δ t i stop ∧
        RoughShortRoute τ (fun j => hard ⟨k,j⟩) i stop route := by
  intro F X hSpeed hHit hSep
  refine rough_short_actual_route g B h0 p α n path hStart hDepth hParent hard
    hδ hδ3 hW hC hsize hcard hHard hTime ?_ hOffset t hSpeed hHit ?_
  · intro i j hij
    exact (rough_short_excluded_clocks hp (hPath i.1 i.2) (hPath j.1 j.2) (hInjective.ne hij)).le
  · dsimp only
    intro k i hi
    obtain ⟨ht,hu⟩ := hQ k i hi
    have hq := (rough_short_excluded_hard hp (hHardPin k i hi) hK ht hu).2
    exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans (hSep k i hi)

end CoulombR3.Section2
