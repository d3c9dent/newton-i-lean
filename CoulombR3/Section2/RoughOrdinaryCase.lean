import CoulombR3.Section2.RoughCase
open Set SimpleGraph MeasureTheory Function
open scoped ENNReal Interval
namespace CoulombR3.Section2
open CoulombR3.Section1

noncomputable def roughOrdinaryPrice (A : ℝ≥0∞) (T a W η D : ℝ) :=
  A * ENNReal.ofReal (T+a) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(14/15))^2 * (η/D)) +
  A * ENNReal.ofReal (T+a) *
      ENNReal.ofReal (8 * (257 * unitBallVolumeR3) * ((2+2*W)/(1/3))^2 * (η/D))

variable {V : Type*} [Fintype V] [DecidableEq V]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {B : RoughSpatialField} {a T : ℝ} (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (h0 : 0 ∈ Icc (-a) T) (α : V → PhasePoint)

set_option maxHeartbeats 1400000 in
theorem rough_ordinary_case (H : RoughShortField B a T)
    {v w z : V} (hv : 0 < U.dist root v)
    (ho : v ∉ (treePath U hU root z).support)
    (hfix : ∀ p x, g (update p v x) = g p)
    {D η W R : ℝ} (hη : 0 < η) (hD : η ≤ D) (hW : 0 ≤ W)
    (hR : 0 < R) {E : Set (V → RoughPin)} (he : MeasurableSet E)
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (μ : Measure R3) [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (hd : ν v ≤ A • (((volume : Measure ℝ).restrict (Icc (-a) T)).prod
      (μ.prod (roughPinVelocityLaw R))))
    (free : V → Prop) [DecidablePred free] (fv : free v)
    (fixed : {i // ¬ free i} → RoughPin) :
    let X := roughOrbit U hU root B g h0 α
    let G := Real.exp (max 1 B.lip * (T - (-a)))
    let gap := fun p t => ‖(X p w t).1 - (X p z t).1‖
    (∀ p ∈ E, ∀ t ∈ Icc (-a) T, ‖(X p w t).2‖ ≤ W ∧ ‖(X p z t).2‖ ≤ W) →
    ((w = v ∧ ∀ p ∈ E, ∃ t ∈ Icc 0 T, D ≤ |t-(p v).1| ∧ gap p t ≤ η) ∨
      (∃ hw, treeParent U hU root w hw = v ∧ ∀ p ∈ E, (p w).1 ∈ Icc (-a) T ∧
        ∃ t ∈ Icc 0 T, D ≤ |t-(p v).1| ∧ gap p t ≤ η ∧
          ((p w).1 ∈ uIcc (p v).1 t ∨
            (|t-(p w).1| ≤ |(p w).1-(p v).1|/2 ∧ G^2*|t-(p w).1| ≤ |(p w).1-(p v).1|/4))) ∨
      (∃ i hi hw, treeParent U hU root i hi = v ∧ treeParent U hU root w hw = i ∧
        ∀ p ∈ E, (p i).1 ∈ Icc (-a) T ∧ (p w).1 ∈ Icc (-a) T ∧
        (p i).1 ∈ uIcc (p v).1 (p w).1 ∧
        ∃ t ∈ Icc 0 T, D ≤ |t-(p v).1| ∧ gap p t ≤ η ∧
          |t-(p w).1| ≤ |(p w).1-(p v).1|/2 ∧ G^3*|t-(p w).1| ≤ |(p w).1-(p v).1|/4)) →
    Measure.pi (fun i : Subtype free => ν i) (roughPinSection free fixed E) ≤
      roughOrdinaryPrice A T a W η D *
        ∏ i ∈ Finset.univ.erase (⟨v,fv⟩ : Subtype free), ν i.val univ := by
  intro X G gap hs cases
  refine rough_path_charge ν free fixed ⟨v,fv⟩ he ?_
  intro p
  let S := (update p v) ⁻¹' E
  have hm : MeasurableSet S := (show Measurable (update p v) by fun_prop) he
  change ν v S ≤ _
  by_cases h : S.Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le
  obtain ⟨y,hy⟩ := h
  let Y := fun x i t => (roughArrayForest U hU root (g p) h0 ∅ (update p v x)).vertexAt
    B h0 ((g p).integrable i) α i t
  have eq (x : RoughPin) (i : V) (t : ℝ) : X (update p v x) i t = Y x i t :=
    congrArg (fun f : RoughVertexForces V (-a) T =>
      (roughArrayForest U hU root f h0 ∅ (update p v x)).vertexAt B h0
        (f.integrable i) α i t) (hfix p x)
  have speed (x) (hx : x ∈ S) (t) (ht : t ∈ Icc (-a) T) :
      ‖(Y x w t).2‖ ≤ W ∧ ‖(Y x z t).2‖ ≤ W := by
    rw [← eq,← eq]
    exact hs _ hx _ ht
  have dist (x) (t) : gap (update p v x) t = ‖(Y x w t).1 - (Y x z t).1‖ := by
    unfold gap
    rw [eq,eq]
  unfold roughOrdinaryPrice
  rcases cases with ⟨rfl,h⟩ | ⟨hw,par,h⟩ | ⟨i,hi,hw,par,par',h⟩
  · refine le_add_right (rough_terminal_original_pin_bound U hU root H (g p) h0 α p hv ho
      hR hη hD hW _ μ hd hm speed ?_)
    intro x hx
    obtain ⟨t,ht,hd',hg⟩ := h _ hx
    rw [update_self] at hd'
    rw [dist] at hg
    exact ⟨t,ht,hd',hg⟩
  · have ne : w ≠ v := by
      have hh := (treeParent_spec U hU root w hw).2
      rw [par] at hh
      rintro rfl
      omega
    have ht := (h _ hy).1
    rw [update_of_ne ne] at ht
    refine le_add_left (rough_successor_original_pin_bound U hU root H (g p) h0 α p hv hw par
      ho ht hR hη hD hW _ μ hd hm speed ?_)
    intro x hx
    obtain ⟨t,ht',hd',hg,hr⟩ := (h _ hx).2
    simp only [update_self,update_of_ne ne] at hd' hr
    rw [dist] at hg
    exact ⟨t,ht',hr,hd',hg⟩
  · have d₁ := (treeParent_spec U hU root i hi).2
    have d₂ := (treeParent_spec U hU root w hw).2
    rw [par] at d₁
    rw [par'] at d₂
    have ne : i ≠ v := by rintro rfl; omega
    have nw : w ≠ v := by rintro rfl; omega
    obtain ⟨ht,ht',_⟩ := h _ hy
    rw [update_of_ne ne] at ht
    rw [update_of_ne nw] at ht'
    refine le_add_left (rough_predecessor_original_pin_bound U hU root H (g p) h0 α p hv hi hw
      par par' ho ht ht' hR hη hD hW _ μ hd hm speed ?_)
    intro x hx
    obtain ⟨_,_,hmono,t,htt,hd',hg,hr⟩ := h _ hx
    simp only [update_self,update_of_ne ne,update_of_ne nw] at hd' hmono hr
    rw [dist] at hg
    exact ⟨hmono,t,htt,hr,hd',hg⟩
end CoulombR3.Section2
