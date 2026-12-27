import CoulombR3.Section2.RoughTreeReconstruction
import CoulombR3.Section2.RoughBandSeparation

import CoulombR3.Section2.RoughCutFubini

/-! Retained trajectories and tests under successive root replacements. -/

open Set MeasureTheory
open scoped ENNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

namespace RoughRootedForest

variable {V : Type*} {a b : ℝ} (D : RoughRootedForest V a b)
variable (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)

/-- The retained set is closed under the surviving parent edges. This
allows all constraints on the intervening discarded vertices to be
dropped after a cut. -/
theorem vertexPhase_reconstruct_on (α z : V → PhasePoint) (keep : Set V)
    (hclosed : ∀ v ∈ keep, ∀ p pin, D.parent v = some (p,pin) → p ∈ keep)
    (hroot : ∀ v ∈ keep, D.parent v = none → z v = α v)
    (hpin : ∀ v ∈ keep, ∀ p pin, D.parent v = some (p,pin) → z v = pin.transport B h0 (z p))
    (v : V) (hv : v ∈ keep) : D.vertexPhase B h0 α v = z v := by
  rw [D.vertexPhase_parent]
  split
  · exact (hroot v hv (by assumption)).symm
  · next p pin h =>
    rw [vertexPhase_reconstruct_on α z keep hclosed hroot hpin p (hclosed v hv p pin h),
      hpin v hv p pin h]
termination_by D.depth v
decreasing_by apply D.parent_lt; assumption

/-- For an actual root assignment obtained from a cut, agreement on the
retained root values and entering pins preserves the chord hit. -/
theorem retained_hit_reconstruct (α z : V → PhasePoint) (keep : Set V)
    (hclosed : ∀ v ∈ keep, ∀ p pin, D.parent v = some (p,pin) → p ∈ keep)
    (hroot : ∀ v ∈ keep, D.parent v = none → z v = α v)
    (hpin : ∀ v ∈ keep, ∀ p pin, D.parent v = some (p,pin) → z v = pin.transport B h0 (z p))
    {v w : V} (hv : v ∈ keep) (hw : w ∈ keep) {g g' : ℝ → R3}
    (hg : IntegrableOn g (Icc a b)) (hg' : IntegrableOn g' (Icc a b))
    (I : Set ℝ) (η : ℝ) :
    (∃ t ∈ I, ‖(D.vertexAt B h0 hg α v t).1 - (D.vertexAt B h0 hg' α w t).1‖ ≤ η) ↔
    (∃ t ∈ I, ‖((B.flow h0 hg).atPhase (z v) t).1 -
      ((B.flow h0 hg').atPhase (z w) t).1‖ ≤ η) := by
  simp only [vertexAt, D.vertexPhase_reconstruct_on B h0 α z keep hclosed hroot hpin v hv,
    D.vertexPhase_reconstruct_on B h0 α z keep hclosed hroot hpin w hw]

/-- Making a cut child a root keeps all other parent edges. -/
def detach (v : V) [DecidableEq V] : RoughRootedForest V a b where
  parent w := if w = v then none else D.parent w
  depth := D.depth
  parent_lt := by
    intro w p pin h
    split at h
    · contradiction
    · exact D.parent_lt w p pin h

/-- Replace the root coordinate by the just-computed phase. Every
retained vertex has the same phase before and after this replacement.
The discarded vertices may be omitted in both descriptions. -/
theorem detach_reconstruct_on [DecidableEq V] (root : V) (α : V → PhasePoint)
    (keep : Set V)
    (hclosed : ∀ v ∈ keep, ∀ p pin, (D.detach root).parent v = some (p,pin) → p ∈ keep) :
    ∀ v ∈ keep, (D.detach root).vertexPhase B h0
      (Function.update α root (D.vertexPhase B h0 α root)) v = D.vertexPhase B h0 α v := by
  apply (D.detach root).vertexPhase_reconstruct_on B h0 _ _ keep hclosed
  · intro v _ hv
    by_cases he : v = root
    · subst v
      rw [Function.update_self]
    · have hpar : D.parent v = none := by simpa [detach, he] using hv
      rw [Function.update_of_ne he, D.vertexPhase_parent, hpar]
  · intro v _ p pin hv
    have hne : v ≠ root := by
      rintro rfl
      simp [detach] at hv
    have hpar : D.parent v = some (p,pin) := by simpa [detach, hne] using hv
    rw [D.vertexPhase_parent, hpar]

end RoughRootedForest

/-- In a packed band, deleting the intervening vertices is compatible
with the actual parent recursion. A different choice of the two
ordinary pins changes only the endpoints of the discarded stretch. -/
theorem rough_band_cut_retains {V : Type*} [Fintype V] [DecidableEq V]
    {a b : ℝ} {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
    (S : RoughOutwardFour U hU root) (i j : Fin 4)
    (deg : ∀ k, i.val < k → k ≤ j.val → U.degree (S.walk.getVert k) = 2)
    (D : RoughRootedForest V a b)
    (hparent : ∀ v p pin, D.parent v = some (p,pin) →
      U.Adj p v ∧ U.dist root p < U.dist root v)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) (α : V → PhasePoint) :
    ∀ v ∉ S.discarded i j,
      (D.detach (S.child j)).vertexPhase B h0
        (Function.update α (S.child j) (D.vertexPhase B h0 α (S.child j))) v =
        D.vertexPhase B h0 α v := by
  have hclosed : ∀ v ∈ (S.discarded i j)ᶜ, ∀ p pin,
      (D.detach (S.child j)).parent v = some (p,pin) → p ∈ (S.discarded i j)ᶜ := by
    intro v hv p pin hvp
    have hneq : v ≠ S.child j := by
      rintro rfl
      simp [RoughRootedForest.detach] at hvp
    have horig : D.parent v = some (p,pin) := by
      simpa [RoughRootedForest.detach, hneq] using hvp
    obtain ⟨hadj, hdepth⟩ := hparent v p pin horig
    exact fun hp => hneq (S.discarded_outgoing i j deg hp hv hadj hdepth)
  exact D.detach_reconstruct_on B h0 (S.child j) α _ hclosed

/-- The two ordinary translations and the optional hard translation
produce the cut root at time zero. -/
theorem RoughActualCut.cut_reconstruct_from_pins {B : RoughSpatialField} {a b : ℝ}
    (C : RoughActualCut B a b) (h0 : 0 ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b)
    (u₁ u₂ : R3) :
    let z₁ := (B.flow C.entryTime_mem C.firstForce_int).atPhase (C.firstPhase u₁) 0
    let middle : RoughFrozenPin a b := ⟨C.bridgeTime, C.bridgeTime_mem, C.bridgeOffset,
      C.firstForce, C.bridgeForce, C.firstForce_int, C.bridgeForce_int⟩
    let last : RoughFrozenPin a b := ⟨t, ht, (C.exitPositionOffset,u₂),
      C.bridgeForce, C.exitForce, C.bridgeForce_int, C.exitForce_int⟩
    last.transport B h0 (middle.transport B h0 z₁) = C.cut ht (u₁,u₂) := by
  dsimp only [RoughFrozenPin.transport]
  change (B.flow ht C.exitForce_int).atPhase
      ((B.flow h0 C.bridgeForce_int).atPhase
        ((B.flow C.bridgeTime_mem C.bridgeForce_int).atPhase
          ((B.flow h0 C.firstForce_int).atPhase
            ((B.flow C.entryTime_mem C.firstForce_int).atPhase (C.firstPhase u₁) 0)
            C.bridgeTime + C.bridgeOffset) 0) t +
        (C.exitPositionOffset,u₂)) 0 = _
  rw [B.flow_restart C.entryTime_mem h0 C.bridgeTime_mem C.firstForce_int,
    B.flow_restart C.bridgeTime_mem h0 ht C.bridgeForce_int]
  rfl

/-- Starting at the upstream time-zero phase, build the cut with the
first position offset and with the other pin data frozen. -/
noncomputable def RoughActualCut.fromPinChain {B : RoughSpatialField} {a b : ℝ}
    (h0 : 0 ∈ Icc a b) (z : PhasePoint)
    (first middle : RoughFrozenPin a b) (outOffset : R3) {g : ℝ → R3}
    (hg : IntegrableOn g (Icc a b)) : RoughActualCut B a b :=
  let up := (B.flow h0 first.parentForce_int).atPhase z first.time
  ⟨first.time, first.time_mem, (up.1 + first.offset.1, up.2),
    middle.time, middle.time_mem, middle.offset, first.childForce, first.childForce_int,
    middle.childForce, middle.childForce_int, outOffset, g, hg⟩

/-- The cut output is exactly the old trajectory's phase at the child
of the second ordinary pin, evaluated by the original pin recursion. -/
theorem rough_cut_from_pin_chain {B : RoughSpatialField} {a b : ℝ} (h0 : 0 ∈ Icc a b)
    (z : PhasePoint) (first middle last : RoughFrozenPin a b)
    (h₁ : middle.parentForce = first.childForce) (h₂ : last.parentForce = middle.childForce)
    (u₁ u₂ : R3) :
    let C := RoughActualCut.fromPinChain (B := B) h0 z first middle last.offset.1 last.childForce_int
    let f := { first with offset := (first.offset.1,u₁) }
    let l := { last with offset := (last.offset.1,u₂) }
    C.cut last.time_mem (u₁,u₂) =
      l.transport B h0 (middle.transport B h0 (f.transport B h0 z)) := by
  cases first
  cases middle
  cases last
  dsimp only at h₁ h₂
  subst_vars
  exact (RoughActualCut.cut_reconstruct_from_pins _ h0 _ u₁ u₂).symm

/-- Comparison of an event before and after a sequence of restrictions
and pushforwards. The retained hit set may change its coordinate
description at every step. -/
theorem roughCut_ordered_retain {X : Type*} [MeasurableSpace X] (n : ℕ)
    (F : ℕ → X → X) (S E : ℕ → Set X) (law reference : ℕ → Measure X)
    (hF : ∀ i < n, Measurable (F i))
    (hE : ∀ i ≤ n, MeasurableSet (E i))
    (hS : ∀ i < n, E i ⊆ S i)
    (hkeep : ∀ i < n, E i ⊆ F i ⁻¹' E (i + 1))
    (hstep : ∀ i < n, Measure.map (F i) ((reference i).restrict (S i)) ≤ reference (i + 1))
    (hstart : law 0 ≤ reference 0)
    (hlaw : ∀ i < n, law (i + 1) = Measure.map (F i) ((law i).restrict (S i))) :
    law 0 (E 0) ≤ reference n (E n) := by
  have hdom := roughCut_ordered_domination n F S reference hF hstep law hstart hlaw
  refine (show law 0 (E 0) ≤ law n (E n) from ?_).trans (Measure.le_iff'.mp hdom _)
  have h (j : ℕ) (hj : j ≤ n) : law 0 (E 0) ≤ law j (E j) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hj' : j < n := Nat.lt_of_succ_le hj
      rw [hlaw j hj', Measure.map_apply (hF j hj') (hE (j + 1) hj),
        Measure.restrict_apply (hF j hj' (hE (j + 1) hj))]
      exact (ih hj'.le).trans (measure_mono (fun x hx => ⟨hkeep j hj' hx, hS j hj' hx⟩))
  exact h n le_rfl

/-- The cut order changes the coordinate space when a velocity pair is
replaced by a root phase and frozen pin metadata. The measure comparison
and the retained event can both be transported through this change. -/
theorem roughCut_iterate_spaces (n : ℕ) (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    (F : ∀ i, X i → X (i + 1)) (keep event : ∀ i, Set (X i))
    (law ref : ∀ i, Measure (X i))
    (hF : ∀ i < n, Measurable (F i))
    (hE : ∀ i ≤ n, MeasurableSet (event i))
    (hkeep : ∀ i < n, event i ⊆ keep i)
    (hretained : ∀ i < n, event i ⊆ F i ⁻¹' event (i + 1))
    (hRef : ∀ i < n, Measure.map (F i) ((ref i).restrict (keep i)) ≤ ref (i + 1))
    (hStart : law 0 ≤ ref 0)
    (hLaw : ∀ i < n, law (i + 1) = Measure.map (F i) ((law i).restrict (keep i))) :
    law 0 (event 0) ≤ ref n (event n) := by
  have h (j : ℕ) (hj : j ≤ n) : law j ≤ ref j ∧ law 0 (event 0) ≤ law j (event j) := by
    induction j with
    | zero => exact ⟨hStart, le_rfl⟩
    | succ j ih =>
      have hj' : j < n := Nat.lt_of_succ_le hj
      obtain ⟨hM,hHit⟩ := ih hj'.le
      rw [hLaw j hj']
      refine ⟨(Measure.map_mono (Measure.restrict_mono le_rfl hM) (hF j hj')).trans (hRef j hj'), ?_⟩
      rw [Measure.map_apply (hF j hj') (hE (j + 1) hj),
        Measure.restrict_apply (hF j hj' (hE (j + 1) hj))]
      exact hHit.trans (measure_mono (fun x hx => ⟨hretained j hj' hx, hkeep j hj' hx⟩))
  exact (h n le_rfl).2.trans (Measure.le_iff'.mp (h n le_rfl).1 _)

end CoulombR3.Section2
