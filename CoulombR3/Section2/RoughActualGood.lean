import CoulombR3.Section2.RoughCutLayout
import CoulombR3.Section2.RoughGoodBranch

/-! The original and retained endpoint events in the actual pinned
forest. -/

open Set MeasureTheory SimpleGraph
open scoped ENNReal RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

namespace RoughCutLayout

variable {V Rest : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
variable (L : RoughCutLayout n Rest U hU root)
variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

/-- Evaluate a vertex trajectory in the forest decoded at the current
stage, with fixed hard forcing at that vertex. -/
noncomputable def trajectory (done : Finset (Slot (n := n)))
    (s : RoughArrayState n (Rest → RoughPin)) (v : V) (t : Icc a b) : PhasePoint :=
  B.transport (g.integrable v) ⟨0,h0⟩ (L.vertexPhase B g h0 z done s v) t

set_option maxHeartbeats 1400000 in
theorem trajectory_measurable (done : Finset (Slot (n := n))) (v : V) (t : Icc a b) :
    Measurable (fun s => L.trajectory B g h0 z done s v t) := by
  change Measurable ((fun x : PhasePoint => (B.flow h0 (g.integrable v)).atPhase x t) ∘
    (fun s => L.vertexPhase B g h0 z done s v))
  exact (B.flow_measurable h0 t.property (g.integrable v)).comp
    (L.vertexPhase_measurable B g h0 z done v)

theorem trajectory_continuous (done : Finset (Slot (n := n))) (s : RoughArrayState n (Rest → RoughPin))
    (v : V) : Continuous (L.trajectory B g h0 z done s v) := by
  unfold trajectory RoughSpatialField.transport
  exact continuousOn_iff_continuous_domRestrict.mp
    ((B.flow h0 (g.integrable v)).continuousOn (L.vertexPhase B g h0 z done s v))

/-- The endpoint test and the speed bounds used by the detached-root
volume estimate, in the pin coordinates at a chosen stage. -/
def EndpointTests {T η C W : ℝ} (hT : T ≤ b) (centre opp : Fin k → V)
    (done : Finset (Slot (n := n))) : Set (RoughArrayState n (Rest → RoughPin)) :=
  {s | ∀ i, let tcast (t : Icc 0 T) : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hT⟩
    let F := L.trajectory B g h0 z done s (centre i) ∘ tcast
    let G := L.trajectory B g h0 z done s (opp i) ∘ tcast
    (∀ t, ‖(F t).2‖ ≤ C) ∧
    (∀ u t, ‖(F u).1 - (F t).1‖ ≤ W * |(u : ℝ) - t|) ∧
    (∀ u t, ‖(G u).1 - (G t).1‖ ≤ W * |(u : ℝ) - t|) ∧
    ∃ t, ‖(F t).1 - (G t).1‖ ≤ η}

theorem endpointTests_measurable {T η C W : ℝ} (hT : T ≤ b) (hT₀ : 0 ≤ T)
    (hη : 0 ≤ η) (hW : 0 ≤ W) (centre opp : Fin k → V)
    (done : Finset (Slot (n := n))) :
    MeasurableSet (L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hT centre opp done) := by
  let tcast (t : Icc 0 T) : Icc a b := ⟨t,h0.1.trans t.property.1,t.property.2.trans hT⟩
  have ht : Continuous tcast := continuous_subtypeVal.subtype_mk _
  let F (v : V) (s : RoughArrayState n (Rest → RoughPin)) (t : Icc 0 T) :=
    L.trajectory B g h0 z done s v (tcast t)
  have hm (v : V) (t : Icc 0 T) := L.trajectory_measurable B g h0 z done v (tcast t)
  have hc (v : V) (s : RoughArrayState n (Rest → RoughPin)) : Continuous (F v s) :=
    (L.trajectory_continuous B g h0 z done s v).comp ht
  have hs (v : V) : MeasurableSet {s | ∀ t : Icc 0 T, ‖(F v s t).2‖ ≤ C} := by
    let D (t : Icc 0 T) (s : RoughArrayState n (Rest → RoughPin)) :=
      ENNReal.ofReal (‖(F v s t).2‖ - C)
    have hm' (t : Icc 0 T) : Measurable (D t) :=
      ((hm v t).snd.norm.sub measurable_const).ennreal_ofReal
    have hc' (s : RoughArrayState n (Rest → RoughPin)) : Continuous (fun t => D t s) :=
      ENNReal.continuous_ofReal.comp ((hc v s).snd.norm.sub continuous_const)
    have hh := measurable_iSup_of_lowerSemicontinuous hm'
      (fun s => (hc' s).lowerSemicontinuous)
    have he : {s | ∀ t : Icc 0 T, ‖(F v s t).2‖ ≤ C} =
        {s | (⨆ t, D t) s ≤ 0} := by
      ext s
      simp only [mem_setOf_eq, iSup_apply, iSup_le_iff]
      constructor
      · intro h t
        exact (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (h t))).le
      · intro h t
        exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (le_antisymm (h t) bot_le))
    rw [he]
    exact measurableSet_le hh measurable_const
  have hspeed (v : V) := rough_timeSpeed_measurable hW (fun s t => (F v s t).1)
    (fun t => (hm v t).fst) (fun s => (hc v s).fst)
  have hhit (i : Fin k) := rough_closeEncounter_measurable hT₀ hη
    (fun s t => ‖(F (centre i) s t).1 - (F (opp i) s t).1‖)
    (fun t => ((hm (centre i) t).fst.sub (hm (opp i) t).fst).norm)
    (fun s => ((hc (centre i) s).fst.sub (hc (opp i) s).fst).norm) (fun _ _ => norm_nonneg _)
  have hgroup (i : Fin k) := (hs (centre i)).inter
    ((hspeed (centre i)).inter ((hspeed (opp i)).inter (hhit i)))
  have eq : L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hT centre opp done =
    ⋂ i, {s | (∀ t : Icc 0 T, ‖(F (centre i) s t).2‖ ≤ C) ∧
      (∀ u t : Icc 0 T, ‖(F (centre i) s u).1 - (F (centre i) s t).1‖ ≤ W * |(u : ℝ) - t|) ∧
      (∀ u t : Icc 0 T, ‖(F (opp i) s u).1 - (F (opp i) s t).1‖ ≤ W * |(u : ℝ) - t|) ∧
      ∃ t : Icc 0 T, ‖(F (centre i) s t).1 - (F (opp i) s t).1‖ ≤ η} := by
    ext s
    constructor
    · intro h
      exact mem_iInter.mpr (fun i => h i)
    · intro h i
      exact mem_iInter.mp h i
  rw [eq]
  exact MeasurableSet.iInter hgroup

/-- The original endpoint tests are unchanged by the whole cut sequence
for the endpoints outside all discarded stretches. -/
theorem finalState_endpointTests {T η C W : ℝ} (hT : T ≤ b) (centre opp : Fin k → V)
    (hv : ∀ i j, centre i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second)
    (hw : ∀ i j, opp i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second)
    (s : RoughArrayState n (Rest → RoughPin)) :
    let out := (List.finRange (n + 1)).foldl
      (fun p i => RoughGoodCutData.replace B (L.stage B g h0 z) i p) s
    out ∈ L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hT centre opp Finset.univ ↔
      s ∈ L.EndpointTests B g h0 z (η := η) (C := C) (W := W) hT centre opp ∅ := by
  dsimp only
  change (∀ i, _) ↔ (∀ i, _)
  apply forall_congr'
  intro i
  unfold trajectory
  rw [L.finalState_retains B g h0 z s (centre i) (hv i),
    L.finalState_retains B g h0 z s (opp i) (hw i)]

/-- Reassemble the final cells from the designated roots, the other
roots, and the immutable pin metadata. -/
def assembleFinal {Extra : Type*} (r : Fin k ⊕ Extra ≃ Slot (n := n))
    (p : (Fin k → PhasePoint) × (Extra → PhasePoint) × (Slot (n := n) → RoughPinParameters) ×
      (Rest → RoughPin)) : RoughArrayState n (Rest → RoughPin) :=
  (fun i => (Sum.elim p.1 p.2.1 (r.symm i),p.2.2.1 i),p.2.2.2)

theorem assembleFinal_measurable {Extra : Type*} (r : Fin k ⊕ Extra ≃ Slot (n := n)) :
    Measurable (assembleFinal (Rest := Rest) r) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro j
    have hp : Measurable (fun p : (Fin k → PhasePoint) × (Extra → PhasePoint) ×
        (Slot (n := n) → RoughPinParameters) × (Rest → RoughPin) => Sum.elim p.1 p.2.1 (r.symm j)) := by
      cases hj : r.symm j with
      | inl i => simpa only [hj, Sum.elim_inl, Function.comp_def] using
          (measurable_pi_apply i).comp (measurable_fst :
            Measurable (Prod.fst : ((Fin k → PhasePoint) × (Extra → PhasePoint) ×
              (Slot (n := n) → RoughPinParameters) × (Rest → RoughPin)) → _))
      | inr i => simpa only [hj, Sum.elim_inr, Function.comp_def] using
          (measurable_pi_apply i).comp (measurable_snd.fst :
            Measurable (fun p : (Fin k → PhasePoint) × (Extra → PhasePoint) ×
              (Slot (n := n) → RoughPinParameters) × (Rest → RoughPin) => p.2.1))
    exact hp.prodMk ((measurable_pi_apply j).comp measurable_snd.snd.fst)
  · exact measurable_snd.snd.snd

theorem assembleFinal_read {Extra : Type*} (r : Fin k ⊕ Extra ≃ Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) : assembleFinal r (roughReadFinal r s) = s := by
  apply Prod.ext
  · funext i
    unfold assembleFinal roughReadFinal
    dsimp only
    cases h : r.symm i with
    | inl j =>
      have hi : r (.inl j) = i := by rw [← h, r.apply_symm_apply]
      simp [hi]
    | inr j =>
      have hi : r (.inr j) = i := by rw [← h, r.apply_symm_apply]
      simp [hi]
  · rfl

private theorem decode_final_indep {Extra : Type*} (r : Fin k ⊕ Extra ≃ Slot (n := n))
    (q q' : Fin k → PhasePoint)
    (y : (Extra → PhasePoint) × (Slot (n := n) → RoughPinParameters) × (Rest → RoughPin)) :
    roughDecodePins L.index Finset.univ (assembleFinal r (q,y)) =
      roughDecodePins L.index Finset.univ (assembleFinal r (q',y)) := by
  funext v
  unfold roughDecodePins
  split <;> simp [assembleFinal]

/-- At the final stage all remaining pinned transport depends only on
the metadata and the pins that were never cut. -/
noncomputable def finalForest {Extra : Type*} (r : Fin k ⊕ Extra ≃ Slot (n := n))
    (y : (Extra → PhasePoint) × (Slot (n := n) → RoughPinParameters) × (Rest → RoughPin)) :
    RoughRootedForest V a b :=
  roughArrayForest U hU root g h0 (L.newRoots Finset.univ)
    (roughDecodePins L.index Finset.univ (assembleFinal r ((fun _ => 0),y)))

def finalFixed {Extra : Type*} (r : Fin k ⊕ Extra ≃ Slot (n := n))
    (y : (Extra → PhasePoint) × (Slot (n := n) → RoughPinParameters) × (Rest → RoughPin)) :
    V → PhasePoint := L.placed Finset.univ z (assembleFinal r ((fun _ => 0),y))

theorem finalRoots_extend {Extra : Type*} (r : Fin k ⊕ Extra ≃ Slot (n := n))
    (centre : Fin k → V)
    (hroot : ∀ y i, (L.finalForest g h0 r y).root (centre i) = L.index (.inl (.inr (r (.inl i)))))
    (q : Fin k → PhasePoint)
    (y : (Extra → PhasePoint) × (Slot (n := n) → RoughPinParameters) × (Rest → RoughPin)) :
    L.placed Finset.univ z (assembleFinal r (q,y)) =
      Function.extend ((L.finalForest g h0 r y).root ∘ centre) q (L.finalFixed z r y) := by
  classical
  let I (j : Fin k) := L.index (.inl (.inr (r (.inl j))))
  have he : ((L.finalForest g h0 r y).root ∘ centre) = I := funext (hroot y)
  have hinj : Function.Injective I := fun i j h =>
    Sum.inl.inj (r.injective (Sum.inr.inj (Sum.inl.inj (L.index.injective h))))
  rw [he]
  funext v
  by_cases h : ∃ i, I i = v
  · obtain ⟨i, rfl⟩ := h
    rw [hinj.extend_apply]
    simp [I, placed, assembleFinal]
  · rw [Function.extend_apply' _ _ _ h]
    unfold finalFixed placed
    generalize hh : L.index.symm v = slot
    cases slot with
    | inl t =>
      cases t with
      | inl _ => rfl
      | inr j =>
        have hv : L.index (.inl (.inr j)) = v := by rw [← hh,L.index.apply_symm_apply]
        cases hj : r.symm j with
        | inl i =>
          have hj' : r (.inl i) = j := by rw [← hj, r.apply_symm_apply]
          exact (h ⟨i, by simpa only [I,hj'] using hv⟩).elim
        | inr _ => simp [assembleFinal,hj]
    | inr _ => rfl

theorem finalTrajectory_eq {Extra : Type*} (r : Fin k ⊕ Extra ≃ Slot (n := n))
    (centre : Fin k → V)
    (hroot : ∀ y i, (L.finalForest g h0 r y).root (centre i) = L.index (.inl (.inr (r (.inl i)))))
    (q : Fin k → PhasePoint)
    (y : (Extra → PhasePoint) × (Slot (n := n) → RoughPinParameters) × (Rest → RoughPin))
    (v : V) (t : Icc a b) :
    L.trajectory B g h0 z Finset.univ (assembleFinal r (q,y)) v t =
      (L.finalForest g h0 r y).vertexAt B h0 (g.integrable v)
        (Function.extend ((L.finalForest g h0 r y).root ∘ centre) q (L.finalFixed z r y)) v t := by
  unfold trajectory vertexPhase RoughRootedForest.vertexAt finalForest
  rw [L.finalRoots_extend g h0 z r centre hroot q y, L.decode_final_indep r q (fun _ => 0) y]
  rfl

end RoughCutLayout
end CoulombR3.Section2
