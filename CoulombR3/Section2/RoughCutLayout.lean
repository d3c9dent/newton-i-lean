import CoulombR3.Section2.RoughArrayForest
import CoulombR3.Section2.RoughGoodSequence

/-! The cut maps in the coordinates of a selected, ordered family of
disjoint band segments. -/

open Set SimpleGraph MeasureTheory

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each selected pair occupies its actual incoming-edge coordinates.
All other pins are represented by the complement of those pairs. -/
structure RoughCutLayout (n : ℕ) (Rest : Type*) (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) where
  cut : Fin (n + 1) → RoughBandCutSpec U hU root
  index : ((Fin (n + 1) ⊕ Fin (n + 1)) ⊕ Rest) ≃ V
  first_eq : ∀ i, index (.inl (.inl i)) = (cut i).segment.child (cut i).first
  second_eq : ∀ i, index (.inl (.inr i)) = (cut i).segment.child (cut i).second
  gap : ∀ i, (cut i).second.val ≤ (cut i).first.val + 2
  disjoint : ∀ i j, i ≠ j →
    Disjoint (cut i).segment.walk.support.toFinset (cut j).segment.walk.support.toFinset
  ordered : ∀ i j, i < j → ∀ v ∈ (cut i).segment.walk.support,
    ∀ w ∈ (cut j).segment.walk.support, v ∉ (treePath U hU root w).support

namespace RoughCutLayout

variable {n : ℕ} {Rest : Type*} {U : SimpleGraph V} {hU : U.IsTree}
variable [DecidableRel U.Adj] {root : V} (L : RoughCutLayout n Rest U hU root)

abbrev Slot := Fin (n + 1)

def before (i : Slot (n := n)) : Finset (Slot (n := n)) := Finset.univ.filter (· < i)

def newRoots (done : Finset (Slot (n := n))) : Finset V := done.image (fun i => L.index (.inl (.inr i)))

def placed (done : Finset (Slot (n := n))) (z : PhasePoint)
    (s : RoughArrayState n (Rest → RoughPin)) (v : V) : PhasePoint :=
  match L.index.symm v with
  | .inl (.inr i) => if i ∈ done then (s.1 i).1 else z
  | _ => z

theorem placed_measurable (done : Finset (Slot (n := n))) (z : PhasePoint) (v : V) :
    Measurable (fun s => L.placed done z s v) := by
  unfold placed
  split
  · rename_i i _
    by_cases hi : i ∈ done
    · simp only [hi, ↓reduceIte]
      exact ((measurable_pi_apply i).comp measurable_fst).fst
    · simp only [hi, ↓reduceIte]
      exact measurable_const
  · exact measurable_const

variable {a b : ℝ} (B : RoughSpatialField) (g : RoughVertexForces V a b)
variable (h0 : 0 ∈ Icc a b) (z : PhasePoint)

noncomputable def vertexPhase (done : Finset (Slot (n := n)))
    (s : RoughArrayState n (Rest → RoughPin)) (v : V) : PhasePoint :=
  (roughArrayForest U hU root g h0 (L.newRoots done) (roughDecodePins L.index done s)).vertexPhase
    B h0 (L.placed done z s) v

theorem vertexPhase_measurable (done : Finset (Slot (n := n))) (v : V) :
    Measurable (fun s => L.vertexPhase B g h0 z done s v) :=
  roughArrayForest_phase_measurable U hU root g B h0 (L.newRoots done)
    (roughDecodePins L.index done) (L.placed done z) (roughDecodePins_measurable L.index done)
    (L.placed_measurable done z) v

private def scratchState (i : Slot (n := n))
    (p : RoughPinParameters × (Fin n → RoughCutCell) × (Rest → RoughPin)) :
    RoughArrayState n (Rest → RoughPin) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Slot (n := n) => RoughCutCell) i).symm
    ((0,p.1),p.2.1), p.2.2)

private theorem scratchState_measurable (i : Slot (n := n)) :
    Measurable (scratchState (Rest := Rest) i) := by
  exact (((MeasurableEquiv.piFinSuccAbove (fun _ : Slot (n := n) => RoughCutCell) i).symm.measurable).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd.fst)).prodMk measurable_snd.snd

/-- Given the other array coordinates, compute the actual hard middle
pin when present. For adjacent ordinary pins a zero translation at
time zero gives the identity bridge. -/
private def middlePin (i : Slot (n := n))
    (p : RoughPinParameters × (Fin n → RoughCutCell) × (Rest → RoughPin)) : RoughPin :=
  if (L.cut i).second.val = (L.cut i).first.val + 1 then (0,0,0)
  else roughDecodePins L.index (before i) (scratchState i p)
    ((L.cut i).segment.walk.getVert ((L.cut i).first.val + 2))

private theorem middlePin_measurable (i : Slot (n := n)) : Measurable (L.middlePin i) := by
  unfold middlePin
  split
  · exact measurable_const
  · exact (roughDecodePins_measurable L.index (before i) _).comp (scratchState_measurable i)

def source (i : Slot (n := n)) : V := (L.cut i).segment.walk.getVert (L.cut i).first.val

def bridgeVertex (i : Slot (n := n)) : V :=
  if (L.cut i).second.val = (L.cut i).first.val + 1 then L.index (.inl (.inl i))
  else (L.cut i).segment.walk.getVert ((L.cut i).first.val + 2)

private noncomputable def upstream (i : Slot (n := n))
    (p : RoughPinParameters × (Fin n → RoughCutCell) × (Rest → RoughPin)) : PhasePoint :=
  B.transport (g.integrable (L.source i)) ⟨0,h0⟩
    (L.vertexPhase B g h0 z (before i) (scratchState i p) (L.source i))
    (projIcc a b (h0.1.trans h0.2) p.1.1.1)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
private theorem upstream_measurable (i : Slot (n := n)) :
    Measurable (L.upstream B g h0 z i) := by
  let Y := RoughPinParameters × (Fin n → RoughCutCell) × (Rest → RoughPin)
  let arg (p : Y) : Icc a b × PhasePoint × Icc a b :=
    (⟨0,h0⟩, L.vertexPhase B g h0 z (before i) (scratchState i p) (L.source i),
      projIcc a b (h0.1.trans h0.2) p.1.1.1)
  have hm : Measurable (fun p : Y =>
      L.vertexPhase B g h0 z (before i) (scratchState i p) (L.source i)) :=
    (L.vertexPhase_measurable B g h0 z (before i) (L.source i)).comp
      (scratchState_measurable (Rest := Rest) i)
  have ht : Measurable (fun p : Y => projIcc a b (h0.1.trans h0.2) p.1.1.1) :=
    continuous_projIcc.measurable.comp measurable_fst.fst.fst
  have ha : Measurable arg := measurable_const.prodMk (hm.prodMk ht)
  unfold upstream
  change Measurable ((fun q : Icc a b × PhasePoint × Icc a b =>
    B.transport (g.integrable (L.source i)) q.1 q.2.1 q.2.2) ∘ arg)
  exact (B.continuous_transport (g.integrable (L.source i))).measurable.comp ha

set_option maxHeartbeats 1500000 in
/-- An actual stage reads its two ordinary times and offsets from the
immutable cell metadata and computes the upstream phase from the
partially detached forest. -/
noncomputable def stage (i : Slot (n := n)) : RoughGoodCutData a b
    (RoughPinParameters × (Fin n → RoughCutCell) × (Rest → RoughPin)) where
  t₁ := fun p => projIcc a b (h0.1.trans h0.2) p.1.1.1
  t₂ := fun p => projIcc a b (h0.1.trans h0.2) p.1.2.1
  bridge := fun p => projIcc a b (h0.1.trans h0.2) (L.middlePin i p).1
  upstream := L.upstream B g h0 z i
  x₁ := fun p => p.1.1.2
  x₂ := fun p => p.1.2.2
  jump := fun p => (L.middlePin i p).2
  g₁ := g.force (L.index (.inl (.inl i)))
  g₂ := g.force (L.bridgeVertex i)
  g₃ := g.force (L.index (.inl (.inr i)))
  hg₁ := g.integrable _
  hg₂ := g.integrable _
  hg₃ := g.integrable _
  ht₁ := continuous_projIcc.measurable.comp measurable_fst.fst.fst
  ht₂ := continuous_projIcc.measurable.comp measurable_fst.snd.fst
  hbridge := continuous_projIcc.measurable.comp (L.middlePin_measurable i).fst
  hupstream := L.upstream_measurable B g h0 z i
  hx₁ := measurable_fst.fst.snd
  hx₂ := measurable_fst.snd.snd
  hjump := (L.middlePin_measurable i).snd

/-- Changing the selected cell and marking it processed changes only
the two corresponding incoming pins. -/
theorem decode_update_other (done : Finset (Slot (n := n))) (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) (w : PhasePoint) (v : V)
    (h₁ : v ≠ L.index (.inl (.inl i))) (h₂ : v ≠ L.index (.inl (.inr i))) :
    roughDecodePins L.index (insert i done) (Function.update s.1 i (w,(s.1 i).2), s.2) v =
      roughDecodePins L.index done s v := by
  unfold roughDecodePins
  generalize he : L.index.symm v = slot
  have hv : L.index slot = v := by rw [← he,L.index.apply_symm_apply]
  cases slot with
  | inl j =>
    cases j with
    | inl j =>
      have hn : j ≠ i := by rintro rfl; exact h₁ hv.symm
      simp [Function.update_of_ne hn, hn]
    | inr j =>
      have hn : j ≠ i := by rintro rfl; exact h₂ hv.symm
      simp [Function.update_of_ne hn, hn]
  | inr _ => rfl

theorem placed_update_other (done : Finset (Slot (n := n))) (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) (w : PhasePoint) (v : V)
    (hv : v ≠ L.index (.inl (.inr i))) :
    L.placed (insert i done) z (Function.update s.1 i (w,(s.1 i).2), s.2) v = L.placed done z s v := by
  unfold placed
  generalize he : L.index.symm v = slot
  have he' : L.index slot = v := by rw [← he,L.index.apply_symm_apply]
  cases slot with
  | inl j =>
    cases j with
    | inl j => rfl
    | inr j =>
      have hn : j ≠ i := by rintro rfl; exact hv he'.symm
      simp [Function.update_of_ne hn, hn]
  | inr _ => rfl

theorem placed_update_root (done : Finset (Slot (n := n))) (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) (w : PhasePoint) :
    L.placed (insert i done) z (Function.update s.1 i (w,(s.1 i).2), s.2)
      (L.index (.inl (.inr i))) = w := by
  simp [placed]

private theorem first_discarded (i : Slot (n := n)) :
    L.index (.inl (.inl i)) ∈ (L.cut i).segment.discarded (L.cut i).first (L.cut i).second := by
  rw [L.first_eq]
  exact ⟨(L.cut i).first.val + 1, by omega, (L.cut i).ordered, rfl⟩

/-- If the replaced coordinate is the actual cut-child phase, decoding
the updated array gives exactly the old phases on all retained
vertices. No discarded incoming velocity is read again. -/
theorem update_reconstruct (done : Finset (Slot (n := n))) (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) :
    let child := L.index (.inl (.inr i))
    let w := L.vertexPhase B g h0 z done s child
    let u : RoughArrayState n (Rest → RoughPin) :=
      (Function.update s.1 i (w,(s.1 i).2), s.2)
    ∀ v ∉ (L.cut i).segment.discarded (L.cut i).first (L.cut i).second,
      L.vertexPhase B g h0 z (insert i done) u v = L.vertexPhase B g h0 z done s v := by
  dsimp only
  let child := L.index (.inl (.inr i))
  let old := L.vertexPhase B g h0 z done s
  let u : RoughArrayState n (Rest → RoughPin) :=
    (Function.update s.1 i (old child,(s.1 i).2), s.2)
  let p := roughDecodePins L.index done s
  let p' := roughDecodePins L.index (insert i done) u
  let F := roughArrayForest U hU root g h0 (L.newRoots done) p
  let F' := roughArrayForest U hU root g h0 (L.newRoots (insert i done)) p'
  let keep := ((L.cut i).segment.discarded (L.cut i).first (L.cut i).second)ᶜ
  have hroots : L.newRoots (insert i done) = insert child (L.newRoots done) := by
    simp only [newRoots, Finset.image_insert, child]
  have hpar (v : V) (hv : v ∈ keep) (hne : v ≠ child) : F'.parent v = F.parent v := by
    have hneq : v ≠ L.index (.inl (.inl i)) := fun h => hv (h.symm ▸ L.first_discarded i)
    have he : p' v = p v := L.decode_update_other done i s (old child) v hneq hne
    change (roughArrayForest U hU root g h0 (L.newRoots (insert i done)) p').parent v =
      (roughArrayForest U hU root g h0 (L.newRoots done) p).parent v
    simp only [roughArrayForest, hroots, Finset.mem_insert, hne, false_or, he]
  have hchild : F'.parent child = none := by
    simp [F', roughArrayForest, hroots]
  have hclosed (v : V) (hv : v ∈ keep) (q : V) (ep : RoughFrozenPin a b)
      (h : F'.parent v = some (q,ep)) : q ∈ keep := by
    have hne : v ≠ child := by rintro rfl; rw [hchild] at h; contradiction
    rw [hpar v hv hne] at h
    change (if v ∈ L.newRoots done then none else if hd : 0 < U.dist root v then
      some (treeParent U hU root v hd, g.pin h0 (treeParent U hU root v hd) v (p v)) else none) =
      some (q,ep) at h
    split at h
    · contradiction
    · split at h
      · next hd =>
        have he := (Prod.mk.inj (Option.some.inj h)).1
        subst q
        have hq := treeParent_spec U hU root v hd
        exact fun hbad => hne ((L.cut i).segment.discarded_outgoing (L.cut i).first
          (L.cut i).second (L.cut i).degree hbad hv hq.1.symm
            (Nat.lt_of_succ_le hq.2.le) |>.trans (L.second_eq i).symm)
      · contradiction
  have hpRoot (v : V) (hv : v ∈ keep) (hn : F'.parent v = none) :
      old v = L.placed (insert i done) z u v := by
    by_cases he : v = child
    · subst v
      exact (L.placed_update_root z done i s (old child)).symm
    · rw [hpar v hv he] at hn
      rw [L.placed_update_other z done i s (old child) v he]
      change F.vertexPhase B h0 (L.placed done z s) v = _
      rw [F.vertexPhase_parent, hn]
  have hpPin (v : V) (hv : v ∈ keep) (q : V) (ep : RoughFrozenPin a b)
      (h : F'.parent v = some (q,ep)) : old v = ep.transport B h0 (old q) := by
    have hne : v ≠ child := by rintro rfl; rw [hchild] at h; contradiction
    rw [hpar v hv hne] at h
    change F.vertexPhase B h0 (L.placed done z s) v = _
    rw [F.vertexPhase_parent, h]
    rfl
  exact F'.vertexPhase_reconstruct_on B h0 _ old keep hclosed hpRoot hpPin

private theorem scratch_split (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) :
    scratchState i (RoughGoodCutData.split i s).2 =
      (Function.update s.1 i (0,(s.1 i).2),s.2) := by
  apply Prod.ext
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Slot (n := n) => RoughCutCell) i
    apply e.injective
    change e (e.symm ((0,(s.1 i).2), fun j => s.1 (i.succAbove j))) = _
    rw [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · change (0,(s.1 i).2) = Function.update s.1 i (0,(s.1 i).2) i
      rw [Function.update_self]
    · funext j
      change s.1 (i.succAbove j) = Function.update s.1 i (0,(s.1 i).2) (i.succAbove j)
      rw [Function.update_of_ne (i.succAbove_ne j)]
  · rfl

private theorem pin_scratch_other (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) (v : V)
    (h₁ : v ≠ L.index (.inl (.inl i))) (h₂ : v ≠ L.index (.inl (.inr i))) :
    roughDecodePins L.index (before i) (scratchState i (RoughGoodCutData.split i s).2) v =
      roughDecodePins L.index (before i) s v := by
  rw [scratch_split]
  unfold roughDecodePins
  generalize he : L.index.symm v = slot
  have hv : L.index slot = v := by rw [← he,L.index.apply_symm_apply]
  cases slot with
  | inl j =>
    cases j with
    | inl j =>
      have hn : j ≠ i := by rintro rfl; exact h₁ hv.symm
      simp [Function.update_of_ne hn]
    | inr j =>
      have hn : j ≠ i := by rintro rfl; exact h₂ hv.symm
      simp [Function.update_of_ne hn]
  | inr _ => rfl

private theorem placed_scratch (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) (v : V) :
    L.placed (before i) z (scratchState i (RoughGoodCutData.split i s).2) v =
      L.placed (before i) z s v := by
  rw [scratch_split]
  unfold placed
  split
  · rename_i j _
    by_cases h : j = i
    · subst j
      simp [before]
    · simp [Function.update_of_ne h]
  · rfl

theorem source_excludes (i : Slot (n := n)) {k : Fin 4} (hk : (L.cut i).first ≤ k) :
    (L.cut i).segment.child k ∉ (treePath U hU root (L.source i)).support := by
  intro h
  have h₁ := (L.cut i).segment.walk_root_depth (k := (L.cut i).first.val) (by omega)
  have h₂ := (L.cut i).segment.walk_root_depth (k := k.val + 1) (by omega)
  have hd := U.dist_le ((treePath U hU root (L.source i)).takeUntil _ h)
  have hh := (treePath U hU root (L.source i)).length_takeUntil_le_length h
  rw [treePath_length] at hh
  change U.dist root ((L.cut i).segment.walk.getVert (k.val + 1)) ≤ _ at hd
  change _ ≤ U.dist root ((L.cut i).segment.walk.getVert (L.cut i).first.val) at hh
  have hh' : (L.cut i).first.val ≤ k.val := hk
  omega

theorem upstream_scratch (i : Slot (n := n)) (s : RoughArrayState n (Rest → RoughPin)) :
    L.vertexPhase B g h0 z (before i) (scratchState i (RoughGoodCutData.split i s).2) (L.source i) =
    L.vertexPhase B g h0 z (before i) s (L.source i) := by
  unfold vertexPhase
  apply roughArrayForest_ancestor U hU root g B h0
  · intro v hv
    apply L.pin_scratch_other
    · intro he
      rw [he, L.first_eq] at hv
      exact L.source_excludes i le_rfl hv
    · intro he
      rw [he, L.second_eq] at hv
      exact L.source_excludes i (le_of_lt (L.cut i).ordered) hv
  · exact fun v _ => L.placed_scratch z i s v

private theorem band_vertex_not_detached (i : Slot (n := n)) (v : V)
    (hv : v ∈ (L.cut i).segment.walk.support) : v ∉ L.newRoots (before i) := by
  rintro h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  have hi : j < i := (Finset.mem_filter.mp hj).2
  have hdis := Finset.disjoint_left.mp (L.disjoint j i (ne_of_lt hi))
  apply hdis _ (List.mem_toFinset.mpr hv)
  rw [L.second_eq]
  exact List.mem_toFinset.mpr ((L.cut j).segment.child_mem _)

private theorem decode_first_before (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) :
    roughDecodePins L.index (before i) s (L.index (.inl (.inl i))) =
      ((s.1 i).2.1.1,(s.1 i).2.1.2,(s.1 i).1.1) := by
  simp [roughDecodePins, before]

private theorem decode_second_before (i : Slot (n := n))
    (s : RoughArrayState n (Rest → RoughPin)) :
    roughDecodePins L.index (before i) s (L.index (.inl (.inr i))) =
      ((s.1 i).2.2.1,(s.1 i).2.2.2,(s.1 i).1.2) := by
  simp [roughDecodePins, before]

set_option maxHeartbeats 3000000 in
/-- The measurable map on the selected velocity cell returns the
actual phase of the second pin's child in the current forest. -/
theorem stage_image_eq (i : Slot (n := n)) (s : RoughArrayState n (Rest → RoughPin)) :
    (L.stage B g h0 z i).image B (RoughGoodCutData.split i s) =
      L.vertexPhase B g h0 z (before i) s (L.index (.inl (.inr i))) := by
  let c := L.cut i
  let v₁ := L.index (.inl (.inl i))
  let v₂ := L.index (.inl (.inr i))
  let vm := L.bridgeVertex i
  let ps := RoughGoodCutData.split i s
  let pin := roughDecodePins L.index (before i) s
  let F := L.vertexPhase B g h0 z (before i) s
  let first := g.pin h0 (L.source i) v₁ (pin v₁)
  let middle := g.pin h0 v₁ vm (L.middlePin i ps.2)
  let last := g.pin h0 vm v₂ (pin v₂)
  have hv₁ : v₁ = c.segment.child c.first := L.first_eq i
  have hv₂ : v₂ = c.segment.child c.second := L.second_eq i
  have hgap : c.second.val ≤ c.first.val + 2 := L.gap i
  have hfirst : F v₁ = first.transport B h0 (F (L.source i)) := by
    have h := roughArrayForest_segment_step c.segment c.first g B h0
      (L.newRoots (before i)) pin (L.placed (before i) z s)
      (L.band_vertex_not_detached i _ (c.segment.child_mem _))
    change F (c.segment.child c.first) = _ at h
    dsimp only [first]
    rw [hv₁]
    exact h
  have h₂pre : vm = c.segment.walk.getVert c.second.val := by
    unfold vm bridgeVertex
    by_cases hh : c.second.val = c.first.val + 1
    · rw [if_pos hh, L.first_eq]
      exact congrArg c.segment.walk.getVert hh.symm
    · rw [if_neg hh]
      have he : c.first.val + 2 = c.second.val := by
        have hlt := c.ordered
        omega
      exact congrArg c.segment.walk.getVert he
  have hlast : F v₂ = last.transport B h0 (F vm) := by
    have h := roughArrayForest_segment_step c.segment c.second g B h0
      (L.newRoots (before i)) pin (L.placed (before i) z s)
      (L.band_vertex_not_detached i _ (c.segment.child_mem _))
    change F (c.segment.child c.second) = _ at h
    dsimp only [last]
    rw [h₂pre, hv₂]
    exact h
  have hmid : F vm = middle.transport B h0 (F v₁) := by
    by_cases hh : c.second.val = c.first.val + 1
    · have he : vm = v₁ := if_pos hh
      have hpin : L.middlePin i ps.2 = (0,0,0) := if_pos hh
      have hm : middle = g.pin h0 v₁ v₁ (0,0,0) := by simp only [middle, he, hpin]
      rw [hm, he]
      change F v₁ = (B.flow (projIcc a b (h0.1.trans h0.2) (0 : ℝ)).property (g.integrable v₁)).atPhase
        ((B.flow h0 (g.integrable v₁)).atPhase (F v₁) (projIcc a b (h0.1.trans h0.2) (0 : ℝ)) + 0) 0
      rw [projIcc_of_mem (h := h0.1.trans h0.2) h0, add_zero]
      rw [(B.flow h0 (g.integrable v₁)).initial h0, (B.flow h0 (g.integrable v₁)).initial h0]
    · let m : Fin 4 := ⟨c.first.val + 1, by have := c.ordered; have := c.second.isLt; omega⟩
      have he : vm = c.segment.child m := if_neg hh
      have hprev : c.segment.walk.getVert m.val = v₁ := (L.first_eq i).symm
      have hm₁ : vm ≠ v₁ := by
        rw [he, hv₁]
        intro heq
        have h := congrArg (U.dist root) heq
        change U.dist root (c.segment.walk.getVert (c.first.val + 1 + 1)) =
          U.dist root (c.segment.walk.getVert (c.first.val + 1)) at h
        rw [c.segment.walk_root_depth (by have := c.second.isLt; have := c.ordered; omega),
          c.segment.walk_root_depth (by have := c.first.isLt; omega)] at h
        omega
      have hm₂ : vm ≠ v₂ := by
        rw [he, hv₂]
        intro heq
        have h := congrArg (U.dist root) heq
        change U.dist root (c.segment.walk.getVert (c.first.val + 1 + 1)) =
          U.dist root (c.segment.walk.getVert (c.second.val + 1)) at h
        rw [c.segment.walk_root_depth (by have := c.ordered; have := c.second.isLt; omega),
          c.segment.walk_root_depth (by have := c.second.isLt; omega)] at h
        have := L.gap i
        omega
      have hmp : L.middlePin i ps.2 = pin vm := by
        change (if c.second.val = c.first.val + 1 then _ else _) = _
        rw [if_neg hh]
        have h' := L.pin_scratch_other i s vm hm₁ hm₂
        rw [he] at h' ⊢
        exact h' 
      have h := roughArrayForest_segment_step c.segment m g B h0
        (L.newRoots (before i)) pin (L.placed (before i) z s)
        (L.band_vertex_not_detached i _ (c.segment.child_mem _))
      change F (c.segment.child m) = _ at h
      dsimp only [middle]
      rw [hmp, he, ← hprev]
      exact h
  have hf : pin v₁ = ((s.1 i).2.1.1,(s.1 i).2.1.2,(s.1 i).1.1) := L.decode_first_before i s
  have hl : pin v₂ = ((s.1 i).2.2.1,(s.1 i).2.2.2,(s.1 i).1.2) := L.decode_second_before i s
  have hcuts := rough_cut_from_pin_chain (B := B) h0 (F (L.source i)) first middle last
    rfl rfl (s.1 i).1.1 (s.1 i).1.2
  have h₁ : {first with offset := (first.offset.1,(s.1 i).1.1)} = first := by
    simp [first, RoughVertexForces.pin, hf]
  have h₂ : {last with offset := (last.offset.1,(s.1 i).1.2)} = last := by
    simp [last, RoughVertexForces.pin, hl]
  dsimp only at hcuts
  rw [h₁, h₂, ← hfirst, ← hmid, ← hlast] at hcuts
  have hup := L.upstream_scratch B g h0 z i s
  unfold RoughGoodCutData.image RoughGoodCutData.actual stage
  dsimp only [upstream] at hup ⊢
  rw [hup]
  have heta : ((s.1 i).1.1, (s.1 i).1.2) = (s.1 i).1 := Prod.eta _
  simp only [RoughActualCut.fromPinChain, RoughSpatialField.transport,
    RoughGoodCutData.split, first, middle, last, RoughVertexForces.pin, hf, hl, heta] at hcuts ⊢
  exact hcuts

theorem replace_retains (i : Slot (n := n)) (s : RoughArrayState n (Rest → RoughPin)) :
    ∀ v ∉ (L.cut i).segment.discarded (L.cut i).first (L.cut i).second,
    L.vertexPhase B g h0 z (insert i (before i)) (RoughGoodCutData.replace B (L.stage B g h0 z) i s) v =
      L.vertexPhase B g h0 z (before i) s v := by
  unfold RoughGoodCutData.replace
  rw [L.stage_image_eq B g h0 z i s]
  exact L.update_reconstruct B g h0 z (before i) i s

/-- Evaluation of the first j cuts on an original state. -/
noncomputable def prefixState (s : RoughArrayState n (Rest → RoughPin)) (j : ℕ) :
    RoughArrayState n (Rest → RoughPin) :=
  ((List.finRange (n + 1)).take j).foldl
    (fun p i => RoughGoodCutData.replace B (L.stage B g h0 z) i p) s

private theorem prefixState_step (s : RoughArrayState n (Rest → RoughPin)) {j : ℕ}
    (hj : j < n + 1) :
    L.prefixState B g h0 z s (j + 1) = RoughGoodCutData.replace B (L.stage B g h0 z) ⟨j,hj⟩
      (L.prefixState B g h0 z s j) := by
  have hlen : j < (List.finRange (n + 1)).length := by simpa only [List.length_finRange] using hj
  simp only [prefixState, List.take_succ_eq_append_getElem hlen,
    List.getElem_finRange, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl


private def prefixSet (j : ℕ) : Finset (Slot (n := n)) := Finset.univ.filter (fun i => i.val < j)

/-- At every stage the rebuilt vertices agree with the original actual
trajectories at time zero, for all vertices outside the discarded
stretches. -/
theorem prefixState_retains (s : RoughArrayState n (Rest → RoughPin)) (v : V)
    (hv : ∀ i, v ∉ (L.cut i).segment.discarded (L.cut i).first (L.cut i).second)
    (j : ℕ) (hj : j ≤ n + 1) :
    L.vertexPhase B g h0 z (prefixSet (n := n) j) (L.prefixState B g h0 z s j) v =
      L.vertexPhase B g h0 z ∅ s v := by
  induction j with
  | zero => simp [prefixSet, prefixState]
  | succ j ih =>
    have hj' : j < n + 1 := Nat.lt_of_succ_le hj
    let i : Slot (n := n) := ⟨j,hj'⟩
    have hp : prefixSet (n := n) j = before i := rfl
    have hp' : prefixSet (n := n) (j + 1) = insert i (before i) := by
      ext k
      simp only [prefixSet, before, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change k.val < j + 1 ↔ k = i ∨ k.val < i.val
      constructor
      · intro h
        by_cases hh : k.val = j
        · exact Or.inl (Fin.ext hh)
        · exact Or.inr (by change k.val < j; omega)
      · rintro (rfl | h)
        · change j < j + 1
          omega
        · change k.val < j at h
          omega
    rw [hp', L.prefixState_step B g h0 z s hj',
      L.replace_retains B g h0 z i _ v (hv i), ← hp]
    exact ih hj'.le

theorem finalState_retains (s : RoughArrayState n (Rest → RoughPin)) (v : V)
    (hv : ∀ i, v ∉ (L.cut i).segment.discarded (L.cut i).first (L.cut i).second) :
    L.vertexPhase B g h0 z Finset.univ
      ((List.finRange (n + 1)).foldl (fun p i => RoughGoodCutData.replace B (L.stage B g h0 z) i p) s) v =
      L.vertexPhase B g h0 z ∅ s v := by
  have hs : prefixSet (n := n) (n + 1) = Finset.univ := by
    ext i
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact i.isLt
  have h := L.prefixState_retains B g h0 z s v hv (n + 1) le_rfl
  simpa [hs, prefixState, List.take_of_length_le] using h

theorem prefixState_cell (s : RoughArrayState n (Rest → RoughPin)) (i : Slot (n := n))
    (j : ℕ) (hj : j ≤ i.val) :
    (L.prefixState B g h0 z s j).1 i = s.1 i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < n + 1 := by have := i.isLt; omega
    rw [L.prefixState_step B g h0 z s hj']
    change Function.update _ (⟨j,hj'⟩ : Slot (n := n)) _ i = _
    have he : i ≠ (⟨j,hj'⟩ : Slot (n := n)) := by
      intro he
      have hh := congrArg Fin.val he
      change i.val = j at hh
      omega
    rw [Function.update_of_ne he]
    exact ih (by omega)

theorem prefixState_rest (s : RoughArrayState n (Rest → RoughPin)) (j : ℕ) (hj : j ≤ n + 1) :
    (L.prefixState B g h0 z s j).2 = s.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < n + 1 := Nat.lt_of_succ_le hj
    rw [L.prefixState_step B g h0 z s hj']
    exact ih hj'.le

/-- At step i the upstream phase for that cut equals the phase computed
from the original pin array. The previously discarded stretches are
disjoint from this cut's source vertex. -/
theorem prefixState_upstream (s : RoughArrayState n (Rest → RoughPin)) (i : Slot (n := n)) :
    let p := L.prefixState B g h0 z s i.val
    (L.stage B g h0 z i).upstream (RoughGoodCutData.split i p).2 =
      B.transport (g.integrable (L.source i)) ⟨0,h0⟩
        (L.vertexPhase B g h0 z ∅ s (L.source i))
        (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1.1) := by
  dsimp only [stage, upstream]
  rw [L.upstream_scratch B g h0 z]
  have hret (j : Slot (n := n)) :
      L.source i ∉ (L.cut j).segment.discarded (L.cut j).first (L.cut j).second := by
    rintro ⟨k,hk,hkj,he⟩
    by_cases hji : j = i
    · subst j
      have h := congrArg (U.dist root) he
      change U.dist root ((L.cut i).segment.walk.getVert k) =
        U.dist root ((L.cut i).segment.walk.getVert (L.cut i).first.val) at h
      rw [(L.cut i).segment.walk_root_depth (by have := (L.cut i).second.isLt; omega),
        (L.cut i).segment.walk_root_depth (by have := (L.cut i).first.isLt; omega)] at h
      omega
    · exact (Finset.disjoint_left.mp (L.disjoint j i hji))
        (List.mem_toFinset.mpr (he ▸ (L.cut j).segment.walk.getVert_mem_support k))
        (List.mem_toFinset.mpr ((L.cut i).segment.walk.getVert_mem_support _))
  have hp := L.prefixState_retains B g h0 z s (L.source i) hret i.val i.isLt.le
  change L.vertexPhase B g h0 z (before i) (L.prefixState B g h0 z s i.val) (L.source i) =
    L.vertexPhase B g h0 z ∅ s (L.source i) at hp
  rw [hp]
  change (B.flow h0 (g.integrable (L.source i))).atPhase
    (L.vertexPhase B g h0 z ∅ s (L.source i))
    (projIcc a b (h0.1.trans h0.2) ((L.prefixState B g h0 z s i.val).1 i).2.1.1) = _
  rw [L.prefixState_cell B g h0 z s i i.val le_rfl]
  rfl

/-- A nontrivial bridge is a remaining pin, distinct from every
selected ordinary velocity coordinate. -/
theorem middlePin_index (i : Slot (n := n))
    (hadj : (L.cut i).second.val ≠ (L.cut i).first.val + 1) :
    ∃ v : Rest, L.index.symm
      ((L.cut i).segment.walk.getVert ((L.cut i).first.val + 2)) = .inr v := by
  let c := L.cut i
  let v := c.segment.walk.getVert (c.first.val + 2)
  have hgap : c.second.val = c.first.val + 2 := by
    have hle : c.second.val ≤ c.first.val + 2 := L.gap i
    have hlt : c.first.val < c.second.val := c.ordered
    change c.second.val ≠ c.first.val + 1 at hadj
    omega
  have avoid (j : Slot (n := n)) (l : Fin 4)
      (hl : l = (L.cut j).first ∨ l = (L.cut j).second) :
      v ≠ (L.cut j).segment.child l := by
    intro he
    by_cases hij : i = j
    · subst j
      have hh := congrArg (U.dist root) he
      change U.dist root (c.segment.walk.getVert (c.first.val + 2)) =
        U.dist root (c.segment.walk.getVert (l.val + 1)) at hh
      rw [c.segment.walk_root_depth (by have := c.second.isLt; omega),
        c.segment.walk_root_depth (by have := l.isLt; omega)] at hh
      rcases hl with rfl | rfl
      · change U.dist root c.segment.first + (c.first.val + 2) =
          U.dist root c.segment.first + (c.first.val + 1) at hh
        omega
      · change U.dist root c.segment.first + (c.first.val + 2) =
          U.dist root c.segment.first + (c.second.val + 1) at hh
        omega
    · exact (Finset.disjoint_left.mp (L.disjoint i j hij))
        (List.mem_toFinset.mpr (c.segment.walk.getVert_mem_support _))
        (List.mem_toFinset.mpr (he ▸ (L.cut j).segment.child_mem l))
  cases h : L.index.symm v with
  | inr w => exact ⟨w,rfl⟩
  | inl j =>
    have he := L.index.symm_apply_eq.mp h
    cases j with
    | inl j =>
      rw [L.first_eq] at he
      exact (avoid j _ (Or.inl rfl) he).elim
    | inr j =>
      rw [L.second_eq] at he
      exact (avoid j _ (Or.inr rfl) he).elim

/-- The bridge used at a stage is read from the original pin array. -/
theorem prefixState_bridge (s : RoughArrayState n (Rest → RoughPin)) (i : Slot (n := n)) :
    L.middlePin i (RoughGoodCutData.split i (L.prefixState B g h0 z s i.val)).2 =
      if (L.cut i).second.val = (L.cut i).first.val + 1 then (0,0,0)
      else roughDecodePins L.index ∅ s
        ((L.cut i).segment.walk.getVert ((L.cut i).first.val + 2)) := by
  by_cases h : (L.cut i).second.val = (L.cut i).first.val + 1
  · simp [middlePin,h]
  · obtain ⟨v,hv⟩ := L.middlePin_index i h
    simp only [middlePin, ite_eq_right h, roughDecodePins, hv]
    change (L.prefixState B g h0 z s i.val).2 v = s.2 v
    rw [L.prefixState_rest B g h0 z s i.val i.isLt.le]

def originalBridgePin (s : RoughArrayState n (Rest → RoughPin)) (i : Slot (n := n)) :
    RoughPin :=
  if (L.cut i).second.val = (L.cut i).first.val + 1 then (0,0,0)
  else roughDecodePins L.index ∅ s
    ((L.cut i).segment.walk.getVert ((L.cut i).first.val + 2))

noncomputable def cutFrom (i : Slot (n := n)) (c : RoughCutCell) (m : RoughPin)
    (w : PhasePoint) : RoughActualCut B a b :=
  let t₁ := projIcc a b (h0.1.trans h0.2) c.2.1.1
  let tₘ := projIcc a b (h0.1.trans h0.2) m.1
  ⟨t₁, t₁.property, (w.1 + c.2.1.2,w.2), tₘ, tₘ.property, m.2,
    g.force (L.index (.inl (.inl i))), g.integrable _,
    g.force (L.bridgeVertex i), g.integrable _, c.2.2.2,
    g.force (L.index (.inl (.inr i))), g.integrable _⟩

/-- Evaluate the cut data in the original forest before any replacements. -/
noncomputable def originalCut (s : RoughArrayState n (Rest → RoughPin)) (i : Slot (n := n)) :
    RoughActualCut B a b :=
  L.cutFrom B g h0 i (s.1 i) (L.originalBridgePin s i)
    (B.transport (g.integrable (L.source i)) ⟨0,h0⟩
      (L.vertexPhase B g h0 z ∅ s (L.source i))
      (projIcc a b (h0.1.trans h0.2) (s.1 i).2.1.1))

set_option maxHeartbeats 2000000 in
theorem prefixState_actual (s : RoughArrayState n (Rest → RoughPin)) (i : Slot (n := n)) :
    let D := L.stage B g h0 z i
    let p := RoughGoodCutData.split i (L.prefixState B g h0 z s i.val)
    D.actual B p.2 = L.originalCut B g h0 z s i := by
  let ps := L.prefixState B g h0 z s i.val
  let p := RoughGoodCutData.split i ps
  change L.cutFrom B g h0 i (ps.1 i) (L.middlePin i p.2)
    ((L.stage B g h0 z i).upstream p.2) = _
  rw [L.prefixState_upstream B g h0 z s i]
  have hm : L.middlePin i p.2 = L.originalBridgePin s i := L.prefixState_bridge B g h0 z s i
  rw [hm, L.prefixState_cell B g h0 z s i i.val le_rfl]
  rfl

/-- Goodness of this velocity pair is a predicate of the original
array, with the Jacobian and phase evaluated on the original cut. -/
noncomputable def originalGoodAt (R δ : ℝ) (Q : Set PhasePoint)
    (s : RoughArrayState n (Rest → RoughPin)) (i : Slot (n := n)) : Prop :=
  let c := s.1 i
  let t₂ := projIcc a b (h0.1.trans h0.2) c.2.2.1
  let C := L.originalCut B g h0 z s i
  δ ≤ ‖c.1.1‖ ∧ δ ≤ ‖c.1.2‖ ∧ ‖c.1.1‖ ≤ R ∧
    ¬ (∃ x : R3, x ≠ 0 ∧
      ‖fderiv ℝ (fun u => (C.parent u t₂).1) c.1.1 x‖ ≤ δ * ‖x‖) ∧
    C.cut t₂.property c.1 ∈ Q

set_option maxHeartbeats 2000000 in
theorem prefixState_retained_iff (R δ : ℝ) (Q : Set PhasePoint)
    (s : RoughArrayState n (Rest → RoughPin)) (i : Slot (n := n)) :
    L.prefixState B g h0 z s i.val ∈ RoughGoodCutData.retained B (L.stage B g h0 z) R δ Q i ↔
      L.originalGoodAt B g h0 z R δ Q s i := by
  let D := L.stage B g h0 z i
  let ps := L.prefixState B g h0 z s i.val
  let p := RoughGoodCutData.split i ps
  have hc : D.actual B p.2 = L.originalCut B g h0 z s i := L.prefixState_actual B g h0 z s i
  have ht : D.t₂ p.2 = projIcc a b (h0.1.trans h0.2) (s.1 i).2.2.1 := by
    change projIcc a b (h0.1.trans h0.2) (ps.1 i).2.2.1 = _
    rw [L.prefixState_cell B g h0 z s i i.val le_rfl]
  change p ∈ D.good B R δ Q ↔ _
  unfold RoughGoodCutData.good RoughGoodCutData.parentPosition RoughGoodCutData.image originalGoodAt
  simp only [Set.mem_ofPred_eq, hc, ht]
  change δ ≤ ‖(ps.1 i).1.1‖ ∧ _ ↔ _
  dsimp only [p, RoughGoodCutData.split]
  rw [L.prefixState_cell B g h0 z s i i.val le_rfl]

end RoughCutLayout
end CoulombR3.Section2
