import CoulombR3.Section2.RoughCutArray

/-! Reconstruct a pinned forest from the current pin array. The cut
metadata survives every replacement. -/

open Set SimpleGraph MeasureTheory

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Frozen vertex forcing, with the pin assigning a child phase at its
anchor time. -/
structure RoughVertexForces (V : Type*) (a b : ℝ) where
  force : V → ℝ → R3
  integrable : ∀ v, IntegrableOn (force v) (Icc a b)

noncomputable def RoughVertexForces.pin {a b : ℝ} (g : RoughVertexForces V a b)
    (h0 : 0 ∈ Icc a b) (parent child : V) (p : RoughPin) : RoughFrozenPin a b :=
  let t := projIcc a b (h0.1.trans h0.2) p.1
  ⟨t,t.property,p.2,g.force parent,g.force child,g.integrable parent,g.integrable child⟩

set_option maxHeartbeats 900000 in
theorem RoughVertexForces.pin_transport_measurable {a b : ℝ} (g : RoughVertexForces V a b)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) (parent child : V) :
    Measurable (fun p : RoughPin × PhasePoint => (g.pin h0 parent child p.1).transport B h0 p.2) := by
  let t (p : RoughPin × PhasePoint) := projIcc a b (h0.1.trans h0.2) p.1.1
  let zero : Icc a b := ⟨0,h0⟩
  have ht : Measurable t := continuous_projIcc.measurable.comp measurable_fst.fst
  have hu := (B.continuous_transport (g.integrable parent)).measurable.comp
    ((measurable_const (a := zero)).prodMk (measurable_snd.prodMk ht))
  have hoff : Measurable (fun p : RoughPin × PhasePoint => p.1.2) := measurable_fst.snd
  have hm := (B.continuous_transport (g.integrable child)).measurable.comp
    (ht.prodMk ((hu.add hoff).prodMk (measurable_const (a := zero))))
  exact hm

/-- The parent relation is static at a given stage. A cut child has no
parent and is initialized from its root coordinate. -/
noncomputable def roughArrayForest {a b : ℝ}
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g : RoughVertexForces V a b) (h0 : 0 ∈ Icc a b) (detached : Finset V)
    (p : V → RoughPin) : RoughRootedForest V a b where
  parent v := if v ∈ detached then none else
    if h : 0 < U.dist root v then
      let u := treeParent U hU root v h
      some (u, g.pin h0 u v (p v))
    else none
  depth := U.dist root
  parent_lt := by
    intro v w pin h
    split at h
    · contradiction
    · split at h
      · next hp =>
        have he := (Prod.mk.inj (Option.some.inj h)).1
        subst w
        exact Nat.lt_of_succ_le (treeParent_spec U hU root v hp).2.le
      · contradiction

/-- Measurability of the actual vertex phase under simultaneous pin
variation and measurable root phase assignment. -/
theorem roughArrayForest_phase_measurable {a b : ℝ} {Y : Type*} [MeasurableSpace Y]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g : RoughVertexForces V a b) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (detached : Finset V) (pin : Y → V → RoughPin) (α : Y → V → PhasePoint)
    (hpin : ∀ v, Measurable (fun y => pin y v)) (hα : ∀ v, Measurable (fun y => α y v))
    (v : V) :
    Measurable (fun y => (roughArrayForest U hU root g h0 detached (pin y)).vertexPhase B h0 (α y) v) := by
  by_cases hd : v ∈ detached
  · have he (y : Y) : (roughArrayForest U hU root g h0 detached (pin y)).vertexPhase B h0 (α y) v =
        α y v := by rw [RoughRootedForest.vertexPhase_parent]; simp [roughArrayForest, hd]
    simpa only [he] using hα v
  · by_cases hv : 0 < U.dist root v
    · let p := treeParent U hU root v hv
      have hrec := roughArrayForest_phase_measurable U hU root g B h0 detached pin α hpin hα p
      have he (y : Y) : (roughArrayForest U hU root g h0 detached (pin y)).vertexPhase B h0 (α y) v =
          (g.pin h0 p v (pin y v)).transport B h0
            ((roughArrayForest U hU root g h0 detached (pin y)).vertexPhase B h0 (α y) p) := by
        rw [RoughRootedForest.vertexPhase_parent]
        simp [roughArrayForest, hd, hv, p]
      have hh := (g.pin_transport_measurable B h0 p v).comp ((hpin v).prodMk hrec)
      change Measurable (fun y => (g.pin h0 p v (pin y v)).transport B h0
        ((roughArrayForest U hU root g h0 detached (pin y)).vertexPhase B h0 (α y) p)) at hh
      simpa only [he] using hh
    · have he (y : Y) : (roughArrayForest U hU root g h0 detached (pin y)).vertexPhase B h0 (α y) v =
          α y v := by rw [RoughRootedForest.vertexPhase_parent]; simp [roughArrayForest, hd, hv]
      simpa only [he] using hα v
termination_by U.dist root v
decreasing_by exact Nat.lt_of_succ_le (treeParent_spec U hU root v hv).2.le

/-- The ancestor-dependence statement also holds after detachment.
Only root values and incoming pins on the surviving prefix are used. -/
theorem roughArrayForest_ancestor {a b : ℝ}
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (g : RoughVertexForces V a b) (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (detached : Finset V) (p q : V → RoughPin) (α β : V → PhasePoint) (v : V)
    (hp : ∀ w ∈ (treePath U hU root v).support, p w = q w)
    (ha : ∀ w ∈ (treePath U hU root v).support, α w = β w) :
    (roughArrayForest U hU root g h0 detached p).vertexPhase B h0 α v =
    (roughArrayForest U hU root g h0 detached q).vertexPhase B h0 β v := by
  rw [RoughRootedForest.vertexPhase_parent, RoughRootedForest.vertexPhase_parent]
  by_cases hd : v ∈ detached
  · simpa [roughArrayForest, hd] using ha v (treePath U hU root v).end_mem_support
  · by_cases hv : 0 < U.dist root v
    · let u := treeParent U hU root v hv
      simp only [roughArrayForest, hd, hv, if_false, dite_true]
      rw [hp v (treePath U hU root v).end_mem_support]
      apply congrArg ((g.pin h0 u v (q v)).transport B h0)
      exact roughArrayForest_ancestor U hU root g B h0 detached p q α β u
        (fun w hw => hp w (rough_parent_path_subset U hU hv hw))
        (fun w hw => ha w (rough_parent_path_subset U hU hv hw))
    · simpa [roughArrayForest, hd, hv] using ha v (treePath U hU root v).end_mem_support
termination_by U.dist root v
decreasing_by exact Nat.lt_of_succ_le (treeParent_spec U hU root v hv).2.le

/-- A child on an oriented segment is evaluated by its entering pin,
unless that child has already been detached. -/
theorem roughArrayForest_segment_step {a b : ℝ}
    {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
    (S : RoughOutwardFour U hU root) (k : Fin 4) (g : RoughVertexForces V a b)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) (detached : Finset V)
    (p : V → RoughPin) (α : V → PhasePoint) (hnot : S.child k ∉ detached) :
    let F := roughArrayForest U hU root g h0 detached p
    F.vertexPhase B h0 α (S.child k) =
      (g.pin h0 (S.walk.getVert k.val) (S.child k) (p (S.child k))).transport B h0
        (F.vertexPhase B h0 α (S.walk.getVert k.val)) := by
  have hdep := S.walk_root_depth (k := k.val) (by omega)
  have hdep' := S.walk_root_depth (k := k.val + 1) (by omega)
  have hv : 0 < U.dist root (S.child k) := by
    change 0 < U.dist root (S.walk.getVert (k.val + 1))
    omega
  have he : treeParent U hU root (S.child k) hv = S.walk.getVert k.val := by
    apply (exists_unique_treeParent U hU root (S.child k) hv).unique
      (treeParent_spec U hU root (S.child k) hv)
    refine ⟨(S.walk.adj_getVert_succ (by rw [S.length_eq]; exact k.isLt)).symm, ?_⟩
    change U.dist root (S.walk.getVert k.val) + 1 = U.dist root (S.walk.getVert (k.val + 1))
    omega
  dsimp only
  rw [RoughRootedForest.vertexPhase_parent]
  simp only [roughArrayForest, hnot, hv, if_false, dite_true, he]

/-- Decode pins from a partially changed array. Processed velocities
are unused placeholders, since their first child has been discarded
and their second child is now a root. -/
def roughDecodePins {κ Rest : Type*} [DecidableEq κ] (e : (κ ⊕ κ) ⊕ Rest ≃ V)
    (done : Finset κ) (p : (κ → RoughCutCell) × (Rest → RoughPin)) (v : V) : RoughPin :=
  match e.symm v with
  | .inl (.inl i) => ((p.1 i).2.1.1, (p.1 i).2.1.2, if i ∈ done then 0 else (p.1 i).1.1)
  | .inl (.inr i) => ((p.1 i).2.2.1, (p.1 i).2.2.2, if i ∈ done then 0 else (p.1 i).1.2)
  | .inr j => p.2 j

theorem roughDecodePins_measurable {κ Rest : Type*} [DecidableEq κ]
    (e : (κ ⊕ κ) ⊕ Rest ≃ V) (done : Finset κ) (v : V) :
    Measurable (fun p : (κ → RoughCutCell) × (Rest → RoughPin) => roughDecodePins e done p v) := by
  unfold roughDecodePins
  split
  · rename_i i _
    have hm := (measurable_pi_apply i).comp
      (measurable_fst : Measurable (Prod.fst : (κ → RoughCutCell) × (Rest → RoughPin) → _))
    by_cases h : i ∈ done
    · simp only [h, ↓reduceIte]
      exact hm.snd.fst.fst.prodMk (hm.snd.fst.snd.prodMk measurable_const)
    · simp only [h, ↓reduceIte]
      exact hm.snd.fst.fst.prodMk (hm.snd.fst.snd.prodMk hm.fst.fst)
  · rename_i i _
    have hm := (measurable_pi_apply i).comp
      (measurable_fst : Measurable (Prod.fst : (κ → RoughCutCell) × (Rest → RoughPin) → _))
    by_cases h : i ∈ done
    · simp only [h, ↓reduceIte]
      exact hm.snd.snd.fst.prodMk (hm.snd.snd.snd.prodMk measurable_const)
    · simp only [h, ↓reduceIte]
      exact hm.snd.snd.fst.prodMk (hm.snd.snd.snd.prodMk hm.fst.snd)
  · exact (measurable_pi_apply _).comp measurable_snd

theorem roughDecodePins_initial {κ Rest : Type*} [DecidableEq κ]
    (e : (κ ⊕ κ) ⊕ Rest ≃ V) (p : V → RoughPin) :
    roughDecodePins e ∅ (roughReadPinPairs e p) = p := by
  funext v
  generalize h : e.symm v = w
  have hv : e w = v := by rw [← h, e.apply_symm_apply]
  cases w with
  | inl j =>
    cases j with
    | inl i => simp [roughDecodePins, h, roughReadPinPairs, roughCutCoordinates, hv]
    | inr i => simp [roughDecodePins, h, roughReadPinPairs, roughCutCoordinates, hv]
  | inr j => simp [roughDecodePins, h, roughReadPinPairs, hv]

end CoulombR3.Section2
