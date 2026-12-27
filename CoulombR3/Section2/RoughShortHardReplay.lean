import CoulombR3.Section2.RoughShortHardBranches
import CoulombR3.Section2.RoughShortDependency

open Set SimpleGraph MeasureTheory

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1300000 in
/-- A force change confined to a hard pin and the two incident
vertices fixes every orbit whose root path avoids those vertices. -/
theorem rough_hard_change_off_ancestors {a b : ℝ}
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (g₁ g₂ : RoughVertexForces V a b) (p q : V → RoughPin) (α : V → PhasePoint)
    (v : V) (t : ℝ)
    (hp : ∀ w ∈ (treePath U hU root v).support, p w = q w)
    (hg : ∀ w ∈ (treePath U hU root v).support, g₁.force w = g₂.force w) :
    (roughArrayForest U hU root g₁ h0 ∅ p).vertexAt B h0 (g₁.integrable v) α v t =
      (roughArrayForest U hU root g₂ h0 ∅ q).vertexAt B h0 (g₂.integrable v) α v t := by
  have hphase := roughArrayForest_ancestor_forces U hU root g₁ g₂ B h0 ∅ p q α v hp hg
  unfold RoughRootedForest.vertexAt
  rw [hphase]
  have hflow {F G : ℝ → R3} (h : F = G) (hF : IntegrableOn F (Icc a b))
      (hG : IntegrableOn G (Icc a b)) (x : PhasePoint) :
      (B.flow h0 hF).atPhase x t = (B.flow h0 hG).atPhase x t := by
    subst G
    rfl
  exact hflow (hg v (treePath U hU root v).end_mem_support) (g₁.integrable v) (g₂.integrable v) _

set_option maxHeartbeats 2000000 in
/-- Replay the hard child after varying its pin. Its parent's entry
phase at the preceding ordinary pin is frozen by the actual ancestry
condition. This identifies the two forced legs under rotation. -/
theorem rough_hard_replay_from_predecessor {a b : ℝ}
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (g g₀ : RoughVertexForces V a b) (base : V → RoughPin) (α : V → PhasePoint)
    {v w : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (force : ℝ → R3) (hi : IntegrableOn force (Icc a b))
    (hForceV : g.force v = fun t => -force t) (hForceW : g.force w = force)
    (hFreeze : ∀ y ∈ (treePath U hU root (treeParent U hU root v hv)).support,
      g.force y = g₀.force y)
    (hOutside : w ∉ (treePath U hU root (treeParent U hU root v hv)).support)
    {τ t : ℝ} (hτ : τ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs : (base v).1 ∈ Icc a b) (x u : R3) :
    let F := roughArrayForest U hU root g h0 ∅ (Function.update base w (τ,x,u))
    let F₀ := roughArrayForest U hU root g₀ h0 ∅ base
    let s := (base v).1
    let j := treeParent U hU root v hv
    let q := F₀.vertexAt B h0 (g₀.integrable j) α j s + (base v).2
    let ent := (B.flow hs hi.neg).atPhase q τ
    F.vertexAt B h0 (g.integrable w) α w t =
      (B.flow hτ hi).atPhase (ent + (x,u)) t := by
  intro F F₀ s j q ent
  let p := Function.update base w (τ,x,u)
  have hne : v ≠ w := by
    intro hh
    have hd := (treeParent_spec U hU root w hw).2
    rw [hparent,hh] at hd
    omega
  have hentry (r : ℝ) :
      F.vertexAt B h0 (g.integrable j) α j r = F₀.vertexAt B h0 (g₀.integrable j) α j r :=
    rough_hard_change_off_ancestors U hU root B h0 g g₀ p base α j r
      (fun y hy => Function.update_of_ne (by rintro rfl; exact hOutside hy) ..) hFreeze
  have hpw : p w = (τ,x,u) := Function.update_self ..
  have hpv : p v = (s,(base v).2.1,(base v).2.2) := Function.update_of_ne hne _ _
  have hcongr {f f' : ℝ → R3} (hf : f = f') {r : ℝ} (hr : r ∈ Icc a b)
      (hf₁ : IntegrableOn f (Icc a b)) (hf₂ : IntegrableOn f' (Icc a b))
      (z : PhasePoint) (t' : ℝ) :
      (B.flow hr hf₁).atPhase z t' = (B.flow hr hf₂).atPhase z t' := by
    subst f'
    rfl
  change (roughArrayForest U hU root g h0 ∅ p).vertexAt B h0 (g.integrable w) α w t = _
  rw [roughArrayForest_child_at_raw U hU root g B h0 p α hw hτ ht x u hpw,hparent]
  rw [roughArrayForest_child_at_raw U hU root g B h0 p α hv hs hτ _ _ hpv,hentry s]
  rw [hcongr hForceV hs (g.integrable v) hi.neg,hcongr hForceW hτ (g.integrable w) hi]


set_option maxHeartbeats 1600000 in
/-- The same hard-pin variation followed by its actual terminal
successor. The final leg has the fixed successor force and pin offset. -/
theorem rough_hard_replay_through_successor {a b : ℝ}
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (g g₀ : RoughVertexForces V a b) (base : V → RoughPin) (α : V → PhasePoint)
    {v w z : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w) (hz : 0 < U.dist root z)
    (hparent : treeParent U hU root w hw = v)
    (hnext : treeParent U hU root z hz = w)
    (force : ℝ → R3) (hi : IntegrableOn force (Icc a b))
    (hForceV : g.force v = fun t => -force t) (hForceW : g.force w = force)
    (hForceZ : g.force z = g₀.force z)
    (hFreeze : ∀ y ∈ (treePath U hU root (treeParent U hU root v hv)).support,
      g.force y = g₀.force y)
    (hOutside : w ∉ (treePath U hU root (treeParent U hU root v hv)).support)
    {τ t : ℝ} (hτ : τ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs : (base v).1 ∈ Icc a b) (hm : (base z).1 ∈ Icc a b) (x u : R3) :
    let F := roughArrayForest U hU root g h0 ∅ (Function.update base w (τ,x,u))
    let F₀ := roughArrayForest U hU root g₀ h0 ∅ base
    let s := (base v).1
    let j := treeParent U hU root v hv
    let q := F₀.vertexAt B h0 (g₀.integrable j) α j s + (base v).2
    let entry := (B.flow hs hi.neg).atPhase q τ
    let child := (B.flow hτ hi).atPhase (entry + (x,u)) (base z).1
    F.vertexAt B h0 (g.integrable z) α z t =
      (B.flow hm (g₀.integrable z)).atPhase (child + (base z).2) t := by
  intro F F₀ s j q entry child
  let p := Function.update base w (τ,x,u)
  have hne : z ≠ w := by
    intro he
    have hd := (treeParent_spec U hU root z hz).2
    rw [hnext,he] at hd
    omega
  have hpz : p z = ((base z).1,(base z).2.1,(base z).2.2) := Function.update_of_ne hne _ _
  have hc : F.vertexAt B h0 (g.integrable w) α w (base z).1 = child :=
    rough_hard_replay_from_predecessor U hU root B h0 g g₀ base α hv hw hparent force hi
      hForceV hForceW hFreeze hOutside hτ hm hs x u
  change (roughArrayForest U hU root g h0 ∅ p).vertexAt B h0 (g.integrable z) α z t = _
  rw [roughArrayForest_child_at_raw U hU root g B h0 p α hz hm ht _ _ hpz,hnext]
  change (B.flow hm (g.integrable z)).atPhase
    (F.vertexAt B h0 (g.integrable w) α w (base z).1 + (base z).2) t = _
  rw [hc]
  have hflow {f f' : ℝ → R3} (h : f = f') (hf : IntegrableOn f (Icc a b))
      (hf' : IntegrableOn f' (Icc a b)) (q : PhasePoint) :
      (B.flow hm hf).atPhase q t = (B.flow hm hf').atPhase q t := by subst f'; rfl
  exact hflow hForceZ _ _ _

end CoulombR3.Section2
