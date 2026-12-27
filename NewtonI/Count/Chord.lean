import NewtonI.Count.Rule
import NewtonI.Tree.Branch
import CoulombR3.Section3.PlainIntersection
import CoulombR3.Section3.PlainBook

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Count
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting Reduction NewtonI.Physical
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 2500
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → PhasePoint} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V} {err : ℝ}

open NewtonI.Particles Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
set_option maxRecDepth 4500
set_option synthInstance.maxSize 8192
variable {U : Cover.Family} {P Q : Trial U}
  {bg : Physical.Background} {C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full U.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}

lemma high (a : Script P bg p l) (f : Frame p q) :
    FirstEquality.High H.coe q.tree (P.eventW ∘ embedEdge H) (P.N^zeta bg) := by
  have g := (a.ledger (u:=fun _ => 0) (t₀:=fun _ => 0)).1
  intro x d u v h b no
  have out : s(u,v) ∈ covered l := by
    rw [a.covered,List.mem_toFinset]
    by_contra z
    have y : p.U ≤ q.tree := by rw [← f.forest]; exact f.below
    exact no (y (deleteEdges_adj.mpr ⟨h,z⟩))
  have small (j : ℕ) (hj : j < l.length) :
      (pinRates P bg p).lo j ≤ P.N^zeta bg ∧ (pinRates P bg p).hi j ≤ P.N^zeta bg := by
    have k := PinLedger.slot_count ((hj.trans_le a.short).trans a.valid.2.2.2.2.2.1)
    obtain ⟨lo,_,_,_,hi,_⟩ := (pinLimits bg).tests p.i a.valid.1 j k
    change P.N ^ (-pinA bg p.i j) ≤ P.N^zeta bg ∧ P.N ^ pinB bg p.i j ≤ P.N^zeta bg
    unfold zeta
    exact ⟨Real.rpow_le_rpow_of_exponent_le P.one (by linarith [lam_pos bg]),
      Real.rpow_le_rpow_of_exponent_le P.one (by linarith [lam_pos bg])⟩
  obtain ⟨j,C,t,_,k⟩ := group_of_high g out (d.trans b) small
  apply CoulombR3.Section3.Coordinates.around t.loop t.mem
  intro i j m ne
  have y : p.U ≤ q.tree := by rw [← f.forest]; exact f.below
  have u₀ := a.valid.2.2.2.2.2.2.2.2.2.2.2.1
  have e : q.tree.Adj i j := edgeSet_mono y (u₀ (k (Finset.mem_erase.mpr ⟨ne,m⟩)))
  exact (show (above q.tree (P.eventW ∘ embedEdge H) x).Adj i j from
    ⟨e,b.trans_le (t.least _ m)⟩).reachable

theorem l_chordfactor (a : Script P bg p l) (f : Frame p q) :
    let w := P.eventW
    let J := Reduction.edges H \ retained H q.tree
    capFactor (P.N^zeta bg) w H * (∏ e ∈ J, w e) = (∏ e ∈ J, min (w e) (P.N^zeta bg)) ∧
    capFactor (P.N^zeta bg) w H * (∏ e ∈ J, w e) ≤ P.N^(zeta bg * (J.card:ℝ)) := by
  have h := high a f
  have np := zero_lt_one.trans_le P.one
  have ac := (f.isTree a.valid).isAcyclic
  exact ⟨h.product f.within ac (Real.rpow_pos_of_pos np _) (fun e _ => (P.event_pos e).le),
    h.cost f.within ac np (fun e _ => (P.event_pos e).le)⟩


theorem l_inside (a : Script P bg p l) (f : Frame p q) (J : H.coe.Subgraph)
    (reach : ∀ i ∈ J.verts, ∀ j ∈ J.verts, (q.tree ⊓ J.spanningCoe).Reachable i j) :
    let w := P.eventW
    let I := J.map H.hom
    let X := Reduction.edges I \ (retained H q.tree ∩ Reduction.edges I)
    capFactor (P.N^zeta bg) w I * (∏ e ∈ X, w e) = (∏ e ∈ X, min (w e) (P.N^zeta bg)) ∧
    capFactor (P.N^zeta bg) w I * (∏ e ∈ X, w e) ≤ P.N^(zeta bg * (X.card:ℝ)) := by
  have t := (high a f).inside (f.isTree a.valid) (Real.rpow_pos_of_pos P.nn _)
    (fun e _ => (P.event_pos e).le) reach
  refine ⟨t,?_⟩
  rw [t,Real.rpow_mul P.nn.le,Real.rpow_natCast,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun e _ => le_min (P.event_pos e).le (Real.rpow_nonneg P.nn.le _))
    (fun _ _ => min_le_right _ _)

theorem cancelA (a : Script P bg p l) (f : Frame p q) (J : H.coe.Subgraph)
    (reach : ∀ i ∈ J.verts, ∀ j ∈ J.verts, (q.tree ⊓ J.spanningCoe).Reachable i j) :
    let w := P.eventW
    let X := Reduction.edges (J.map H.hom)
    let T := retained H q.tree
    capFactor (P.N^zeta bg) w H * (∏ e ∈ Reduction.edges H \ T, w e) /
      (capFactor (P.N^zeta bg) w (J.map H.hom) * (∏ e ∈ X, w e)) =
      (∏ e ∈ Reduction.edges H \ (T ∪ X), min (w e) (P.N^zeta bg)) * ∏ e ∈ T ∩ X, (w e)⁻¹ :=
  (high a f).quotient f.within (f.isTree a.valid) P.nn (fun e _ => (P.event_pos e).le)
    reach (fun e _ => P.event_pos e)
end
end NewtonI.Count
