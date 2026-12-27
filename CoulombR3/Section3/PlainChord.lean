import CoulombR3.Section3.PlainIntersection
import CoulombR3.Section3.PlainBook
import CoulombR3.Section3.CoarseHeld
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

def weights (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (e : Sym2 (Fin n)) := Pins.weight B A (labels hn hc e)

lemma high_request (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) :
    High H.coe q.tree (weights B A hn hc ∘ embedEdge H) (P.N^r.ζ) := by
  have np : 1 ≤ P.N := by
    rw [(physical u.phys.first).size]
    exact_mod_cast (by omega : 1 ≤ n)
  exact reduction_high u.slot np u.permit s

lemma positive_request (ap : 0 < A) (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (e : Sym2 (Fin n)) : 0 < weights B A hn hc e := by
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 3 ≤ P.N := by rwa [(physical u.phys.first).size]
  refine lt_of_lt_of_eq ?_ (omega_weight u.phys.first np ap (labels hn hc e)).symm
  exact (Exterior.physical_weights u.phys.first nn ap (labels hn hc)).1 e

theorem lemma_3_13_chordfactor (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) :
    let w := weights B A hn hc
    let U := Reduction.edges H \ retained H q.tree
    capFactor (P.N^r.ζ) w H * (∏ e ∈ U, w e) = (∏ e ∈ U, min (w e) (P.N^r.ζ)) ∧
    capFactor (P.N^r.ζ) w H * (∏ e ∈ U, w e) ≤ P.N^(r.ζ * (U.card:ℝ)) := by
  have h := high_request u s
  exact ⟨h.product s.sub.2 s.tree.isAcyclic (Real.rpow_pos_of_pos P.hN _)
    (fun _ _ => measureReal_nonneg),
    h.cost s.sub.2 s.tree.isAcyclic P.hN (fun _ _ => measureReal_nonneg)⟩

lemma held_request (u : Request r B A ε D₀ Z b₀ k i hn hc (.specified J ξ cut))
    (s : Result r B A k i hn hc (.specified J ξ cut) q) :
    ∀ x ∈ J.verts, ∀ y ∈ J.verts, (q.tree ⊓ J.spanningCoe).Reachable x y := by
  have p : SeedInfo r B A b₀ k hn hc J cut := u.permit
  obtain ⟨I,η,_,done⟩ := p.done
  have con := (transfer_seed J r.ha done).2.2.2.1
  obtain ⟨X,Y,_,_,_,eq,_⟩ := s.info
  intro l hl v hv
  let f : J.coe →g J.spanningCoe := ⟨Subtype.val,fun h => h⟩
  have a : J.spanningCoe.Reachable l v := (con.coe.preconnected ⟨l,hl⟩ ⟨v,hv⟩).map f
  have lt : restoreBridges J.spanningCoe (Y.map (embedEdge J)) ≤ q.tree := eq.symm.le.trans inf_le_left
  have ac : (J.spanningCoe.deleteEdges {e | e ∈ Y.map (embedEdge J)}).IsAcyclic := by
    intro u p h
    have z := (survive _ _).trans lt
    exact s.tree.isAcyclic (p.mapLe z) (h.mapLe z)
  rw [eq]
  exact ((restoreBridges_isAcyclic_and_reachable _ _ ac).2 l v).mpr a
end
end CoulombR3.Section3.FirstEquality
