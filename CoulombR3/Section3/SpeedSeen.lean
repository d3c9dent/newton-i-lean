import CoulombR3.Section3.SpeedShear
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {I₀ Y : Full n} {k₀ : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    {e f e₀ : Sym2 (Fin n)} {Λ : Sym2 (Fin n) → ℝ}
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))

variable (run : Specification.Ready r B U bM ε d Z D₀ A b₀ η θ k b n K)

namespace Bill
variable (bill : Bill a)
include vc run
lemma checked_capture (bound : ENNReal.ofReal (inverseTree a.q a.J
      (Section3.total B A (labels hn hc))) ≤ bill.price)
    (mem : ∀ t, (Seat.zero a).Lives B U bM d Z A k (b+1) hn hc t →
      Checked B A d P a.q (project a.q t) →
      ∀ z, (Seat.zero a).RelationAt P (project a.q t) z →
      focus a.J (TreeVolume.pack (project a.q t) z) ∈ bill.set) :
    (bill.test (Seat.zero a)).Captures B U bM d Z A k b hn hc 1 := by
  refine ⟨a.free,vc.free_ok b,Seat.unchanged ?_ ?_ ?_⟩
  · exact Pins.eligible_meas (run.tables.tab _ vc.1.phys) _ _ (vc.free_ok b).2.2
  · exact fun t m => Seat.original vc m (Nat.le_succ b)
  intro t h z rel
  have m := mem t (Seat.original vc h (Nat.le_succ b)) (check_original vc.2.1 h) z rel
  refine (raw_le vc run.tables.ap _ _ _).trans (bound.trans ?_)
  exact (Set.indicator_of_mem m (fun _ => bill.price)).symm.le
end Bill

def Illuminated (a : Route r H) (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) :=
  ∀ {u v : H.verts}, a.J.Adj u v → Seen B A P u v

lemma loss_floor {D : Full n} (p : 1 < (n:ℝ))
    (w : Sym2 (Fin n) → ℝ) (wp : ∀ i, 0 < w i)
    (ls : Reduction.loss n w D ≤ x) {i} (m : i ∈ D.edgeSet) :
    (n:ℝ)^(-x) ≤ w i := by
  have u : negContrib n w i ≤ Reduction.loss n w D :=
    Finset.single_le_sum (fun j _ => negContrib_nonneg n w j)
      ((Set.Finite.mem_toFinset _).mpr m)
  exact (Real.rpow_le_rpow_of_exponent_le p.le (neg_le_neg (u.trans ls))).trans
    ((rpow_neg_negContrib_le p w (wp _)).trans (min_le_right ..))

include vc in
lemma lit_by_loss (ap : 0 < A) (ls : Reduction.loss n (Section3.total B A (labels hn hc))
    (a.J.map H.hom) ≤ alpha0) : Illuminated a B A P := by
  intro u v e
  have m : s(u.val,v.val) ∈ (a.J.map H.hom).edgeSet := by
    change (a.J.map H.hom).Adj u.val v.val
    exact ⟨u,v,e,rfl,rfl⟩
  have p : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have wp : ∀ i, 0 < Section3.total B A (labels hn hc) i := by
    rw [weight_id ap vc.1]
    exact positive_request ap vc.1
  have c := loss_floor p _ wp ls m
  rw [Section3.total,price_eq hn hc B A (show u.val ≠ v.val from fun h => (a.J.adj_sub e).ne
    (Subtype.ext h))] at c
  exact c

lemma trace_edge {u v : a.J.verts} {j : Ed a.q}
    (m : OnPath a.tree u.val v.val j) : j.val ∈ a.J.edgeSet := by
  unfold OnPath at m
  rw [←map_twig a.tree a.twigs,Walk.edges_map] at m
  obtain ⟨e,h,rfl₁⟩ := List.mem_map.mp m
  rw [←rfl₁]
  have s := Walk.edges_subset_edgeSet _ h
  induction e using Sym2.ind with
  | _ y z => exact (show (twig a.q a.J).Adj y z from s).1

lemma illuminated_test {u v : a.J.verts} {v₀ : TreeVolume.Times a.q}
    (l : Illuminated a B A P) (ch : Checked B A d P a.q v₀)
    (j : a.J.coe.Adj u v) (t : ¬a.q.tree.Adj u.val v.val) :
    One B A d P a.turn v₀ a.tree u.val v.val := by
  refine ⟨a.J.adj_sub j,t,l j,fun _ k m => ⟨?_,ch k⟩⟩
  have p := trace_edge (a:=a) (u:=u) (v:=v) m
  rw [a.turn.names] at p
  exact l p

end
end CoulombR3.Section3.VelocityTest
