import CoulombR3.Section3.CoordinatesList
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

open Replay CoulombR3.Section3.Coordinates.Tree Reduction.Blocks
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}

variable {b₀ : ℝ} {I : Full n} {J : H.coe.Subgraph} {η : ℝ}

variable {c : Order H} {X : List (Sym2 H.verts)}

theorem plain_trace (a : w.Assets B A b₀ k i H hn hc)
    (nd : X.Nodup) (cnt : X.length < 2*w.g)
    (sub : w.blk H hn hc i ≤ H.coe.deleteEdges {e | e ∈ X})
    (ac : (H.coe.deleteEdges {e | e ∈ X}).IsAcyclic)
    (ass : Assignment (H.coe.deleteEdges {e | e ∈ X}) z)
    (s : Sealed H.coe (w.blk H hn hc i) (cost B A H hn hc) (PinMoment.clocks B A H hn hc)
      P.N (w.aCut P i) (w.bCut P i) (w.lo i) 0 X z) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.omitted = X.toFinset ∧
        c.π.middle = none ∧ c.π.inside = [] ∧ c.z = z := by
  let R := w.blk H hn hc i
  let F := H.coe.deleteEdges {e | e ∈ X}
  let L := gauge F R z (fun _ => 0) (fun _ => 0)
  have t : Basis L F R z (fun _ => 0) (fun _ => 0) :=
    basis ac ass sub a.limits.mt _ _
  obtain ⟨l,h,m,n⟩ := from_sealed (chart_id R) t.rooted a.limits
    (direct w B A k i H F hn hc) s nd (by omega) (row_id t.toDirected)
  let c : Order H := ⟨⟨l,none,[]⟩,R,z⟩
  have eq : c.π.omitted = X.toFinset := by simp [c,Plan.omitted,Plan.core,m]
  have f : c.forest = F := forest_eq _ eq
  have good := Order.sound w c ac ass sub a.limits.mt rfl eq
    (fun e v => (sealed_mem s e v).1) cnt.le
    (by simp [c,Plan.count]; omega) (by simp [c])
  refine ⟨c,⟨good,rfl,?_⟩,eq,rfl,rfl,rfl⟩
  constructor
  · unfold Order.blank
    rw [f]
    rw [show c.π.core = ∅ by simp [c,Plan.core]]
    rw [Nat.zero_add] at h
    exact h
  · exact .nil _

theorem Assets.plain (a : w.Assets B A b₀ k i H hn hc) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.middle = none ∧ c.π.inside = [] ∧
      ∃ X, X.Nodup ∧ c.π.omitted = X.toFinset ∧ (restoreBridges H.coe X).IsTree := by
  obtain ⟨Y,rfl,_,⟨X,d,l,sub,ac,tree,z,b,s⟩,_⟩ := a.reduce
  obtain ⟨c,g,m,u,v,_⟩ := plain_trace a d l sub ac b s
  exact ⟨c,g,u,v,X,d,m,tree⟩

end Range

end
end CoulombR3.Section3.Coordinates
