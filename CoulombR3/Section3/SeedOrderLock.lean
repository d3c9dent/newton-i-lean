import CoulombR3.Section3.SeedWrite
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

variable {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

def LocalLock (c : Order H) (J : H.coe.Subgraph) : Prop :=
  DisjointGroups J c.forest c.π.outside ∧
  (∀ x ∈ J.verts, ∀ e, ¬Need c.blank c.R c.π.outside x e) ∧
  ∀ x ∈ J.verts, ∀ e, lock c.blank c.R c.moves x = some e → e ∈ J.edgeSet

variable (a₁ : w.Assets B A b₀ k i H hn hc) (s : w.SeedInfo B A b₀ k hn hc J p)
include a₁ s

theorem seed_order_locked
    (sub : w.blk H hn hc i ≤ leftOver J X Y)
    (ac : (leftOver J X Y).IsAcyclic) (ass : Assignment (leftOver J X Y) z)
    (lim : (removals J X Y).length ≤ 2*graphNullity H.coe) (steps : j + Y.length < 2*w.g)
    (log : PairedLog J (w.blk H hn hc i) o P₀ X Y p (cost B A H hn hc)
      (PinMoment.clocks B A H hn hc) P.N (w.aCut P i) (w.bCut P i) (w.lo i) j z zi) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.omitted = (removals J X Y).toFinset ∧
        c.π.middle = p.map (embedEdge J) ∧ c.z = z ∧ c.π.outside.length = j ∧
        covered c.π.outside = X.toFinset ∧ c.π.core = lift Subtype.val Y ∧ LocalLock c J := by
  let M₀ := w.blk H hn hc i
  let F := leftOver J X Y
  let L := gauge F M₀ z (fun _ => 0) (fun _ => 0)
  have b : Basis L F M₀ z (fun _ => 0) (fun _ => 0) :=
    basis ac ass sub a₁.limits.mt _ _
  obtain ⟨η,h⟩ := seed_end a₁ s F
  obtain ⟨π,u,lk⟩ := Replay.write_locked h log b.rooted b.toDirected (direct w B A k i H F hn hc) steps
  let c : Order H := ⟨π,M₀,z⟩
  have eq : c.π.omitted = (removals J X Y).toFinset := by
    change covered π.outside ∪ π.core = _
    rw [u.out,u.inn,removals,List.toFinset_append]
    rfl
  have f : c.forest = F := forest_eq _ eq
  have cnt : (removals J X Y).length ≤ 2*w.g :=
    lim.trans (Nat.mul_le_mul_left _ a₁.limits.rank.le)
  have lens : c.π.count ≤ 2*w.g := by
    change π.outside.length + π.inside.length ≤ _
    rw [u.pos]
    exact (Nat.add_le_add_left u.len j).trans steps.le
  have good := Order.sound w c ac ass sub a₁.limits.mt rfl eq
    (PairedLog.inc h log s.pr) cnt lens u.dis
  refine ⟨c,⟨good,rfl,?_⟩,eq,u.middle,rfl,u.pos,u.out,u.inn,?_⟩
  · constructor
    · unfold Order.blank; rw [f]; exact u.outer
    · unfold Order.blank; rw [f]; exact u.inner
  unfold LocalLock Order.blank
  rw [f]
  exact lk

end Range

end
end CoulombR3.Section3.Coordinates
