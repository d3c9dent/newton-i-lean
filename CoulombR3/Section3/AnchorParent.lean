import CoulombR3.Section3.AnchorFastBill
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

open Coordinates.Tree
def table (a : Route r H) (v : TreeVolume.Times a.q) :=
  (TreeVolume.scene a.q a.i v (fun _ => 0) a.F a.S).L
lemma basis_at (a : Route r H) (v : TreeVolume.Times a.q) :
    Basis (table a v) a.q.order.forest a.q.order.R a.q.order.z
      (putTimes a.q v) (setRoot a.q.order.blank a.q.order.R a.q.order.moves
        (putTimes a.q v) (fun _ => 0)) :=
  basis a.sound.ac a.sound.assign a.sound.sub a.sound.mt _ _

include vc in
lemma parent_internal {x y : H.verts} (mem : x ∈ a.J.verts)
    (par : (table a time₀).parent x = some y) :
    s(y,x) ∈ a.J.edgeSet := by
  obtain ⟨_,_,_,_,_,_,stay,path,_⟩ := vc.2.1.info
  have d := (basis_at a time₀).toDirected
  have t := d.adj par
  have l := d.ord _ _ par
  unfold ht at l
  rw [d.ass.2 _ _ t.reachable] at l
  obtain ⟨p,u,m⟩ := ((d.ass.1 x).symm.trans t.symm.reachable).exists_path_of_dist
  obtain ⟨q,v,r⟩ := (d.ass.1 x).symm.exists_path_of_dist
  rw [←m,←r] at l
  apply path _ _ (stay x x Reachable.rfl mem) mem q v
  rw [shorter d.ac t u v l,Walk.edges_concat,List.concat_eq_append]
  simp

lemma table_parent (a : Route r H) (v v' : TreeVolume.Times a.q) :
    (table a v).parent = (table a v').parent := rfl

end
end CoulombR3.Section3.Anchor
