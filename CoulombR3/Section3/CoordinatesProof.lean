import CoulombR3.Section3.CoordinatesAssetProof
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

def price (w : Range) (B : ExtendedBackground) (A : ℝ) (k i : ℕ)
    (H : Full n) (F : SimpleGraph H.verts) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  rates B A (w.lo i) (w.hi i) H F hn hc k

lemma direct (w : Range) (B : ExtendedBackground) (A : ℝ) (k i : ℕ)
    (H : Full n) (F : SimpleGraph H.verts) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Export H.coe F id (cost B A H hn hc) (PinMoment.clocks B A H hn hc) P.N (w.lo i) k
      (w.price B A k i H F hn hc) := by
  refine ⟨by simp [price,rates,cost],?_⟩
  intro j e C m l h p s b
  simp only [Sym2.map_id]
  exact ⟨C,⟨m,l,h,fun f g a => (p _ g a).2,by rw [neg_mul]; exact s⟩,
    fun f g a => (p _ g a).1,b⟩

theorem Order.sound (w : Range) (c : Order H) (ac : F₀.IsAcyclic) (ass : Assignment F₀ c.z)
    (sub : c.R ≤ F₀) (mt : Matching c.R)
    (tree : F₀ = H.coe.deleteEdges {e | e ∈ X}) (list : c.π.omitted = X.toFinset)
    (inc : ∀ e ∈ X, e ∈ H.coe.edgeSet) (cnt : X.length ≤ 2*w.g)
    (steps : c.π.count ≤ 2*w.g)
    (one : ∀ e, c.π.middle = some e → e ∉ covered c.π.inside) :
    c.Sound w := by
  have eq : c.forest = F₀ := by
    rw [Order.forest,Plan.tree,list,tree]
    congr 1
    ext; simp
  refine ⟨by rwa [eq],by rwa [eq],by rwa [eq],mt,?_,one,?_,?_,?_⟩
  · rw [list,Finset.disjoint_left]
    intro e m h
    have k := edgeSet_mono sub (edges_iff.mp m)
    rw [tree,edgeSet_deleteEdges] at k
    exact k.2 (List.mem_toFinset.mp h)
  · rw [list]
    exact fun e m => edges_iff.mpr (inc _ (List.mem_toFinset.mp m))
  · rw [list]
    exact_mod_cast (List.toFinset_card_le (l:=X)).trans cnt
  · unfold Range.J Pins.Powers.count; omega

lemma forest_eq (π : Plan H.verts) (h : π.omitted = X.toFinset) :
    π.tree H.coe = H.coe.deleteEdges {e | e ∈ X} := by
  rw [Plan.tree,h]
  congr 1
  ext; simp

structure Generated (w : Range) (B : ExtendedBackground) (A : ℝ) (k i : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (c : Order H) : Prop where
  sound : c.Sound w
  pairs : c.R = w.blk H hn hc i
  record : c.Written (w.price B A k i H c.forest hn hc)

end Range

end
end CoulombR3.Section3.Coordinates
