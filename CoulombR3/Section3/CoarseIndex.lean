import CoulombR3.Section3.KickSpeed
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

open Kick
variable {z₂ : Phases (Ed q) × PhasePoint} {j₀ i₀ : Fin n}

abbrev Down (x : H.verts) := {y : H.verts // y ≠ x}

lemma down_pos (tree : q.tree.IsTree) {x y : H.verts} (n : y ≠ x) :
    0 < q.tree.dist x y :=
  Nat.pos_of_ne_zero fun v => n (tree.connected.dist_eq_zero_iff.mp v).symm

lemma Away.ne (a : Away o x) (j : Ed q) : o.child j ≠ x := by
  have d := a j
  intro e
  rw [e,dist_self] at d
  omega

lemma Away.parent (a : Away o x) (tree : q.tree.IsTree) (j : Ed q)
    (p : 0 < q.tree.dist x (o.child j)) :
    treeParent q.tree tree x (o.child j) p = o.father j := by
  have e := j.property
  rw [o.names] at e
  have f := tree.dist_eq_dist_add_one_of_adj x (show q.tree.Adj (o.child j) (o.father j) from e)
  have d := a j
  exact (exists_unique_treeParent q.tree tree x _ p).unique (treeParent_spec ..)
    ⟨e,by omega⟩

def incoming (tree : q.tree.IsTree) (x : H.verts) (y : Down x) : Ed q :=
  let h := down_pos tree y.property
  ⟨s(y.val,treeParent q.tree tree x y.val h),(treeParent_spec q.tree tree x y.val h).1⟩

lemma Away.endpoints (a : Away o x) (tree : q.tree.IsTree) (y : Down x) :
    o.child (incoming tree x y) = y.val ∧
    o.father (incoming tree x y) = treeParent q.tree tree x y.val (down_pos tree y.property) := by
  have m := a (incoming tree x y)
  have h := (treeParent_spec q.tree tree x y.val (down_pos tree y.property)).2
  rcases Sym2.eq_iff.mp ((o.names (incoming tree x y)).symm) with t|t
  · exact t
  rw [t.1,t.2] at m
  omega

def index (tree : q.tree.IsTree) (a : Away o x) : Ed q ≃ Down x where
  toFun j := ⟨o.child j,a.ne j⟩
  invFun := incoming tree x
  left_inv j := by
    apply Subtype.ext
    simp only [incoming,a.parent tree]
    exact (o.names j).symm
  right_inv y := Subtype.ext (a.endpoints tree y).1

lemma Away.link (a : Away o x) (tree : q.tree.IsTree) {l r : H.verts}
    (p : 0 < q.tree.dist x r) (f : treeParent q.tree tree x r p = l) :
    ∃ j : Ed q, o.child j = r ∧ o.father j = l := by
  have n : r ≠ x := by rintro rfl; rw [dist_self] at p; omega
  have t := a.endpoints tree ⟨r,n⟩
  exact ⟨_,t.1,t.2.trans f⟩

end
end CoulombR3.Section3.TreeVolume
