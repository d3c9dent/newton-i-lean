import CoulombR3.Section3.PlainRoot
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

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

lemma bridges_le (h : q.order.Sound r) (sub : q.order.forest ≤ q.tree) (s : q.tree ≤ H.coe) :
    bridges q + (omitted q).card ≤ 2*r.g := by
  let f := Finset.univ.filter (lost q)
  have a : f.image Subtype.val ⊆ q.order.π.omitted := by
    intro e m
    obtain ⟨j,k,rfl⟩ := Finset.mem_image.mp m
    have no : j.val ∉ q.order.forest.edgeSet := (Finset.mem_filter.mp k).2
    rw [Order.forest,Plan.tree,edgeSet_deleteEdges] at no
    exact Classical.byContradiction fun c => no ⟨edgeSet_mono s j.2,c⟩
  have b : chords q ⊆ q.order.π.omitted := by
    intro e m
    obtain ⟨l,z⟩ := mem_chords.mp m
    by_contra g
    have k : e ∈ q.order.forest.edgeSet := by
      rw [Order.forest,Plan.tree,edgeSet_deleteEdges]; exact ⟨l,g⟩
    exact z (edgeSet_mono sub k)
  have d : Disjoint (f.image Subtype.val) (chords q) := by
    rw [Finset.disjoint_left]
    intro e m j
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp m
    exact (mem_chords.mp j).2 t.2
  have c := Finset.card_le_card (Finset.union_subset a b)
  rw [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _ Subtype.val_injective,
    card_chords] at c
  exact c.trans (by exact_mod_cast h.drop.size)

lemma no_chord (tree : q.tree.IsTree) (s : q.tree ≤ H.coe) (h : (omitted q).card = 0) :
    H.coe.IsTree := by
  have a : q.tree = H.coe := by
    refine le_antisymm s ?_
    intro x y e
    by_contra z
    exact (Finset.card_pos.mpr ⟨_,(mem_chords (q:=q) (e:=s(x,y))).mpr ⟨e,z⟩⟩).ne'
      ((card_chords q).trans h)
  rwa [← a]

def directBranch (q : Branch H) (x : H.verts) : Branch H :=
  ⟨⟨⟨[],none,[]⟩,q.order.R,fun _ => x⟩,[]⟩

lemma direct_sound (s : Result r B A k i hn hc .plain q) (t : H.coe.IsTree) (x : H.verts) :
    Result r B A k i hn hc .plain (directBranch q x) ∧ bridges (directBranch q x) = 0 := by
  let q' := directBranch q x
  have ac : q'.order.forest = H.coe := by
    simp [Order.forest,Plan.tree,q',directBranch,Plan.omitted,Plan.core]
  have a : q'.order.Sound r := by
    refine Order.sound (X:=[]) r q'.order t.isAcyclic
      ⟨fun y => t.connected y x,fun _ _ _ => rfl⟩
      (s.gen.sound.sub.trans (s.sub.1.trans s.sub.2)) s.gen.sound.mt ?_ rfl
      (by simp) (Nat.zero_le _) (Nat.zero_le _) (by simp [q',directBranch])
    simp
  refine ⟨⟨⟨a,s.gen.pairs,⟨.nil 0,.nil 0⟩⟩,rfl,.nil,rfl,t,rfl⟩,?_⟩
  change bridges q' = 0
  have e : ∀ j : Ed q', ¬ lost q' j := by
    intro j; unfold lost; rw [ac]; exact not_not.mpr j.2
  simp [bridges,e]
end
end CoulombR3.Section3.FirstEquality
