import CoulombR3.Section3.SeedLoss
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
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

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

variable {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

abbrev twig (q : Branch H) (J : H.coe.Subgraph) := FirstEquality.part J q.tree
abbrev twigHom (q : Branch H) (J : H.coe.Subgraph) : twig q J →g q.tree := ⟨Subtype.val,fun e => e.2⟩

variable (tree : q.tree.IsTree) (sub : (twig q J).IsTree)

include tree sub
lemma map_twig (x y : J.verts) :
    (treePath (twig q J) sub x y).map (twigHom q J) = treePath q.tree tree x.val y.val := by
  exact eq_treePath_of_isPath q.tree tree ((treePath_isPath _ sub _ _).map
    (show Injective (twigHom q J) from Subtype.val_injective))

lemma twig_dist (x y : J.verts) :
    (twig q J).dist x y = q.tree.dist x.val y.val := by
  rw [← treePath_length _ sub,← treePath_length _ tree,← map_twig tree sub,Walk.length_map]

lemma twig_parent (x y : J.verts) (l : 0 < (twig q J).dist x y)
    (v : 0 < q.tree.dist x.val y.val) :
    (treeParent (twig q J) sub x y l).val = treeParent q.tree tree x.val y.val v := by
  apply (exists_unique_treeParent q.tree tree x.val y.val v).choose_spec.2
  obtain ⟨a,b⟩ := treeParent_spec _ sub x y l
  rw [twig_dist tree sub,twig_dist tree sub] at b
  exact ⟨a.2,b⟩

lemma twig_cycle (x y z : J.verts) (h : z ∈ chordCycleVerts (twig q J) sub s(x,y)) :
    z.val ∈ chordCycleVerts q.tree tree s(x.val,y.val) := by
  change z ∈ (treePath _ sub x y).support.toFinset at h
  change z.val ∈ (treePath _ tree x.val y.val).support.toFinset
  rw [← map_twig tree sub,Walk.support_map,List.mem_toFinset]
  exact List.mem_map.mpr ⟨z,List.mem_toFinset.mp h,rfl⟩

lemma twig_pin (o x y z : J.verts) (h : roughPathPin (twig q J) sub o s(x,y) z) :
    roughPathPin q.tree tree o.val s(x.val,y.val) z.val := by
  obtain ⟨a,l,b⟩ := h
  have v := l
  rw [twig_dist tree sub] at v
  refine ⟨twig_cycle tree sub _ _ _ a,v,?_⟩
  rw [← twig_parent tree sub _ _ l v]
  exact twig_cycle tree sub _ _ _ b

end
end CoulombR3.Section3.Specification
