import CoulombR3.Section3.SeedBoundary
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

variable {tree : q.tree.IsTree} {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
open Kick

lemma twig_frozen (cl : closed J σ) (m : Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val) (x y : J.verts) :
    (drive B sub root (shrink J σ) p₃).pin (Kick.zero B) x y (p₃ y) =
      (running B tree root.val σ p₀).pin (Kick.zero B) x.val y.val (p₀ y.val) := by
  rw [t]
  dsimp only [RoughVertexForces.pin]
  congr 1 <;> apply drive_eq cl m t

lemma twig_phase (cl : closed J σ) (m : Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val) (y : J.verts) :
    (roughArrayForest (twig q J) sub root (drive B sub root (shrink J σ) p₃) (Kick.zero B) ∅ p₃).vertexPhase
      L₀ (Kick.zero B) (fun _ => z₀) y =
    (roughArrayForest q.tree tree root.val (running B tree root.val σ p₀) (Kick.zero B) ∅ p₀).vertexPhase
      L₀ (Kick.zero B) (fun _ => z₀) y.val := by
  rw [RoughRootedForest.vertexPhase_parent,RoughRootedForest.vertexPhase_parent]
  by_cases h : 0 < (twig q J).dist root y
  · have h' := h
    rw [twig_dist tree sub] at h'
    simp only [roughArrayForest,Finset.notMem_empty,ite_false,h,h',dite_true]
    rw [← twig_parent tree sub root y h h',twig_frozen (tree:=tree) cl m t]
    congr 1
    exact twig_phase cl m t _
  have h' := h
  rw [twig_dist tree sub] at h'
  simp only [roughArrayForest,Finset.notMem_empty,ite_false,h,h',dite_false]
termination_by (twig q J).dist root y
decreasing_by exact Nat.lt_of_succ_le (treeParent_spec _ sub _ _ h).2.le

lemma same_flow {u v : ℝ → R3} (L : RoughSpatialField)
    (hu : IntegrableOn u (Kick.span B)) (hv : IntegrableOn v (Kick.span B))
    (h : u = v) (s : ℝ) (z : PhasePoint) :
    (L.flow (Kick.zero B) hu).atPhase z s = (L.flow (Kick.zero B) hv).atPhase z s := by
  subst v; rfl

lemma twig_orbit (cl : closed J σ) (m : Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val) (y : J.verts) (u : ℝ) :
    roughOrbit (twig q J) sub root L₀ (drive B sub root (shrink J σ))
        (Kick.zero B) (fun _ => z₀) p₃ y u =
      roughOrbit q.tree tree root.val L₀ (running B tree root.val σ)
        (Kick.zero B) (fun _ => z₀) p₀ y.val u := by
  unfold roughOrbit RoughRootedForest.vertexAt
  rw [twig_phase (tree:=tree) cl m t]
  exact same_flow _ _ _ (drive_eq cl m t y) _ _

end
end CoulombR3.Section3.Specification
