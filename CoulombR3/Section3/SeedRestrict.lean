import CoulombR3.Section3.SeedJoint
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

variable {x : J.verts}

def source (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (a b : H.verts) : Board q x :=
  ⟨tree,σ,fun i j => i=a ∧ j=b,fun i j => q.tree.dist i j < 8⟩

lemma up_mark (u : roughOnHard (twig q J) sub root (shrink J σ) s(i₀,i₁) x i₂) :
    roughOnHard q.tree tree root.val (flags σ) s(i₀.val,i₁.val) x.val i₂.val :=
  ⟨twig_child.mp u.1,twig_cycle tree sub _ _ _ u.2.1,twig_cycle tree sub _ _ _ u.2.2⟩

lemma up_sound (p : i₀ ≠ i₁) (n₀ : ¬q.tree.Adj i₀.val i₁.val)
    (h : (source tree root.val σ i₀.val i₁.val).sound) :
    qualified sub root (shrink J σ) i₀ i₁ := by
  refine ⟨p,fun v => n₀ v.2,shrink_matches J h.1,?_⟩
  intro v i j k l a b
  rw [twig_dist tree sub] at v
  exact Subtype.ext (h.2 i₀.val i₁.val ⟨rfl,rfl⟩ v _ _ _ _ (up_mark a) (up_mark b))

lemma up_global (cl : closed J σ) (m : Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val)
    (h : (source tree root.val σ i₀.val i₁.val).globalAt r B C L₀ z₀ p₀) :
    (direct sub root (shrink J σ) i₀ i₁).globalAt r B C L₀ z₀ p₃ := by
  intro x
  have v := h x.val
  refine ⟨?_,?_,?_⟩
  · rw [t]
    exact ⟨v.1.1,v.1.2.1,fun ⟨i,u⟩ => v.1.2.2 ⟨i.val,twig_child.mp u⟩⟩
  · exact (twig_phase (L₀:=L₀) (B:=B) (z₀:=z₀) (sub:=sub) (tree:=tree) (root:=root)
      cl m t x).symm ▸ v.2.1
  intro u h₁
  change ‖(roughOrbit _ sub root L₀ (drive B sub root (shrink J σ))
    (Kick.zero B) (fun _ => z₀) p₃ x u).2‖ ≤ _
  rw [twig_orbit (tree:=tree) cl m t]
  exact v.2.2 _ h₁

lemma up_event (cl : closed J σ) (m : Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val)
    (h : p₀ ∈ (source tree root.val σ i₀.val i₁.val).event r B C L₀ z₀) :
    p₃ ∈ (direct sub root (shrink J σ) i₀ i₁).event r B C L₀ z₀ := by
  have g := up_global (sub:=sub) (tree:=tree) (root:=root) (i₀:=i₀) (i₁:=i₁)
    (B:=B) (r:=r) (C:=C) (L₀:=L₀) (z₀:=z₀) cl m t h.1
  refine ⟨g,?_⟩
  rintro i j ⟨rfl,rfl⟩
  obtain ⟨⟨u,p,d⟩,w⟩ := h.2 i.val j.val ⟨rfl,rfl⟩
  have e := twig_orbit (sub:=sub) (tree:=tree) (root:=root)
    (B:=B) (L₀:=L₀) (z₀:=z₀) cl m t
  simp only [direct,Diagram.contact,roughClose,roughCycleTest,mem_ofPred_eq]
  refine ⟨⟨u,p,?_⟩,?_⟩
  · rw [e,e];exact d
  intro l
  rw [twig_dist tree sub] at l
  obtain ⟨_,_,_,s₁,u,h₁,d₁,c₁⟩ := w l
  refine ⟨fun y _ => (g y).1,fun _ _ y _ => (g y).1,fun y _ => (g y).2.2,?_,u,h₁,?_,?_⟩
  · intro y z
    rw [t]
    exact s₁ _ (twig_pin tree sub _ _ _ _ z)
  · rw [e,e];exact d₁
  intro x y z
  rw [e,e,t]
  exact c₁ _ _ (up_mark z)

end
end CoulombR3.Section3.Specification
