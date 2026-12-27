import CoulombR3.Section3.SeedDecay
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

def localEdge (q : Branch H) (J : H.coe.Subgraph) (e : Ed q) := e.val ∈ J.edgeSet
abbrev Core (q : Branch H) (J : H.coe.Subgraph) := Subtype (localEdge q J)
abbrev PinsIn (q : Branch H) (J : H.coe.Subgraph) := Core q J → RoughPin
abbrev PinsOut (J : H.coe.Subgraph) := Subtype (outside J) → RoughPin

def inner (J : H.coe.Subgraph) (a : Ed q → RoughPin) : PinsIn q J := fun e => a e.val
def outer (tree : q.tree.IsTree) (root : x₀ ∈ J.verts) (a : Ed q → RoughPin) : PinsOut J :=
  fun j => a (freeEdge tree x₀ root j)

def extendIn (a : PinsIn q J) (e : Ed q) :=
  if h : localEdge q J e then a ⟨e,h⟩ else 0

variable {tree : q.tree.IsTree}

def freeIndex (l : Held tree J) (away : Away o x₀) (root : x₀ ∈ J.verts) :
    Subtype (outside J) ≃ {e : Ed q // ¬ localEdge q J e} :=
  Equiv.ofBijective (fun y => ⟨freeEdge tree x₀ root y,
    by
      have h : freeEdge tree x₀ root y ∈ Set.range (freeEdge tree x₀ root) := ⟨y,rfl⟩
      rw [free_range l away root] at h
      exact h⟩)
    ⟨fun _ _ h => free_inj tree away root (congrArg Subtype.val h),by
      intro j
      obtain ⟨y,u⟩ := (show j.val ∈ Set.range (freeEdge tree x₀ root) by
        rw [free_range l away root];exact j.property)
      exact ⟨y,Subtype.ext u⟩⟩

def combine (tree : q.tree.IsTree) (o : Orientation q) (x : H.verts)
    (a : PinsIn q J × PinsOut J) := attach tree x J o (extendIn a.1) a.2

lemma project_combine (l : Held tree J) (away : Away o x₀) (root : x₀ ∈ J.verts)
    (a : PinsIn q J × PinsOut J) :
    (inner J (combine tree o x₀ a),outer tree root (combine tree o x₀ a)) = a := by
  apply Prod.ext
  · funext j
    exact (fixed_value tree away (extendIn a.1) a.2 j.val
      ((internal_iff l away root j.val).mp j.property)).trans
        (dite_eq_left (show localEdge q J j.val from j.property))
  exact funext fun j => free_value tree away root _ a.2 j

lemma combine_project (l : Held tree J) (away : Away o x₀) (root : x₀ ∈ J.verts)
    (a : Ed q → RoughPin) :
    combine tree o x₀ (inner J a,outer tree root a) = a := by
  funext j
  by_cases m : localEdge q J j
  · exact (fixed_value tree away (extendIn (inner J a)) (outer tree root a) j
      ((internal_iff l away root j).mp m)).trans (dite_eq_left m)
  obtain ⟨y,rfl⟩ := (show j ∈ Set.range (freeEdge tree x₀ root) by
    rw [free_range l away root];exact m)
  exact free_value tree away root _ (outer tree root a) y

end
end CoulombR3.Section3.Specification
