import CoulombR3.Section3.SeedShade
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

variable {ν : Ed q → Measure RoughPin} {ν₁ : H.verts → Measure RoughPin}
variable (held : Held tree J) (away : Away o root.val)

variable {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}

def menuBound (l : ℕ) := (2^(l*l)) * (l*l)

theorem menu_card {l : ℕ} (small : Fintype.card J.verts ≤ l) :
    Fintype.card (Rows sub root) ≤ menuBound l := by
  have h : Fintype.card (SimpleGraph J.verts) ≤ Fintype.card (J.verts → J.verts → Prop) :=
    Fintype.card_le_of_injective (fun g : SimpleGraph J.verts => g.Adj) (by
      intro g f e;change g.Adj = f.Adj at e;ext i j;rw [e])
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_prop,← pow_mul] at h
  refine (Fintype.card_le_of_injective (fun u : Rows sub root => u.val)
    Subtype.val_injective).trans ?_
  rw [Fintype.card_prod,Fintype.card_prod]
  have z := Nat.mul_le_mul small small
  exact Nat.mul_le_mul (h.trans (Nat.pow_le_pow_right (by decide) z)) z

lemma twig_size {l : ℕ} (sub : (twig q J).IsTree) (small : Fintype.card J.verts ≤ l) :
    (twig q J).edgeFinset.card ≤ l := by
  have h := sub.card_edgeFinset
  omega

lemma local_tax (a : Route r H) (use : Set (Ed a.q)) :
    taxCount a.F a.q use (Subtype.val : Core a.q a.J → Ed a.q) ≤ r.g := by
  refine le_trans ?_ ((Nat.le_add_left _ _).trans a.small.le)
  apply Finset.card_le_card_of_injOn (Subtype.val : Core a.q a.J → Ed a.q)
  · intro j m
    obtain ⟨_,p,q,_⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,q,Set.notMem_empty _⟩
  exact Subtype.val_injective.injOn

end
end CoulombR3.Section3.Specification
