import CoulombR3.Section3.PlainPay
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

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}

variable {a : Ticket r g H}

def serial {X Y : Type} (l : List X) (m : ℕ) (f : X → Y) (j : Fin m) :=
  l[j.val]?.map f

lemma serial_inj {X Y : Type} {l d₁ : List X} {f : X → Y}
    (a : l.length ≤ m) (b : d₁.length ≤ m)
    (inj : ∀ x ∈ l, ∀ y ∈ d₁, f x = f y → x = y)
    (e : serial l m f = serial d₁ m f) : l = d₁ := by
  apply List.ext_getElem?
  intro i
  by_cases t : i < m
  · have eq := congrFun e ⟨i,t⟩
    simp only [serial] at eq
    cases x : l[i]? <;> cases y : d₁[i]? <;>
      simp only [x,y,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at eq
    · rfl
    · exact congrArg some (inj _ (List.mem_of_getElem? x) _ (List.mem_of_getElem? y) eq)
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def restrictBits {X : Type} (U : Set X) (s : Set X) : Set U := Subtype.val ⁻¹' s
lemma bits_inj {X : Type} {U s w : Set X} (a : s ⊆ U) (b : w ⊆ U)
    (h : restrictBits U s = restrictBits U w) : s = w := by
  ext x
  by_cases t : x ∈ U
  · exact Set.ext_iff.mp h ⟨x,t⟩
  exact iff_of_false (mt (@a x) t) (mt (@b x) t)

abbrev ActionCode (H : Full n) :=
  Sym2 H.verts ⊕ ((Sym2 H.verts × Option (Sym2 H.verts)) ⊕ Set H.coe.edgeSet)
def actionCode (H : Full n) : Move H.verts → ActionCode H
  | .weak e => .inl e
  | .ordinary e d => .inr (.inl (e,d))
  | .group s => .inr (.inr (restrictBits H.coe.edgeSet ↑s))

lemma action_inj {l l' : List (Move H.verts)}
    (s : covered l ⊆ Coordinates.edges H.coe) (s' : covered l' ⊆ Coordinates.edges H.coe)
    (v : Move H.verts) (hv : v ∈ l) (w : Move H.verts) (hw : w ∈ l')
    (e : actionCode H v = actionCode H w) : v = w := by
  cases v <;> cases w <;> simp only [actionCode,reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq,
    Prod.mk.injEq,Move.weak.injEq,Move.ordinary.injEq,Move.group.injEq] at e ⊢
  · exact e
  · exact e
  · exact Finset.coe_injective (bits_inj (fun _ t => edges_iff.mp (s (hit_covered hv t)))
      (fun _ t => edges_iff.mp (s' (hit_covered hw t))) e)

lemma roots_unique {W : Type} {D : SimpleGraph W} {u v : W → W}
    (a : Assignment D u) (b : Assignment D v)
    (h : {x | u x = x} = {x | v x = x}) : u = v := by
  funext x
  have l : v (u x) = u x := (Set.ext_iff.mp h _).mp (a.2 x _ (a.1 x)).symm
  exact l.symm.trans (b.2 x _ (a.1 x)).symm

end
end CoulombR3.Section3.FirstEquality
