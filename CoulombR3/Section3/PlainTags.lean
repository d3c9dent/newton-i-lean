import CoulombR3.Section3.PlainInclusion
import CoulombR3.Section3.CountPin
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

abbrev massCap (r : Coordinates.Range) (Z : ℝ) (k b : ℕ) :=
  Pins.variationCap Z (Pins.shifts r.g k b)

def tags (B : ExtendedBackground) (hn : 3 ≤ (n:ℝ)) (q : Branch H) (v : TreeVolume.Times q) :
    Counting.Tags q.tree (blockCount n) := fun e => wordBin B.T hn (v e)

lemma tags_transfer (s : q.tree ≤ H.coe) (p : 3 ≤ (n:ℝ)) (t : Pins.Times n) :
    stampVariation (Counting.tagged q.tree (tags B p q (project q t))) ≤
      stampVariation (Pins.restamp H (Pins.bins _ B.T p) t) := by
  refine stamp_inclusion (f:=Subtype.val) Subtype.val_injective (fun _ _ a => s a) ?_
  intro x y a
  have l : s(x,y) ∈ q.tree.edgeSet := a
  have g : s(x.val,y.val) ∈ H.edgeSet := s a
  simp only [Counting.tagged,l,↓reduceDIte,Pins.restamp,g,↓reduceIte]
  rfl

lemma mem_feasible {W : Type} [Fintype W] (D : SimpleGraph W) (a : Counting.Tags D m) (L : ℝ) :
    stampVariation (Counting.tagged D a) ≤ L → a ∈ Counting.feasible D m L :=
  fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

def TimedAt (B : ExtendedBackground) (p : 3 ≤ (n:ℝ)) (L : ℝ)
    (q : Branch H) (v : TreeVolume.Times q) :=
  tags B p q v ∈ Counting.feasible q.tree (blockCount n) L

lemma tags_original (p : 3 ≤ (n:ℝ)) {t : Pins.Times n} {f : Pins.Request n}
    (s : Result r B A k i hn hc m₀ q)
    (ht : t ∈ Pins.eligible B U r.base A d bM (labels hn hc) H p Z r.g k b r.ν f) :
    TimedAt B p (massCap r Z k b) q (project q t) :=
  mem_feasible _ _ _ ((tags_transfer s.sub.2 p t).trans ht.2.1)

def stampedBox (r : Coordinates.Range) (B : ExtendedBackground) (p : 3 ≤ (n:ℝ)) (q : Branch H)
    (a : Counting.Tags q.tree (blockCount n)) : Set (Config (Ed q)) :=
  (univ.pi fun j => stamp B.T p (a j)) ×ˢ ball r B

end
end CoulombR3.Section3.FirstEquality
