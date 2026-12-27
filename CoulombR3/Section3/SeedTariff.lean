import CoulombR3.Section3.SeedPaid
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

namespace Route
variable (a : Route r H)
def targetPower (θ : ℝ) := -1-9*θ-12*coarse r H a.mode * insideCost a.q a.J
def target (θ : ℝ) := power n (a.targetPower θ)
def fixedFee (B : ExtendedBackground) (Z A ε θ : ℝ) (k b : ℕ) (K : ℝ≥0∞) :=
  ENNReal.ofReal (inflate r H ε (delta a.q a.J a.F) 0) *
   (factor r B Z A k (b+1) a.q a.mode *
     (exteriorRate r B A K H (delta a.q a.J a.F) * a.target θ))
def blockFee (B : ExtendedBackground) (Z A ε : ℝ) (k b : ℕ) :=
  ENNReal.ofReal (inflate r H ε r.g 2) *
   (factor r B Z A k (b+1) a.q a.mode * boxes r B A (massCap r Z k b) a.q (3*r.g))
def tariff (B : ExtendedBackground) (Z A ε θ : ℝ) (k b : ℕ) (K : ℝ≥0∞) :=
  min (a.fixedFee B Z A ε θ k b K) (a.blockFee B Z A ε k b)
lemma limit (w : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (dp : 0 < D₀) (du : D₀ ≤ 1) :
    Fintype.card H.verts ≤ 101*blockCount n := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have v := Coordinates.graph_size (by linarith) dp w.1.chosen
  rw [Coordinates.edge_count] at v
  have t := mul_le_mul_of_nonneg_right du (log_pos_of_three_le h).le
  have q : Real.log n ≤ blockCount n := Nat.le_ceil _
  have z : (1:ℝ) ≤ blockCount n := by exact_mod_cast one_le_blockCount h
  have l : H.edgeSet.ncard + 1 ≤ 101*blockCount n := by
    have : (H.edgeSet.ncard:ℝ) + 1 ≤ 101*blockCount n := by linarith
    exact_mod_cast this
  have b := (size_tree a.tree).1
  rw [Set.fintypeCard_eq_ncard,← b]
  have u := size_split a.span a.tree
  omega
end Route

structure Room (r : Coordinates.Range) (ε θ : ℝ) : Prop where
  small : (r.α+r.ζ+48*r.p.lam)*r.g ≤ roughD0/2
  check : 13*r.p.nu*r.g ≤ roughD0/2
  vis : 4*r.α ≤ alpha0
  pos : 0 < θ
  budget : ε ≤ θ

def offer (r : Coordinates.Range) (B : ExtendedBackground) (Z A ε θ : ℝ)
    (k b : ℕ) (K : ℝ≥0∞) (t : Routes r n) :=
  if Fintype.card t.1.verts ≤ 101*blockCount n then t.2.tariff B Z A ε θ k b K else 0

abbrev Cases (r : Coordinates.Range) (n : ℕ) (sizes : Full n → ℕ) :=
  Σ t : Routes r n, Fin (sizes t.1)

end
end CoulombR3.Section3.Specification
