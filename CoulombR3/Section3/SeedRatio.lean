import CoulombR3.Section3.SeedOmitted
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

def seedBill (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (D H : Full n) :=
  Pins.retainedCost (Pins.actualF f r.ν) (slope r f D)
    ((n:ℝ)^r.ζ) (Section3.total B A f) H

def multiplier (r : Coordinates.Range) (ε : ℝ) (D : Full n) (w : Sym2 (Fin n) → ℝ) :=
  (2*(n:ℝ)^ε) / base r D w
def amplification (r : Coordinates.Range) (B : ExtendedBackground) (A ε : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (D H : Full n) :=
  multiplier r ε D (Section3.total B A f) * seedBill r B A f D H
def inverseTree (q : Branch H) (J : H.coe.Subgraph) (w : Sym2 (Fin n) → ℝ) :=
  ∏ e ∈ retained H q.tree ∩ Reduction.edges (J.map H.hom), (w e)⁻¹

def inflate (r : Coordinates.Range) (H : Full n) (ε : ℝ) (g : ℕ) (e : ℝ) :=
  2 * 40^H.edgeSet.ncard * (n:ℝ)^(ε+(r.α+r.ζ)*g+e)

lemma weight_id (ap : 0 < A) (w : Request r B A ε D₀ Z b₀ k i hn hc m₀) :
    Section3.total B A (labels hn hc) = weights B A hn hc := by
  have h : 3 ≤ P.N := by rw [(physical w.phys.first).size]; exact_mod_cast hn
  exact funext fun _ => (omega_weight w.phys.first h ap _).symm

lemma bill_nonneg : 0 ≤ seedBill r B A f₀ D H := by
  unfold seedBill Pins.retainedCost Pins.outerWeight slope tilt29
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (capFactor_pos ..).le)

lemma mul_nonneg_seed (m : 0 ≤ base r D (Section3.total B A f₀)) :
    0 ≤ multiplier r ε D (Section3.total B A f₀) :=
  div_nonneg (by positivity) m

lemma amplify_nn (m : 0 ≤ base r D (Section3.total B A f₀)) :
    0 ≤ amplification r B A ε f₀ D H :=
  mul_nonneg (mul_nonneg_seed m) bill_nonneg

lemma Route.Compatible.slope_eq (v : a.Compatible B U A ε D₀ Z b₀ k hn hc) :
    slope r (labels hn hc) (a.J.map H.hom) (Pins.rankH (Pins.actualF (labels hn hc) r.ν) H)
    = (n:ℝ)^(r.α*(delta a.q a.J a.F)) := by
  rw [v.rank,slope,tilt29,baseRank,Nat.cast_add,add_sub_cancel_left]

lemma Route.Compatible.form (v : a.Compatible B U A ε D₀ Z b₀ k hn hc) (ap : 0 < A) :
    let w := weights B A hn hc
    amplification r B A ε (labels hn hc) (a.J.map H.hom) H * (∏ j ∈ omitted a.q, w j) =
      2 * 40^H.edgeSet.ncard * (n:ℝ)^ε * (n:ℝ)^(r.α*(delta a.q a.J a.F)) *
        (capFactor ((n:ℝ)^r.ζ) w H * (∏ j ∈ omitted a.q, w j) / base r (a.J.map H.hom) w) := by
  dsimp only
  unfold amplification multiplier seedBill Pins.retainedCost Pins.outerWeight
  rw [weight_id ap v.1,v.slope_eq]
  ring

end
end CoulombR3.Section3.Specification
