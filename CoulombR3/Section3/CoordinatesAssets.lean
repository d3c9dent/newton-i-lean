import CoulombR3.Section3.CoordinatesProfile
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

open Replay CoulombR3.Section3.Coordinates.Tree Reduction.Blocks
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}

variable {b₀ : ℝ} {I : Full n} {J : H.coe.Subgraph} {η : ℝ}

def Tests (w : Range) (b₀ : ℝ) (k : ℕ) :=
  0 < b₀ ∧ ∀ i ≤ w.g, ∀ j < 2*w.g,
  0 < w.lo i j ∧ w.lo i j < w.α ∧ b₀ ≤ w.hi i j ∧ 0 < w.hi i j ∧
  w.hi i j < w.p.lam/10 ∧ size w.g (w.hi i j) ≤ k

theorem tests (w : Range) : ∃ b₀ k, w.Tests b₀ k := by
  obtain ⟨b,bp,k,t⟩ := Pins.Powers.tests w.g w.ha w.p
  refine ⟨b,k,bp,?_⟩
  intro i hi j hj
  obtain ⟨a,c,d,e,f,g,_⟩ := t i hi j (by unfold Pins.Powers.count; omega)
  exact ⟨a,c,d,e,f,g⟩

def cost (B : ExtendedBackground) (A : ℝ) (H : Full n) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (e : Sym2 H.verts) :=
  Pins.weight B A (edge H hn hc e)

def aCut (w : Range) (P : GroupSystem n) (i j : ℕ) := P.N^(-w.lo i j)
def bCut (w : Range) (P : GroupSystem n) (i j : ℕ) := P.N^(w.hi i j)
def blk (w : Range) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (i : ℕ) :=
  Pins.pairs H (labels hn hc) (w.ν (i+1))

def OKSeed (w : Range) (B : ExtendedBackground) (A b₀ : ℝ) (k : ℕ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (J : H.coe.Subgraph) :=
  ∃ I : Full n, ∃ η : ℝ, η < 1/100 ∧ Reduction.Ended P.N η w.α b₀
    (fun e => Pins.weight B A (labels hn hc e)) w.g k I (J.map H.hom)

structure Assets (w : Range) (B : ExtendedBackground) (A b₀ : ℝ)
    (k i : ℕ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  ts : w.Tests b₀ k
  slot : i ≤ w.g
  conn : H.Connected
  limits : Limits H.coe (w.blk H hn hc i) (cost B A H hn hc) (PinMoment.clocks B A H hn hc)
    P.N w.δ' w.g k (w.aCut P i) (w.bCut P i) (w.lo i) (w.hi i)
  peak : Peak H.coe (w.blk H hn hc i) (cost B A H hn hc)
  force : ∀ e ∈ (w.blk H hn hc i).edgeSet,
    P.N^(2*w.p.lam) < cost B A H hn hc e ∧ P.N^(1/100:ℝ) < cost B A H hn hc e
  reduce : ∃ X : Pins.Graphs n, X.1.sub = H ∧
    Pins.Reduced B (w.q i) A w.α b₀ w.g k hn hc X (w.ν (i+1)) (w.lo i) (w.hi i)

theorem Assets.values (a : Assets w B A b₀ k i H hn hc) (h : j < 2*w.g) :
    w.lo i j < w.α ∧ b₀ ≤ w.hi i j ∧ w.hi i j ≤ 2*w.p.lam := by
  obtain ⟨_,x,y,_,z,_⟩ := a.ts.2 i a.slot j h
  exact ⟨x,y,by linarith [w.p.hlam_pos]⟩

end Range

end
end CoulombR3.Section3.Coordinates
