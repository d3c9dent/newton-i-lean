import CoulombR3.Section3.SpeedTwin
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {I₀ Y : Full n} {k₀ : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    {e f e₀ : Sym2 (Fin n)} {Λ : Sym2 (Fin n) → ℝ}
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))

variable (run : Specification.Ready r B U bM ε d Z D₀ A b₀ η θ k b n K)

structure Bill (a : Route r H) where
  price : ℝ≥0∞
  set : Set (Config (Core a.q a.J))
  meas : MeasurableSet set

namespace Bill
variable (bill : Bill a)
def test (p₁ : Seat a) : Test a :=
  ⟨p₁,bill.set.indicator (fun _ => bill.price),measurable_const.indicator bill.meas⟩

def Affordable (p₁ : Seat a) (B : ExtendedBackground) (U : Pins.Calibration) (A θ : ℝ) :=
  bill.price * p₁.pins B U A bill.set ≤ a.target θ

lemma cheap (h : bill.Affordable p₁ B U A θ) : (bill.test p₁).Costs B U A θ := by
  change (∫⁻ z, bill.set.indicator (fun _ => bill.price) z ∂p₁.pins B U A) ≤ _
  rw [lintegral_indicator bill.meas,setLIntegral_const]
  exact h

include vc run
lemma capture (bound : ENNReal.ofReal (inverseTree a.q a.J
      (Section3.total B A (labels hn hc))) ≤ bill.price)
    (mem : ∀ t, (Seat.zero a).Lives B U bM d Z A k (b+1) hn hc t →
      ∀ z, (Seat.zero a).RelationAt P (project a.q t) z →
      focus a.J (TreeVolume.pack (project a.q t) z) ∈ bill.set) :
    (bill.test (Seat.zero a)).Captures B U bM d Z A k b hn hc 1 := by
  refine ⟨a.free,vc.free_ok b,Seat.unchanged ?_ ?_ ?_⟩
  · exact Pins.eligible_meas (run.tables.tab _ vc.1.phys) _ _ (vc.free_ok b).2.2
  · exact fun t m => Seat.original vc m (Nat.le_succ b)
  intro t h z rel
  have m := mem t (Seat.original vc h (Nat.le_succ b)) z rel
  refine (raw_le vc run.tables.ap _ _ _).trans (bound.trans ?_)
  exact (Set.indicator_of_mem m (fun _ => bill.price)).symm.le
end Bill

def safe (v : Test a) (B : ExtendedBackground) (U : Pins.Calibration) (A θ : ℝ) : Test a :=
  if v.Costs B U A θ then v else ⟨v.seat,fun _ => 0,measurable_const⟩

lemma safe_cost (v : Test a) : (safe v B U A θ).Costs B U A θ := by
  unfold safe
  split
  · assumption
  simp [Test.Costs,localCost,integrate]

abbrev Plan (r : Coordinates.Range) (n i : ℕ) :=
  ∀ {H : Full n} (a : Route r H), Fin i → Test a

def file (F : Plan r n i) (B : ExtendedBackground) (U : Pins.Calibration) (A θ : ℝ) :
    Book (n:=n) r (fun _ => i) := fun j => safe (F j.1.2 j.2) B U A θ

lemma file_cost (F : Plan r n i) : (file F B U A θ).Costs B U A θ := fun _ => safe_cost _

end
end CoulombR3.Section3.VelocityTest
