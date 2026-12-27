import CoulombR3.Section3.MarkedExpand
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates


variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

variable {z z' : PhasePoint} {a₀ b₀ bM W' J₁ d' η : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {o : Option (LocalEdge P)}
    {w₀ : ℝ≥0∞} {j₀ : RoughPin}
open Residence
namespace Paper

def limit (r : Coordinates.Range) (B : ExtendedBackground) :=
  scaleFee (sizeR r B) (opening r B (sizeR r B))

lemma limit_one (r : Coordinates.Range) (B : ExtendedBackground) (u : 1 ≤ sizeR r B) :
    1 ≤ limit r B := by
  have x : 1 ≤ opening r B (sizeR r B) := by linarith [open_four r B u]
  exact x.trans (scaleFee_le u x)

/-- A density is bounded by one of the test integrands. The same
dyadic index carries the witness estimates. -/
def Permit (P : GroupSystem n) (i j : Fin n) (K : ℝ) (z : PhasePoint)
    (price budget : ℝ≥0∞) :=
  ∃ f : PairBin (n:ℝ), Residence.Test P i j K (px f) (speed f) ∧
    px f ≤ K*speed f ∧ price ≤ budget * atom K (px f) (speed f) z

lemma permit (z₀ : Stamp P i j n R H K p q z w₀) (pn : 1 ≤ (n:ℝ)) (r : 1 ≤ R)
    (k : 1 ≤ K) (c : 0 ≤ H) : Permit P i j (scaleFee R K) z w₀ (ENNReal.ofReal H) := by
  obtain ⟨f,m,g,e,s⟩ := z₀.pick pn r k c
  exact ⟨f,m,g,by rw [atom,indicator_of_mem e];exact s⟩

lemma Permit.swap (x : Permit P i j K z w₀ α) : Permit P j i K (-z) w₀ α := by
  obtain ⟨f,h,k,a⟩ := x
  refine ⟨f,h.swap,k,?_⟩
  simpa [atom,Set.indicator,Lag.box_mem] using a

lemma Permit.weigh {u h : ℝ≥0∞} (x : Permit P i j K z w₀ α) (g : u*α ≤ h) :
    Permit P i j K z (u*w₀) h := by
  obtain ⟨f,z,k,b⟩ := x
  refine ⟨f,z,k,(mul_le_mul' le_rfl b).trans ?_⟩
  rw [←mul_assoc]
  exact mul_le_mul' g le_rfl

lemma Stamp.receipt (x : Stamp P i j n (sizeR r B) (freight r B A n)
    (opening r B (sizeR r B)) p q z w₀)
    (a : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) :
    Permit P i j (limit r B) z w₀ (ENNReal.ofReal (freight r B A n)) :=
  permit x a.one a.rad (by linarith [open_four r B a.rad])
    (zero_le_one.trans a.paid)

lemma incoming (y : Admit B P μ i X) (z : Admit B P μ j Y)
    (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖(X t - Y t) - (actual P i t - actual P j t)‖ ≤ 2*thick μ n := by
  rw [sub_sub_sub_comm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (y.close t ht) (z.close t ht))

end Paper

end
end CoulombR3.Section3.TwoChords
