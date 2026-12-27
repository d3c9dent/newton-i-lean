import CoulombR3.Section3.MarkedBridge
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

/-- An upper box, the true scale test and the price attached to the
same mark. The box can concern either orientation of the edge. -/
structure Stamp (P : GroupSystem n) (i j : Fin n) (N R H K p q : ℝ)
    (z : PhasePoint) (w : ℝ≥0∞) : Prop where
  test : Residence.Test P i j K p q
  pos : Limited N p
  vel : Limited N q
  low : N^(-(1/3:ℝ)) ≤ q
  cap : q ≤ tall R
  order : p ≤ K*q
  box : z ∈ Lag.box (K*p) (K*q)
  cost : w ≤ ENNReal.ofReal (H/(p^3*q))

def opening (r : Coordinates.Range) (B : ExtendedBackground) (R : ℝ) :=
  max (4*(R+4)+3) (rawC B r+3)

lemma open_high (r : Coordinates.Range) (B : ExtendedBackground) (R : ℝ) :
    4*(R+4)+3 ≤ opening r B R := le_max_left ..
lemma open_raw (r : Coordinates.Range) (B : ExtendedBackground) (R : ℝ) :
    rawC B r+3 ≤ opening r B R := le_max_right ..

lemma open_four (r : Coordinates.Range) (B : ExtendedBackground) (v : 1 ≤ R) :
    4 ≤ opening r B R := by linarith [open_high r B R]

lemma Stamp.make (y : Point N R H p q j₀ w₀) (z : Residence.Test P i j K p q)
    (k : R+4 ≤ K) : Stamp P i j N R H K p q j₀.2 w₀ := by
  have x := z.positive
  have v := z.speed
  obtain ⟨a,b⟩ := Lag.box_mem.mp y.box
  refine ⟨z,y.pos,y.vel,y.low,y.cap,y.order.trans ?_,Lag.box_mem.mpr ⟨a.trans ?_,b.trans ?_⟩,y.bound⟩
  all_goals gcongr

lemma Stamp.swap (y : Stamp P i j N R H K p q z w₀) : Stamp P j i N R H K p q z w₀ :=
  {y with test := y.test.swap}

lemma Stamp.sign (y : Stamp P i j N R H K p q z w₀)
    (a : z' = z ∨ z' = -z) : Stamp P i j N R H K p q z' w₀ := by
  rcases a with rfl|rfl
  · exact y
  exact {y with box := by simpa [Lag.box_mem] using y.box}

def realPhase (P : GroupSystem n) (i j : Fin n) (t : ℝ) :=
  history P (pin t) i - history P (pin t) j

lemma real_scale (P : GroupSystem n) (i j : Fin n) (t : ℝ) :
    TreeVolume.scale P.N (realPhase P i j t) = P.qScale i j (pin t) := rfl

lemma stamp_raw (facts : Facts r B U A P) (neq : i ≠ j) (h : 1 ≤ R)
    (ht : t ∈ Icc (-B.Tbar) P.t₁)
    (y : Point P.N R H ‖(realPhase P i j t).1‖ (TreeVolume.scale P.N (realPhase P i j t)) j₀ w₀) :
    Stamp P i j P.N R H (opening r B R) ‖(realPhase P i j t).1‖
      (TreeVolume.scale P.N (realPhase P i j t)) j₀.2 w₀ := by
  have u : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 facts.start.2⟩
  have sep : 0 < P.r i j (pin t) := by
    have f := prefix_info facts.pr.first
    exact P.hsep i j (by rw [f.1]) neq _ (by simpa only [f.2.1] using u)
  have qp := P.qScale_pos_of_r_pos sep
  have v := open_high r B R
  have g : 1 ≤ opening r B R := by linarith
  have f : rawC B r ≤ opening r B R := by linarith [open_raw r B R]
  refine Stamp.make y ⟨sep,qp,y.low.trans (le_mul_of_one_le_left qp.le g),pin t,u,
    le_mul_of_one_le_left sep.le g,le_mul_of_one_le_left qp.le g,?_⟩ (by linarith)
  exact (facts.raw_le neq u).trans (mul_le_mul_of_nonneg_right f qp.le)
end Paper

end
end CoulombR3.Section3.TwoChords
