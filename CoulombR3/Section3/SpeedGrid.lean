import CoulombR3.Section3.SpeedAlarm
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
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

def countM (θ : ℝ) := ⌈1/θ⌉₊ + 1
def level {θ : ℝ} (i : Fin (countM θ)) := θ*i.val
lemma grid_count (hp : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, (countM θ : ℝ) ≤ (n:ℝ)^θ :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop _)

theorem grid {D : Full n} {ρ : ℝ} (hp : 0 < θ) (one : 1 < (n:ℝ))
    (low : ∃ e ∈ D.edgeSet, (n:ℝ)^(1/3-ρ) ≤ Section3.total B A (labels hn hc) e) (rp : ρ ≤ 1/100) (rn : 0 ≤ ρ) :
    ∃ i : Fin (countM θ), 1/3 - ρ ≤ level i ∧
      (SmallEdges B A (level i) hn hc D ∨ 1 ≤ level i) ∧
      ∃ e ∈ D.edgeSet, (n:ℝ)^(level i-θ) ≤ Section3.total B A (labels hn hc) e := by
  let g : ℕ → Prop := fun j => SmallEdges B A (θ*j) hn hc D ∨ 1 ≤ θ*j
  have e : ∃ j, g j := ⟨⌈1/θ⌉₊,.inr ((div_le_iff₀' hp).mp (Nat.le_ceil _))⟩
  have u : Nat.find e ≤ ⌈1/θ⌉₊ := Nat.find_min' e
    (.inr ((div_le_iff₀' hp).mp (Nat.le_ceil _)))
  let i : Fin (countM θ) := ⟨Nat.find e,Nat.lt_succ_of_le u⟩
  have a : SmallEdges B A (level i) hn hc D ∨ 1 ≤ level i := Nat.find_spec e
  have d : 1/3 - ρ ≤ level i := by
    obtain ⟨e,m,h⟩ := low
    rcases a with c|c
    · exact le_of_not_gt fun v => (Real.rpow_lt_rpow_of_exponent_lt one v).not_ge (h.trans (c e m))
    linarith
  have z : 0 < Nat.find e := Nat.pos_of_ne_zero fun h => by
    simp only [level,i,h,Nat.cast_zero,mul_zero] at d
    linarith
  have b : ¬SmallEdges B A (θ*(↑(Nat.find e - 1) : ℝ)) hn hc D :=
    fun p => Nat.find_min e (show Nat.find e - 1 < Nat.find e by omega) (.inl p)
  change ¬ ∀ j ∈ D.edgeSet, Section3.total B A (labels hn hc) j ≤ (n:ℝ)^(θ*(↑(Nat.find e-1) : ℝ)) at b
  push Not at b
  obtain ⟨j,m,t⟩ := b
  refine ⟨i,d,a,j,m,?_⟩
  have eq : level i-θ = θ*(↑(Nat.find e - 1) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ Nat.find e from z),Nat.cast_one,mul_sub,mul_one]
    rfl
  rw [eq]
  exact t.le

end
end CoulombR3.Section3.VelocityTest
