import CoulombR3.Section3.SpeedCover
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

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

variable (num : LocalNumbers r θ η) (row : Row r.p ρ h)

variable (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

include fk seq num
include row in
lemma rare_row : Stop.Rare r B A D₀ Z M₀ (alarm r B A ρ h) := by
  obtain ⟨_,run⟩ := seq.exists
  have ap := run.panel.pos
  refine probability_bound fk run.ready.room (zero_le_one' ℝ) ?_ (seq.mono (fun _ t => t.ready))
  filter_upwards [seq,grid_count num.pos,scales r B ap,
    amount (enough num row) (baseFee r B A data.field (limit r k η))
      (base_fin r B A data.field (limit r k η)) 3] with n u j t a _
  exact file_covers (plan r n B data.field (limit r k η) ρ h θ) j
    (fun pr hit => admit u pr num row (t _ pr.pref) hit a)

/-- §3.13, p:velocitytests. The stopping event uses the original prefix masses
of the W, D and P tests. The choice of observation and time is arbitrary. -/
theorem proposition_3_16_velocitytests :
    Stop.Rare r B A D₀ Z M₀ (occurrence r B A) := by
  refine rare_split (rare_row num (dyadic r.p) fk seq) (rare_row num (star r.p) fk seq) ?_
  obtain ⟨_,j⟩ := seq.exists
  filter_upwards [seq,logs r.p j.panel.pos] with n p lg
  intro P hn hc pr hit
  exact from_shell p.panel.pos p.panel.lit.view.bound lg pr hit

end
end CoulombR3.Section3.VelocityTest
