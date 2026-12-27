import CoulombR3.Section3.SpeedOutreach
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

lemma on_interval {μ : Measure ℝ} {a₀ b : ℝ} (law : Sync.Law μ a₀ b) :
    ∀ᵐ t ∂μ, t ∈ Icc a₀ b := by
  let := law.finite
  have m : ∀ᵐ t ∂μ, t ∉ Iic a₀ := by
    rw [ae_iff]
    simp only [not_not]
    exact (measureReal_eq_zero_iff).mp law.left
  have v : ∀ᵐ t ∂μ, t ∈ Iic b := by
    rw [ae_iff]
    apply (measureReal_eq_zero_iff).mp
    change μ.real (Iic b)ᶜ = 0
    rw [measureReal_compl measurableSet_Iic,← law.right]
    exact sub_self _
  filter_upwards [m,v] with t h k
  exact ⟨(lt_of_not_ge h).le,k⟩

include tr
lemma second_time (out₁ : Outbound B A P) (ht : s ∈ Kick.span B)
    (hit : P.N^(-(1/1000:ℝ)) ≤ Rt e B.T B.Tbar A P.t₁) :
    ∃ t ∈ Icc (-P.pulseInitialWindow e.left e.right B.Tbar) P.t₁,
      lag n < |t-s| ∧ Pins.scaleAt e t ≤ here n ^2 := by
  rw [Rend _ _ _ _ tr.nn] at hit
  let μ := e.omega B.T B.Tbar A
  have law := Sync.omega_law e tr.zero B.hT B.hTbar tr.pos tr.three
  let := law.finite
  let E := {t | lag n < |t-s|}
  have h : P.N^(-(1/1000:ℝ)) ≤ μ.real E := by
    have b : BddBelow ((fun t₀ => μ.real {t | lag P.N < |t-t₀|}) '' Icc (-B.Tbar) B.T) := by
      refine ⟨0,?_⟩
      rintro _ ⟨y,_,rfl⟩
      exact measureReal_nonneg
    exact hit.trans (csInf_le b ⟨s,ht,by rw [tr.size]; rfl⟩)
  by_contra! no
  have eq : μ.real E = μ.real (E ∩ Icc (-P.pulseInitialWindow e.left e.right B.Tbar) P.t₁) := by
    apply measureReal_congr
    filter_upwards [on_interval law] with x u
    exact (and_iff_left u).symm
  exact (out₁ e).not_ge ((h.trans_eq eq).trans (measureReal_mono (fun t h => no t h.2 h.1)))

end
end CoulombR3.Section3.VelocityTest
