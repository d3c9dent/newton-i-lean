import CoulombR3.Section3.JoinedLaw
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

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

lemma joint_ne {t : Fin 2 → ℝ} (nz : joint a B A hn hc w₂ t ≠ 0) (i : Fin 2) :
    timeCharge a B A hn hc (w₂ i) (t i) ≠ 0 :=
  fun e => nz (Finset.prod_eq_zero (Finset.mem_univ i) e)

lemma deposit_ne {p : I → RoughPin} (nz : deposit ρ p ≠ 0) (i : I) :
    ρ i (p i) ≠ 0 :=
  fun e => nz (Finset.prod_eq_zero (Finset.mem_univ i) e)

def factor (r : Coordinates.Range) (B : ExtendedBackground) (A μ : ℝ) (n l : ℕ) :=
  trunk r B A n ^ l * cost r B A μ n ^ 2

include vc in
theorem two_times (ap : 0 < A) (h : Channels a w₂)
    {f : (Fin 2 → ℝ) → ℝ≥0∞} (mf : Measurable f) (fin : β ≠ ⊤)
    (pay : β ≠ 0 → ∀ t ∈ T, project a.q t = time₀ →
      joint a B A hn hc w₂ (ticks a w₂ t) ≠ 0 →
      β * joint a B A hn hc w₂ (ticks a w₂ t) ≤ α * f (ticks a w₂ t)) :
    omittedIntegral a.q (FirstEquality.clocks B A hn hc) T time₀ ≤
      excess β (α * ∫⁻ u, f u) := by
  refine projection ?_ joint_m mf (two_law vc ap h time₀) fin ?_
  · apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply _).comp ((stitch_meas a.q).comp
      (measurable_const.prodMk measurable_id))
  exact fun u x g => pay u _ g (project_stitch _ _ _)

lemma two_prod {a₁ : I → ℝ≥0∞} {a₂ : Fin 2 → ℝ≥0∞}
    (h : ∏ i, (Sum.elim a₁ a₂) i ≤
      (∏ i : I ⊕ Fin 2, Sum.elim (fun _ => α) (fun _ => β) i) * γ) :
    (∏ i, a₁ i) * (∏ i, a₂ i) ≤ (α ^ Fintype.card I * β ^ 2) * γ := by
  simpa only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] using h
end Paper

end
end CoulombR3.Section3.TwoChords
