import CoulombR3.Section3.JoinedLag
import NewtonI.Spread.Conditional

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.TwoChords.Paper
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.TwoChords.Paper (Choices Channels ticks Slots marginal projection deposit excess deposit_ne two_prod)
open NewtonI.Spread (timeCharge timeCharge_m conditional Short)
variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : Physical.Edge A.n}
  {T : Set (Pins.Times A.n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

def joint (P : Trial A) (a : Route r H) (w : Choices a) (u : Fin 2 → ℝ) :=
  ∏ j, timeCharge P a (w j) (u j)

set_option maxHeartbeats 360000
lemma joint_m : Measurable (joint P a w₂) := measurable_tensor (f:=fun j => NewtonI.Spread.timeCharge P a (w₂ j)) (fun j => NewtonI.Spread.timeCharge_m (P:=P) (a:=a) (pair:=w₂ j))

lemma time_fin (u : ℝ) :
    timeCharge P a pair u ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Seed.event_ne P _)) ((Tree.actualSignal P _).fin u)

theorem two_law (P : Trial A) (h : Channels a w₂) (v : TreeVolume.Times a.q) :
    (probabilities a.q (P.eventμ)).map
      (fun x => ticks a w₂ (Specification.stitch a.q (v,x))) =
      volume.withDensity (joint P a w₂) := by
  have fin : ∀ e, IsFiniteMeasure (P.eventμ e) := P.event_finite
  let μ₀ := P.eventμ
  let ν := fun j : Rest (label a.q) => Pins.along H μ₀ j.val
  have pn (j : Rest (label a.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,μ₀,Pins.along,z] using Seed.event_ne P j.val
    simp [ν,Pins.along,z]
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  let i : Fin 2 → Rest (label a.q) := fun j => ⟨side a (w₂ j),(h.good j).out⟩
  have inj : Injective i := fun _ _ g => h.different (congrArg Subtype.val g)
  have e : (fun x => ticks a w₂ (Specification.stitch a.q (v,x))) =
      (fun x j => x (i j)) := by
    funext x j
    unfold ticks Specification.stitch
    rw [dite_eq_right (h.good j).out]
  rw [e]
  refine marginal (fun j => probability (ν j)) inj
    (d:=fun j => timeCharge P a (w₂ j)) (fun j => NewtonI.Spread.timeCharge_m (P:=P) (a:=a) (pair:=w₂ j))
    (fun j => time_fin (P:=P) (a:=a) (pair:=w₂ j)) ?_
  intro j
  rw [← NewtonI.Spread.conditional P a (w₂ j)]
  simp [ν,i,Pins.along,(h.good j).mem,μ₀]

lemma joint_ne {t : Fin 2 → ℝ} (nz : joint P a w₂ t ≠ 0) (i : Fin 2) :
    timeCharge P a (w₂ i) (t i) ≠ 0 :=
  fun e => nz (Finset.prod_eq_zero (Finset.mem_univ i) e)

theorem two_times (h : Channels a w₂)
    {f : (Fin 2 → ℝ) → ℝ≥0∞} (mf : Measurable f) (fin : β ≠ ⊤)
    (pay : β ≠ 0 → ∀ t ∈ T, project a.q t = time₀ →
      joint P a w₂ (ticks a w₂ t) ≠ 0 →
      β * joint P a w₂ (ticks a w₂ t) ≤ α * f (ticks a w₂ t)) :
    omittedIntegral a.q (P.eventμ) T time₀ ≤
      excess β (α * ∫⁻ u, f u) := by
  refine projection ?_ joint_m mf (two_law P h time₀) fin ?_
  · apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply _).comp ((stitch_meas a.q).comp
      (measurable_const.prodMk measurable_id))
  exact fun u x g => pay u _ g (project_stitch _ _ _)

end
end NewtonI.TwoChords.Paper

