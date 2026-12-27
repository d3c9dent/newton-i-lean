import NewtonI.Spread.Match
import NewtonI.Seed.Projection

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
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
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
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


def tick (a : Route r H) (v : TreeVolume.Times a.q) (w : a.J.verts × a.J.verts)
    (x : Rest (label a.q) → ℝ) := stitch a.q (v,x) (side a w)

def timeCharge (P : Trial A) (a : Route r H) (w : a.J.verts × a.J.verts) (t : ℝ) :=
  (P.eventμ (side a w) univ)⁻¹ *
    (Tree.actualSignal P (P.label (side a w))).rate t

lemma timeCharge_m : Measurable (timeCharge P a pair) :=
  measurable_const.mul (Tree.actualSignal P _).meas

lemma conditional (P : Trial A) (a : Route r H) (w : a.J.verts × a.J.verts) :
    probability (P.eventμ (side a w)) = volume.withDensity (timeCharge P a w) := by
  let e := side a w
  change _ = volume.withDensity ((P.eventμ e univ)⁻¹ • (Tree.actualSignal P (P.label e)).rate)
  rw [withDensity_smul _ (Tree.actualSignal P (P.label e)).meas]
  exact congrArg (fun μ : Measure ℝ => (P.eventμ e univ)⁻¹ • μ) (Tree.actual_law P _).symm

theorem omitted_law (v : TreeVolume.Times a.q)
    {T : Set (Pins.Times A.n)} {test : a.J.verts × a.J.verts → ℝ → ℝ≥0∞}
    (m : ∀ w, Measurable (test w)) (pay : ∀ t ∈ T, project a.q t = v →
      ∃ w, loose a w ∧ (timeCharge P a w (t (side a w)) ≤ test w (t (side a w)) ∨
         1 ≤ ∫⁻ u, test w u)) :
    omittedIntegral a.q P.eventμ T v ≤ ∑ w, ∫⁻ u, test w u := by
  have fin : ∀ e, IsFiniteMeasure (P.eventμ e) := P.event_finite
  let μ := P.eventμ
  let ν := fun j : Rest (label a.q) => Pins.along H μ j.val
  have pn (j : Rest (label a.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,μ,Pins.along,z] using Seed.event_ne P j.val
    simp [ν,Pins.along,z]
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  have f₃ : IsProbabilityMeasure (probabilities a.q μ) := by
    change IsProbabilityMeasure (Measure.pi fun j => probability (ν j)); infer_instance
  refine omitted_sum (keep:=loose a) (time:=tick a v)
    (density:=timeCharge P a) m (prob_le_one (μ:=probabilities a.q μ)) ?_
    (fun _ _ => timeCharge_m) ?_ (fun x g => pay _ g (project_stitch _ _ _))
  · intro w h
    exact (measurable_pi_apply _).comp ((stitch_meas a.q).comp
      (measurable_const.prodMk measurable_id))
  intro w h
  let j : Rest (label a.q) := ⟨side a w,h.out⟩
  have e : tick a v w = Function.eval j := by
    funext x
    unfold tick stitch
    rw [dite_eq_right h.out]
  rw [e,←conditional]
  refine (measurePreserving_eval (fun j => probability (ν j)) j).map_eq.trans ?_
  simp [ν,j,Pins.along,h.mem,μ]

end
end NewtonI.Spread

