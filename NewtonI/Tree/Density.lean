import NewtonI.Tree.Motion
import CoulombR3.Section3.VolumeInvest

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
open scoped NewtonI.Descent
variable {R : Set (CoulombR3.Section2.Particles.State A.n × Times q)}
  {f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞}
  {g : TreeVolume.Config (Ed q) → ℝ≥0∞}
  {anchors : Times q → H.verts → ℝ} {K : ℝ≥0∞}
  {ρ : Ed q → RoughPin → ℝ≥0∞}
open Weights

structure Signal where
  rate : ℝ → ℝ≥0∞
  meas : Measurable rate
  fin : ∀ t, rate t ≠ ⊤

def Signal.law (g : Signal) := volume.withDensity g.rate

def pulseSignal {s d : ℝ} (D : Weights.Density s d) : Signal where
  rate := timeRate s d D.init D.f
  meas := by
    have m : ContinuousOn (fun t => ENNReal.ofReal (D.f t)) (Ioc 0 s) :=
      ENNReal.continuous_ofReal.comp_continuousOn (D.cont.mono Ioc_subset_Icc_self)
    refine (measurable_const.indicator measurableSet_Icc).add ?_
    have a := m.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioc
    convert a using 1
    ext1 t; by_cases h : t ∈ Ioc 0 s <;> simp [h]
  fin t := by
    unfold timeRate
    simp only [Pi.add_apply,indicator]
    split_ifs <;> finiteness

def actualSignal (P : Trial A) (e : Edge A.n) : Signal := pulseSignal (P.G.extra e).ω

lemma actual_law (P : Trial A) (e : Edge A.n) : (actualSignal P e).law = P.G.μ e :=
  TreeVolume.timeLaw (P.G.path e).s (P.G.path e).d (P.G.extra e).ω.init (P.G.extra e).ω.f 

def treeSignal (P : Trial A) (q : Branch H) (e : Ed q) :=
  actualSignal P (P.label (TreeVolume.label q e))

lemma tree_law (P : Trial A) (q : Branch H) (e : Ed q) :
    (treeSignal P q e).law = P.eventμ (TreeVolume.label q e) := actual_law P _

def scaleSignal (r : ℝ≥0∞) (fin : r ≠ ⊤) (L : Signal) : Signal where
  rate t := r * L.rate t
  meas := measurable_const.mul L.meas
  fin t := ENNReal.mul_ne_top fin (L.fin t)

lemma scale_law (r : ℝ≥0∞) (fin : r ≠ ⊤) (L : Signal) :
    (scaleSignal r fin L).law = r • L.law := by
  unfold Signal.law
  exact withDensity_smul r L.meas

theorem tensor_signal {I : Type} [Fintype I] (L : I → Signal) :
    Measure.pi (fun e => (L e).law) =
      volume.withDensity (fun v : I → ℝ => ∏ e, (L e).rate (v e)) :=
  density_pi (fun _ => volume) (fun e => (L e).rate)
    (fun e => (L e).meas) (fun e t => (L e).fin t)

lemma signal_integral {I : Type} [Fintype I] (L : I → Signal) {f : (I → ℝ) → ℝ≥0∞}
    (m : Measurable f) :
    (∫⁻ v, f v ∂Measure.pi (fun e => (L e).law)) =
      ∫⁻ v, (∏ e, (L e).rate (v e))*f v := by
  rw [tensor_signal,lintegral_withDensity_eq_lintegral_mul _
    (measurable_tensor (fun e => (L e).meas)) m]
  rfl

end
end NewtonI.Tree


