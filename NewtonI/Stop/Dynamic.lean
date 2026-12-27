import NewtonI.Stop.Field

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open Pair Weights Passage FirstEquality
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {q : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}

variable (b : Known R q α₀)
namespace Known
include b

attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

lemma fields : Detect (fun x t => Smooth ((R x).earlier t)) := by
  have h : Detect (fun x t => ∀ i, ∀ u ∈ Icc 0 A.T, fieldMargin ((R x).earlier t) i u < 0) := by
    refine Detect.all fun i => Detect.interval A.D.B.hT.le (Detect.lt
      (fun x => c_field (R x) i) (fun _ => continuous_const)
      (fun y => (b.earlier (measurable_const (a:=y.1))).field i y.2) (fun _ => measurable_const))
  exact h.congr fun _ _ => (smooth_iff _).symm

lemma impulses : Detect (fun x t => Impulses ((R x).earlier t)) := by
  have h : Detect (fun x t => ∀ e : Edge A.n, ((R x).earlier t).P.I e.l e.r <
      A.b^100 * Real.sqrt (((R x).G.path e).Z*((R x).earlier t).G.w e/(A.n:ℝ))) := by
    refine Detect.all fun e => Detect.lt (fun x => c_impulse (R x) e)
      (fun x => continuous_const.mul ((continuous_const.mul ((R x).c_weight e)).div_const _).sqrt)
      (fun t => (b.earlier (measurable_const (a:=t))).impulse e) ?_
    exact fun t => (measurable_const (a:=A.b^100)).mul
      (((b.normalization e).mul ((b.earlier (measurable_const (a:=t))).weight e)).div_const (A.n:ℝ)).sqrt
  have g : Detect (fun x t => ∀ e, ¬ (R x).P.tiny e →
      ((R x).earlier t).P.I e.l e.r < A.b^100 * (R x).G.Q e) := by
    refine Detect.all fun e => Detect.imp (v:=fun x => ¬ (R x).P.tiny e) (b.tiny e).compl
      (Detect.lt (fun x => c_impulse (R x) e) (fun _ => continuous_const)
        (fun t => (b.earlier (measurable_const (a:=t))).impulse e)
        (fun _ => (measurable_const (a:=A.b^100)).mul (b.scale e)))
  exact h.and g

lemma depthClear : Detect (fun x t => DepthClear ((R x).earlier t)) := by
  change Detect (fun x t => ∀ e, ¬ (R x).P.tiny e →
    (((R x).earlier t).G.path e).φ (((R x).earlier t).G.w e) *
      ((R x).earlier t).G.θ e < (A.n:ℝ)^(R x).q.df)
  simp_rw [b.settings]
  refine Detect.all fun e => Detect.imp (v:=fun x => ¬ (R x).P.tiny e) (b.tiny e).compl
    (Detect.lt (fun x => c_depth (R x) e) (fun _ => continuous_const) ?_ (fun _ => measurable_const))
  intro t
  have j := b.earlier (measurable_const (a:=t))
  exact ((ramp_cont ((A.n:ℝ)^(0.08:ℝ)) ((A.n:ℝ)^(0.1:ℝ))).measurable.comp
    (j.weight e)).mul (j.depth e)

lemma totalClear (hc : 2 ≤ C₀) (d : ℝ) :
    Detect (fun x t => TotalClear ((R x).earlier t) C₀ d) := by
  change Detect (fun x t => sumCost ((R x).earlier t) C₀ < d*Real.log A.n)
  exact Detect.lt (fun x => c_aggregate (R x) hc) (fun _ => continuous_const)
    (fun t => (b.earlier (measurable_const (a:=t))).cost C₀) (fun _ => measurable_const)
end Known

end
end NewtonI.Stop
