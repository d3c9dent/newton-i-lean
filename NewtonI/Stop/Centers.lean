import NewtonI.Stop.Common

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

lemma minimumTime (e : Edge A.n) : Measurable (fun x => (R x).G.τ e) :=
  firstMin_meas (f:=fun x => (R x).P.r e.l e.r) measurable_const b.clock
    (fun x => (R x).P.origin) (fun x => ((R x).P.cy e.l e.r).norm)
    (fun _ mt ht => b.radius e.l e.r mt ht)

open PrefixMass
lemma centre (e : Edge A.n) : Measurable (fun x => recentCentre (R x) e) := by
  let f (x : X) (z : ℝ) := mass ((R x).G.μ e) (tailSet (R x).G.Δ z) (R x).P.s
  have c (x : X) : Continuous (f x) := by
    let := ((R x).G.extra e).ω.finite
    let := ((R x).G.extra e).ω.nonatomic
    exact (tails ((R x).G.μ e) (d:=(R x).G.Δ) (Real.rpow_nonneg (R x).nn.le _)).comp
      ((continuous_const (y:=(R x).P.s)).prodMk continuous_id)
  change Measurable (fun x => Pins.firstMin (-(R x).P.a.a) A.T (f x))
  simp_rw [b.params]
  refine firstMin_meas measurable_const measurable_const
    (fun _ => by linarith [α₀.back,A.D.B.hT]) (fun x => (c x).continuousOn) ?_
  intro t mt _
  exact b.omega e (E:=fun x => Iic (R x).P.s ∩ tailSet (R x).G.Δ (t x))
    (Section.inter (E:=fun x => Iic (R x).P.s) (F:=fun x => tailSet (R x).G.Δ (t x))
      (measurableSet_le measurable_snd (b.clock.comp measurable_fst))
      (measurableSet_lt (measurable_const (a:=(A.n:ℝ)^(-(3/100:ℝ))))
        (measurable_snd.sub (mt.comp measurable_fst)).abs))
end Known

end
end NewtonI.Stop
