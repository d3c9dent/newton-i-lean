import NewtonI.Stop.Chart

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

lemma tiny (e : Edge A.n) : MeasurableSet {x | (R x).P.tiny e} :=
  (Particles.binary_meas A.b e.l e.r).preimage b.origin

lemma radius (i j : Fin A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => (R x).P.r i j (τ x)) := by
  have c := b.read m t
  exact (((measurable_pi_apply i).comp c).fst.sub ((measurable_pi_apply j).comp c).fst).norm

lemma speed (i j : Fin A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => (R x).P.qAt i j (τ x)) := by
  have sm : Measurable (fun x : State A.n => speedScale x i j) := by
    unfold speedScale Pair.q diff CoulombR3.Section2.Particles.diff relV
    fun_prop
  exact sm.comp (b.read m t)

lemma scale (e : Edge A.n) : Measurable (fun x => (R x).G.Q e) :=
  b.speed e.l e.r measurable_const (fun x => (R x).P.zero)

lemma least (e : Edge A.n) :
    Measurable (fun x => (R x).G.p e) := by
  let f := fun x => (R x).P.r e.l e.r
  have c (x : X) : ContinuousOn (f x) (Icc 0 (R x).P.s) := ((R x).P.cy e.l e.r).norm
  have h := minValue_meas (f:=f) measurable_const b.clock (fun x => (R x).P.origin) c
    (fun _ mt ht => b.radius e.l e.r mt ht)
  convert h using 1
  funext x
  have v := (Pins.firstMin_spec (R x).P.origin (c x)).1
  exact le_antisymm ((R x).P.minimal _ _ _ v.1) (v.2 _ ((R x).P.nearest _ _))

lemma depth (e : Edge A.n) : Measurable (fun x => (R x).G.θ e) :=
  (((measurable_const (a:=(A.n:ℝ))).mul (b.least e)).mul ((b.scale e).pow_const 2)).inv

lemma delay (e : Edge A.n) : Measurable (fun x => ((R x).G.path e).d) := by
  change Measurable (fun x => min (R x).P.a.a ((R x).P.r e.l e.r 0 / (R x).G.Q e))
  simp_rw [b.params]
  exact measurable_const.min ((b.radius e.l e.r measurable_const
    (fun x => (R x).P.zero)).div (b.scale e))

lemma start (e : Edge A.n) : Measurable (fun x => ((R x).G.path e).start) :=
  (measurable_const (a:=(A.n:ℝ)⁻¹)).div (((b.radius e.l e.r measurable_const
    (fun x => (R x).P.zero)).pow_const 2).mul ((b.scale e).pow_const 2))

lemma normalization (e : Edge A.n) : Measurable (fun x => ((R x).G.path e).Z) := by
  change Measurable (fun x => (R x).P.a.A₀ * Real.log A.n)
  simp_rw [b.params]
  exact measurable_const

lemma dBase (e : Edge A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => ((R x).G.path e).D (τ x)) :=
  (measurable_const (a:=(A.n:ℝ)⁻¹)).mul (((b.radius e.l e.r m t).pow_const 3).inv)

lemma rawRate (e : Edge A.n) (m : Measurable τ) (t : ∀ x, τ x ∈ (R x).P.J) :
    Measurable (fun x => ((R x).G.path e).raw.f (τ x)) := by
  have l := b.speed e.l e.r m t
  have h : Measurable (fun x => ((R x).G.path e).W (τ x)) :=
    (((((measurable_const (a:=(1:ℝ))).add l.log.abs).pow_const 2).div l).mul (b.dBase e m t))
  exact ((measurable_const (a:=(blockLen A.T A.n)⁻¹)).mul ((measurable_const (a:=(A.n:ℝ)⁻¹)).mul
    ((b.radius e.l e.r m t).pow_const 2).inv) |>.add h).div (b.normalization e)
end Known

end
end NewtonI.Stop


