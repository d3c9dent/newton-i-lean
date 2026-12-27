import NewtonI.Stop.Rates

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

open PrefixMass
lemma quant (e : Edge A.n) (m : Measurable τ) :
    Measurable (fun x => ((R x).G.extra e).quantile (τ x)) := by
  let a x := -((R x).G.path e).d
  let d x := (R x).P.s
  let v x := ((R x).G.extra e).quantile (τ x)
  have ma : Measurable a := (b.delay e).neg
  have mb : Measurable d := b.clock
  have cdf {z : X → ℝ} (mz : Measurable z) : Measurable (fun x => Sync.cdf ((R x).G.μ e) (z x)) :=
    b.omega e (E:=fun x => Iic (z x)) (measurableSet_le measurable_snd (mz.comp measurable_fst))
  apply measurable_of_Iic
  intro u
  let l x := clampAt (a x) (d x) u
  have ms : Measurable l := (measurable_const.max ma).min mb
  have eq : v ⁻¹' Iic u = {x | a x ≤ u} ∩
      {x | max 0 (min (τ x) 1) * Sync.cdf ((R x).G.μ e) (d x) ≤
        Sync.cdf ((R x).G.μ e) (l x)} := by
    ext x
    have j := ((R x).G.extra e).law
    obtain ⟨p,f⟩ := j.spec (d x) (τ x)
    change v x ≤ u ↔ a x ≤ u ∧ _ ≤ Sync.cdf _ (l x)
    erw [←f,j.strict.le_iff_le p (clamp_mem j.lt.le u)]
    exact ⟨fun hv => ⟨p.1.trans hv,le_min (hv.trans (le_max_left ..)) p.2⟩,fun ⟨av,g⟩ =>
      g.trans ((min_le_left ..).trans (max_le le_rfl av))⟩
  change MeasurableSet (v ⁻¹' Iic u)
  rw [eq]
  exact (measurableSet_le ma measurable_const).inter (measurableSet_le
    ((measurable_const.max (m.min measurable_const)).mul (cdf mb)) (cdf ms))

lemma total (e : Edge A.n) {E : X → Set ℝ} (h : Section E) :
    Measurable (fun x => (R x).G.totalD e (E x)) := by
  have v := b.comp (measurable_fst (β:=ℝ))
  exact Finset.measurable_sum e.neighbors fun f _ =>
    b.integrate (f:=fun x => ((R x).G.path f).D) (h.inter (Section.closed measurable_const b.clock))
      (fun _ => inter_subset_right) (v.dBase f (v.live measurable_snd) (fun _ => Trial.liveTime_mem _ _))

lemma spread (e : Edge A.n) : Measurable (fun x => (R x).G.R e) := by
  let f (x : X) (z : ℝ) := mass ((R x).G.μ e) (tailSet (R x).G.Δ z) (R x).P.s
  have c (x : X) : Continuous (f x) := by
    let := ((R x).G.extra e).ω.finite
    let := ((R x).G.extra e).ω.nonatomic
    exact (tails ((R x).G.μ e) (d:=(R x).G.Δ) (Real.rpow_nonneg (R x).nn.le _)).comp
      ((continuous_const (y:=(R x).P.s)).prodMk continuous_id)
  have j : -α₀.a ≤ A.T := by linarith [A.D.B.hT,α₀.back]
  have v : Measurable (fun x => minValue (-α₀.a) A.T (f x)) := by
    refine minValue_meas measurable_const measurable_const (fun _ => j)
      (fun x => (c x).continuousOn) ?_
    intro t mt _
    exact b.omega e (E:=fun x => Iic (R x).P.s ∩ tailSet (R x).G.Δ (t x))
      (Section.inter (E:=fun x => Iic (R x).P.s) (F:=fun x => tailSet (R x).G.Δ (t x))
        (measurableSet_le measurable_snd (b.clock.comp measurable_fst))
        (measurableSet_lt (measurable_const (a:=(A.n:ℝ)^(-(3/100:ℝ))))
          (measurable_snd.sub (mt.comp measurable_fst)).abs))
  convert v using 1
  funext x
  change sInf (f x '' Icc (-(R x).P.a.a) A.T) = _
  rw [b.params]
  obtain ⟨z,hz,ez,lz⟩ := isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr j) (c x).continuousOn
  have t := (Pins.firstMin_spec j (c x).continuousOn).1
  exact ez.trans (le_antisymm (lz _ t.1) (t.2 z hz))
end Known

end
end NewtonI.Stop

