import NewtonI.Spread.Bridge
import NewtonI.Seed.Source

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

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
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


open NewtonI.Seed ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {X : Ω → Trial A} {q₀ : Settings} {σ : Passage.Arc.Parameters}

lemma productB (f : Ω → I → Measure ℝ) (m : ∀ i, Measurable (fun x => f x i))
    (p : ∀ x i, IsProbabilityMeasure (f x i)) :
    Measurable fun x => Measure.pi (f x) := by
  haveI := p
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter (C:=fun t _ => Measurable fun x => Measure.pi (f x) t)
    generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨u,h,rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => Measure.measurable_measure.mp (m i) _ (h i (mem_univ _))
  · intro t mt ih
    simp_rw [measure_compl mt (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub ih
  · intro u d h ih
    simp_rw [measure_iUnion d h]
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup (fun s => Finset.measurable_sum s fun i _ => ih i)

lemma eventLawB (b : Stop.Known X q₀ σ) (e : PairId A.n) :
    Measurable fun x => (X x).eventμ e := by
  have eq (x : Ω) : (X x).eventμ e = (Tree.actualSignal (X x) ((X x).label e)).law :=
    (Tree.actual_law ..).symm
  apply Measure.measurable_of_measurable_coe
  intro s ms
  simp_rw [eq,Tree.Signal.law,withDensity_apply _ ms]
  exact (Plain.by_label b e).lintegral_prod_right'

lemma omittedB (b : Stop.Known X q₀ σ) (q : Branch H) :
    Measurable fun x => probabilities q (X x).eventμ := by
  unfold probabilities
  apply productB
  case p =>
    intro x j
    haveI : ∀ i, IsFiniteMeasure ((X x).eventμ i) := (X x).event_finite
    apply normalized
    by_cases d : j.val ∈ H.edgeSet
    · simpa [Pins.along,d] using event_ne (X x) j.val
    simp [Pins.along,d]
  intro j
  by_cases d : j.val ∈ H.edgeSet
  · simp only [Pins.along,if_pos d]
    refine Measure.measurable_of_measurable_coe _ ?_
    intro s ms
    have m := Measure.measurable_measure.mp (eventLawB b j.val)
    simp only [probability,Measure.smul_apply,smul_eq_mul]
    exact (m _ MeasurableSet.univ).inv.mul (m _ ms)
  simp only [Pins.along,if_neg d]
  exact measurable_const

lemma omittedIntegralB (b : Stop.Known X q₀ σ) (q : Branch H)
    (T : Ω → Set (Pins.Times A.n)) (m : MeasurableSet {v : Ω × Pins.Times A.n | v.2 ∈ T v.1}) :
    Measurable fun v : Ω × TreeVolume.Times q => omittedIntegral q (X v.1).eventμ (T v.1) v.2 := by
  let Y := Rest (TreeVolume.label q) → ℝ
  let κ : Kernel (Ω × TreeVolume.Times q) Y :=
    ⟨fun v => probabilities q (X v.1).eventμ,(omittedB b q).comp measurable_fst⟩
  haveI : IsMarkovKernel κ := ⟨fun v => prob_law _ _⟩
  have a : Measurable (fun z : (Ω × TreeVolume.Times q) × Y =>
      (z.1.1,stitch q (z.1.2,z.2))) :=
    measurable_fst.fst.prodMk ((stitch_meas q).comp (measurable_fst.snd.prodMk measurable_snd))
  exact Kernel.measurable_kernel_prodMk_left (κ:=κ) (m.preimage a)

end
end NewtonI.Spread

