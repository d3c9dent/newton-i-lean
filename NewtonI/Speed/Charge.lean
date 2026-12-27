import NewtonI.Speed.Rates

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}

abbrev localLaw (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ) (t : Pass bg h₀ H) :=
  (Measure.pi (law Q ch a t)).prod (volume : Measure PhasePoint)

def bundle (ch : FixedChoice bg err h₀) (a : ℝ) :=
  ENNReal.ofReal (fixedMass ch a) ^ (seedLimit bg + 1)

lemma bundle_fin (ch : FixedChoice bg err h₀) (a : ℝ) : bundle ch a ≠ ⊤ :=
  ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma card_core (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg) :
    Fintype.card (Core t.q t.J) ≤ seedLimit bg + 1 :=
  (Fintype.card_le_of_injective (fun i => (place t i).val)
    (Subtype.val_injective.comp (place t).injective)).trans (Route.inside_size size)

lemma ball (m : Physical.Matches bg A A.n) (p : 0 < W)
    (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg)
    (dp : height t u ≤ height t v) (ne : u ≠ v)
    (slot : (place t j).val = v) (h : Admits A W tm u v S)
    (g : Core t.q t.J → RoughPin) (z₁ : PhasePoint) (s : ℝ) (r : R3) (R : ℝ) :
    roughPinVelocityLaw R {w | (update g j (s,r,w),z₁) ∈ S} ≤
      ENNReal.ofReal (257*unitBallVolumeR3*(diamCost bg*W)^2) := by
  by_cases e : ∃ w', (update g j (s,r,w'),z₁) ∈ S
  · obtain ⟨w',i'⟩ := e
    refine (measure_mono ?_).trans (roughPinVelocityLaw_ball R w' (mul_pos (diam_pos bg) p))
    intro w i
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact fibre_diameter m p.le size dp ne slot h g z₁ s r w w' i i'
  simp [Set.eq_empty_of_forall_notMem (s:={w | (update g j (s,r,w),z₁) ∈ S})
    (fun w m => e ⟨w,m⟩)]

variable (sheet : Sheet Q ch Mp C₀ a t)
include sheet

lemma Sheet.root (ms : MeasurableSet S)
    (inside : ∀ y ∈ S, y.2 ∈ box bg h₀ C₀ A.n)
    (cost : ∀ z : PhasePoint, Measure.pi (law Q ch a t) {b | (b,z) ∈ S} ≤ K) :
    localLaw Q ch a t S ≤ boxFee bg h₀ C₀ * power A.n (3*dg bg err/2) * K := by
  have := sheet.fin
  let Y := box bg h₀ C₀ A.n
  have m : MeasurableSet Y := measurableSet_closedBall.prod measurableSet_closedBall
  rw [←box_volume,localLaw,Measure.prod_apply_symm ms]
  calc
    _ ≤ ∫⁻ z, Y.indicator (fun _ => K) z ∂volume := by
      refine lintegral_mono fun z => ?_
      change Measure.pi (law Q ch a t) {b | (b,z) ∈ S} ≤ _
      by_cases h : z ∈ Y
      · rw [indicator_of_mem h]
        exact cost z
      have e : {b | (b,z) ∈ S} = ∅ :=
        Set.eq_empty_of_forall_notMem fun b i => h (inside (b,z) i)
      rw [e,measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator m,setLIntegral_const,mul_comm]

lemma Sheet.point (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg)
    (ms : MeasurableSet S) (z₀ : PhasePoint) (j : Core t.q t.J)
    (cost : ∀ g, law Q ch a t j {p | (update g j p,z₀) ∈ S} ≤ K) :
    Measure.pi (law Q ch a t) {b | (b,z₀) ∈ S} ≤ K * bundle ch a := by
  have := sheet.fin
  have m : MeasurableSet {b | (b,z₀) ∈ S} := (measurable_id.prodMk measurable_const) ms
  exact (roughPi_update_fiber _ j _ m cost).trans
    (mul_le_mul_right (many (show 1 ≤ fixedMass ch a from le_max_left ..)
      (card_core size) sheet.mass _) _)

lemma Sheet.sliced (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg)
    (ms : MeasurableSet S) (z₀ : PhasePoint) (c : Clear t)
    (p : 0 < W) (dp : height t u ≤ height t v) (ne : u ≠ v) (h : Admits A W tm u v S) :
    Measure.pi (law Q ch a t) {b | (b,z₀) ∈ S} ≤
      power A.n (300*nu bg) * ENNReal.ofReal (bg.T - -a) *
       ENNReal.ofReal (257*unitBallVolumeR3*(diamCost bg*W)^2) * bundle ch a := by
  have d := VelocityTest.deeper_pos t.twigs dp ne
  obtain ⟨j,slot⟩ := recorded t v (fun e => by rw [e,dist_self] at d;omega)
  apply sheet.point size ms z₀ j
  intro g
  have m : MeasurableSet {b | (b,z₀) ∈ S} := (measurable_id.prodMk measurable_const) ms
  obtain ⟨m₀,i,w⟩ := (sheet.control j.val).dom
  rw [←sheet.m.2.1]
  refine (rough_ordinary_pin_fiber (zero_lt_one.trans_le (ceilingR_one sheet.sound))
    _ m₀ w ?_ (fun s _ r => ball sheet.m p size dp ne slot h g z₀ s r _)).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (sheet.density (c j))) _) _)
  apply MeasurableSet.preimage m
  apply Measurable.of_eval
  intro b
  by_cases t : b = j
  · simp [t]; exact measurable_id
  simp only [update_of_ne t]; exact measurable_const


end
end NewtonI.Speed

