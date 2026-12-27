import NewtonI.Plain.Population

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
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
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

open scoped NewtonI.Descent
variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ}
variable (w : Population X E ch Mp C₀ C a)

abbrev priorLaw (A : Cover.Family) := Descent.samples A.D.B (Fin A.n)

def amount (X : Sample A.n → Trial A) (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (D₀ : Full A.n) (f₀ : ℕ → ℝ) (t : Entry bg h₀ g H) (d : Badge A t) :=
  ∫⁻ y in E, invoice (X y) ch Mp D₀ f₀ t d ∂priorLaw A

lemma law_ac (P : Trial A) (q : Branch H) :
    Measure.pi (fun i => (treeSignal P q i).law) ≪ (volume : Measure (TreeVolume.Times q)) := by
  let U := treeSignal P q
  have e : Measure.pi (fun i => (U i).law) =
      volume.withDensity (fun v : TreeVolume.Times q => ∏ i, (U i).rate (v i)) :=
    density_pi (fun _ => volume) (fun i => (U i).rate) (fun i => (U i).meas) (fun i => (U i).fin)
  exact e.symm ▸ withDensity_absolutelyContinuous _ _

include w
lemma Population.account (t : Entry bg h₀ g H) (d : Badge A t)
    {T : Set (Sample A.n × TreeVolume.Times t.q)} (mt : MeasurableSet T)
    (ae : ∀ᵐ p ∂(priorLaw A).prod volume, p ∈ observation X E ch Mp D₀ f₀ t d → p ∈ T) :
    amount X E ch Mp D₀ f₀ t d ≤ tariff bg t *
      pay (A:=A) (fun y => treeSignal (X y) t.q) T (fun _ => 1) := by
  unfold amount invoice pay
  rw [lintegral_const_mul' (tariff bg t) _ (show tariff bg t ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply mul_le_mul_right
  refine le_trans ?_ (setLIntegral_le_lintegral E _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod ae),ae_restrict_mem w.meas] with y a hy
  have h : MeasurableSet (Prod.mk y ⁻¹' T) := mt.preimage (measurable_const.prodMk measurable_id)
  let μ := Measure.pi (fun i => (treeSignal (X y) t.q i).law)
  refine le_trans (b:=μ (Prod.mk y ⁻¹' T)) (measure_mono_ae ?_) ?_
  · filter_upwards [(law_ac (X y) t.q).ae_le a] with v u
    intro hv
    exact u ⟨hy,hv⟩
  exact le_of_eq (lintegral_indicator_one h).symm

end
end NewtonI.Plain

