import NewtonI.Singles.Core

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
def total (X : Sample A.n → Trial A) (E : Set (Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) :=
  ∫⁻ y in E, due (X y) ch Mp t d h u ∂priorLaw A

lemma supported {I : Type} [Fintype I] (U : I → Tree.Signal)
    {B C : Set (I → ℝ)}
    (h : ∀ᵐ v : I → ℝ, (0 < ∏ i, (U i).rate (v i)) → v ∈ B → v ∈ C) :
    Measure.pi (fun i => (U i).law) B ≤ Measure.pi (fun i => (U i).law) C := by
  rw [tensor_signal U]
  have a : Measurable (fun v : I → ℝ => ∏ i, (U i).rate (v i)) :=
    Finset.measurable_prod _ (fun i _ => (U i).meas.comp (measurable_pi_apply i))
  apply measure_mono_ae
  apply (ae_withDensity_iff a).mpr
  filter_upwards [h] with v p
  exact fun d => p (pos_iff_ne_zero.mpr d)

lemma account (w : Population X E ch Mp C₀ C a)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n)
    {T : Set (Sample A.n × TreeVolume.Times t.q)} (mt : MeasurableSet T)
    (ae : ∀ᵐ p ∂(priorLaw A).prod volume, p ∈ reel X E ch Mp t d h u → p ∈ T) :
    total X E ch Mp t d h u ≤ premium bg err u g * tariff bg t *
      pay (A:=A) (fun y => clocks (X y) t.q h u) T (fun _ => 1) := by
  unfold total due pay
  have fin : premium bg err u g * tariff bg t ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ fin]
  apply mul_le_mul_right
  refine le_trans ?_ (setLIntegral_le_lintegral E _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod ae),ae_restrict_mem w.meas] with y a hy
  have k : MeasurableSet (Prod.mk y ⁻¹' T) := mt.preimage (measurable_const.prodMk measurable_id)
  let U := clocks (X y) t.q h u
  let μ := Measure.pi (fun i => (U i).law)
  refine le_trans (b:=μ (Prod.mk y ⁻¹' T)) (supported U ?_) ?_
  · filter_upwards [a] with v p
    intro pos hv
    obtain ⟨r,m⟩ := Coarse.getMarks (X y) (fromPin t h)
    exact p (mem_iUnion.mpr ⟨r,hy,hv,m,pos⟩)
  exact le_of_eq (lintegral_indicator_one k).symm

end
end NewtonI.Singles
