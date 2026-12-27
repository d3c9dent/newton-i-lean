-- Adapted from CoulombR3/Section3/ConfirmIntegral.lean for Newton prefixes.
import NewtonI.Confirm.Borel
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open FirstEquality
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.Lag (box box_mem box_m)
open NewtonI.Lag
open CoulombR3.Section3.Spread
open NewtonI.TwoChords.Residence
open CoulombR3.Section3.TwoChords.Residence (base thick thin)
open CoulombR3.Section3.TwoChords.Paper (speed speed_pos speed_top Slots)
open NewtonI.Timing
open NewtonI.Physical (Trial)


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K b t s d μ : ℝ}
    {A : Cover.Family} {P : Trial A}
    {L₁ : NewtonI.TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
    {a : V → Fin A.n} {w : Grid n V} {M : NewtonI.TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

variable {Z₁ : Ω → V → PhasePoint} {Y₁ : Ω → V → ℝ → PhasePoint} {τ₁ : Ω → Sym2 V → ℝ}

theorem two_sums {J : Type} [Fintype J] {D : Type} [MeasurableSpace D]
    (ν : Measure Ω) (ρ : Measure D) [SFinite ρ] (g : J → Ω → D → ℝ≥0∞)
    (mg : ∀ i, Measurable (uncurry (g i)))
    (u : ∀ i, (∫⁻ x, ∫⁻ y, g i x y ∂ρ ∂ν) ≤ α) :
    (∫⁻ x, ∫⁻ y, ∑ i, g i x y ∂ρ ∂ν) ≤ Fintype.card J * α := by
  have s (x : Ω) : (∫⁻ y, ∑ i, g i x y ∂ρ) = ∑ i, ∫⁻ y, g i x y ∂ρ :=
    lintegral_finsetSum _ (fun i _ => (mg i).of_uncurry_left)
  simp_rw [s]
  have mp (i) : Measurable fun x => ∫⁻ y, g i x y ∂ρ := (mg i).lintegral_prod_right'
  rw [lintegral_finsetSum _ (fun i _ => mp i)]
  exact (Finset.sum_le_sum (fun i _ => u i)).trans_eq (by simp)

lemma time_sums {J : Type} [Fintype J] (ν : Measure Ω)
    (g : J → Ω → (Sym2 V → ℝ) → ℝ≥0∞)
    (mg : ∀ i, Measurable (uncurry (g i)))
    (u : ∀ i, (∫⁻ x, Model.timeMass E (g i x) ∂ν) ≤ α) :
    (∫⁻ x, Model.timeMass E (fun s => ∑ i, g i x s) ∂ν) ≤ Fintype.card J * α := by
  let ρ := Measure.pi fun _ : E => (volume : Measure ℝ)
  let f (i : J) (x) (s : E → ℝ) := g i x (updateFinset 0 E s)
  have f₀ (i) : Measurable (uncurry (f i)) :=
    (mg i).comp (measurable_fst.prodMk (measurable_updateFinset.comp measurable_snd))
  exact two_sums ν ρ f f₀ u

lemma grid_sum (ν : Measure Ω)
    (g : Grid n V → Ω → (Sym2 V → ℝ) → ℝ≥0∞)
    (mg : ∀ i, Measurable (uncurry (g i)))
    (u : ∀ i, l.valid G S i → (∫⁻ x, Model.timeMass E (g i x) ∂ν) ≤ α) :
    (∫⁻ x, Model.timeMass E (fun s => ∑ i : Grid n V, if l.valid G S i then g i x s else 0) ∂ν)
      ≤ Fintype.card (Grid n V)*α := by
  refine time_sums ν (fun i x s => if l.valid G S i then g i x s else 0) ?_ ?_
  · intro i
    exact Measurable.ite (Known.const _) (mg i) measurable_const
  intro i
  by_cases a : l.valid G S i
  · simpa only [ite_eq_left a] using u i a
  simp [a,Model.timeMass,lmarginal]

end Paper

end
end NewtonI.TwoChords
