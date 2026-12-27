import CoulombR3.Section3.ConfirmPrefix
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality
open PinMoment
open CoreGraph Lag Spread Residence


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K A b t s d μ : ℝ}
    {r : Coordinates.Range} {U : Pins.Calibration} {P : GroupSystem n}
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {a : V → Fin n} {w : Grid n V} {M : TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

/-- The tree slots and the two chord slots label the test graph once. -/
structure Slots (G : SimpleGraph V) (I : Type) [Fintype I] where
  edge : I → Sym2 V
  inj : Injective edge
  full : G.edgeFinset = Finset.univ.image edge

namespace Slots
variable (h : Slots G I)

lemma mem (i : I) : h.edge i ∈ G.edgeFinset := by
  rw [h.full]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma pick {e : Sym2 V} (m : e ∈ G.edgeFinset) : ∃ i, h.edge i = e := by
  rw [h.full] at m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  exact ⟨i,rfl⟩

def fill (x : W₀) (y : I → W₀) (j : Sym2 V) :=
  if p : ∃ i, h.edge i = j then y p.choose else x

lemma fill_edge (x : W₀) (y : I → W₀) (i : I) : h.fill x y (h.edge i) = y i := by
  have z : ∃ j, h.edge j = h.edge i := ⟨_,rfl⟩
  rw [fill,dite_eq_left z,h.inj z.choose_spec]

lemma fill_out (x : W₀) (y : I → W₀) {e : Sym2 V} (m : e ∉ G.edgeFinset) :
    h.fill x y e = x := by
  rw [fill,dite_eq_right]
  rintro ⟨i,rfl⟩
  exact m (h.mem i)

lemma fill_m [MeasurableSpace W₀] (x : W₀) : Measurable (h.fill x) := by
  refine Measurable.of_eval fun i => ?_
  by_cases m : i ∈ G.edgeFinset
  · obtain ⟨j,rfl⟩ := h.pick m
    simp only [fill_edge]
    exact measurable_pi_apply j
  simp only [fill_out _ _ _ m]
  exact measurable_const

lemma volume_eq {f : (Sym2 V → ℝ) → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ t : I → ℝ, f (h.fill 0 t)) = Model.timeMass G.edgeFinset f := by
  let u := fun y : Sym2 V → ℝ => y ∘ h.edge
  have g := lmarginal_image (μ:=fun _ => (volume : Measure ℝ)) h.inj Finset.univ
    (f:=f ∘ h.fill 0) (m.comp (h.fill_m 0)) 0
  rw [lmarginal_univ,← h.full] at g
  refine g.symm.trans ?_
  unfold Model.timeMass lmarginal
  refine lintegral_congr (fun z => congrArg f ?_)
  funext i
  by_cases b : i ∈ G.edgeFinset
  · obtain ⟨j,rfl⟩ := h.pick b
    exact h.fill_edge 0 _ j
  rw [h.fill_out _ _ b]
  simp [updateFinset_def,b]

lemma product (f : Sym2 V → ℝ≥0∞) :
    ∏ j ∈ G.edgeFinset, f j = ∏ i, f (h.edge i) := by
  rw [h.full,Finset.prod_image h.inj.injOn]

end Slots
end Paper

end
end CoulombR3.Section3.TwoChords
