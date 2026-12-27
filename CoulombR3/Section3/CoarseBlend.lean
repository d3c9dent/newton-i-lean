import CoulombR3.Section3.CoarseRoot
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

def rootTime (B : ExtendedBackground) (s : ℝ) : Kick.span B :=
  projIcc _ _ ((Kick.zero B).1.trans (Kick.zero B).2) s

def pos39 (B : ExtendedBackground) (L : RoughSpatialField) (j : Board q x)
    (p : H.verts → RoughPin) (s : Kick.span B) (z : PhasePoint) :=
  reset B j.tree x j.marks L p s.property z

def image39 (B : ExtendedBackground) (L : RoughSpatialField)
    (j : Board q x) (p : H.verts → RoughPin) (s : ℝ) (z : PhasePoint) :=
  pos39 B L j p (rootTime B s) z

lemma image39_eq (B : ExtendedBackground) (L : RoughSpatialField) (j : Board q x)
    (p : H.verts → RoughPin) {s : ℝ} (hs : s ∈ Kick.span B) (z : PhasePoint) :
    image39 B L j p s z = reset B j.tree x j.marks L p hs z := by
  have u : rootTime B s = ⟨s,hs⟩ := projIcc_of_mem _ hs
  unfold image39
  rw [u]; rfl


lemma fuse_sheets {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] {p : X → Y} (mp : MeasurePreserving p μ ν)
    (sheets : I → Set (Y × PhasePoint)) (ms : ∀ i, MeasurableSet (sheets i))
    (E : Set (X × PhasePoint)) (mE : MeasurableSet E)
    (h : I → X → PhasePoint → PhasePoint) (hp : ∀ i a, MeasurePreserving (h i a) volume volume)
    (cover : ∀ a z, (a,z) ∈ E → ∃ i, (p a,h i a z) ∈ sheets i)
    {K : ℝ≥0∞} (cost : ∀ i, (ν.prod volume) (sheets i) ≤ K) :
    (μ.prod volume) E ≤ (Fintype.card I:ℝ≥0∞)*K := by
  let F := Prod.map p (id : PhasePoint → PhasePoint)
  have t := mp.prod (MeasurePreserving.id (volume : Measure PhasePoint))
  let R (i : I) := F ⁻¹' sheets i
  have m (i : I) : MeasurableSet (R i) := (ms i).preimage t.measurable
  let f (i : I) (a : X) := volume (Prod.mk a ⁻¹' R i)
  have fm (i : I) : Measurable (f i) := measurable_measure_prodMk_left (m i)
  rw [Measure.prod_apply mE]
  refine (lintegral_mono (g:=fun a => ∑ i, f i a) ?_).trans ?_
  · intro a
    let G i := Prod.mk (p a) ⁻¹' sheets i
    have sub : Prod.mk a ⁻¹' E ⊆ ⋃ i, h i a ⁻¹' G i := by
      intro z b
      obtain ⟨i,u⟩ := cover a z b
      exact Set.mem_iUnion.mpr ⟨i,u⟩
    refine ((measure_mono sub).trans (measure_iUnion_fintype_le _ _)).trans ?_
    apply Finset.sum_le_sum
    intro i _
    have w₁ : MeasurableSet (G i) := measurable_prodMk_left (ms i)
    have e : volume (h i a ⁻¹' G i) = volume (G i) := (hp i a).measure_preimage w₁.nullMeasurableSet
    exact e.le
  rw [lintegral_finsetSum _ (fun i _ => fm i)]
  have s₁ : ∀ i, (∫⁻ a, f i a ∂μ) ≤ K := by
    intro i
    unfold f
    rw [←Measure.prod_apply (m i)]
    exact (t.measure_preimage (ms i).nullMeasurableSet).trans_le (cost i)
  exact (Finset.sum_le_sum (fun i _ => s₁ i)).trans (by simp)

theorem blend {I : Type} [Fintype I] (menu : I → Board q x)
    (tree : q.tree.IsTree) (away : Away o x) (data : RoughFieldData B.Tbar B.T)
    (ν : Ed q → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)]
    (s : (Ed q → RoughPin) → ℝ) (E : Set (Config (Ed q))) (mE : MeasurableSet E)
    (test : ∀ a z, (a,z) ∈ E → ∃ i, plant tree away a ∈ (menu i).event w B C data.field
      (image39 B data.field (menu i) (plant tree away a) (s a) z))
    (law : BranchLaw w B A x (assign tree x ν))
    (cost : ∀ i z, Measure.pi (assign tree x ν) ((menu i).event w B C data.field z) ≤
      cost39 w B A q r₀) :
    ((Measure.pi ν).prod volume) E ≤
      (Fintype.card I:ℝ≥0∞)*(volume39 w B C * cost39 w B A q r₀) := by
  let := law.finite
  refine fuse_sheets (plant_mp tree away ν) (fun i => (menu i).sheets w B C data.field)
    (fun i => (menu i).joint w B C data.field) E mE
    (fun i a => image39 B data.field (menu i) (plant tree away a) (s a))
    (fun i a => ?_) test (fun i => (menu i).integrate (cost i))
  exact reset_mp (menu i).tree x (menu i).marks data (plant tree away a) (rootTime B (s a)).property

end
end CoulombR3.Section3.TreeVolume
