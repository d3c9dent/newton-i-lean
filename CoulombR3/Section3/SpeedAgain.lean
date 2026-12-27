import CoulombR3.Section3.SpeedTheorem
import CoulombR3.Section3.SpeedTerminal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Specification.Diagram
variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
    {v₀ : Ed q → RoughPin} {σ : Finset (Ed q)} {turn : Orientation q}
    {tree₀ : q.tree.IsTree} {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}
    {μ : H.verts → Measure RoughPin}
theorem compact_exists {Ω : Type*} [MeasurableSpace Ω]
    {T η s : ℝ} (hT : s ≤ T) (hη : 0 ≤ η)
    (d : Ω → Icc s T → ℝ)
    (hm : ∀ t, Measurable (fun w₁ => d w₁ t))
    (hc : ∀ w₁, Continuous (d w₁)) (_hn : ∀ w₁ t, 0 ≤ d w₁ t) :
    MeasurableSet {w₁ | ∃ t : Icc s T, d w₁ t ≤ η} := by
  let : Nonempty (Icc s T) := ⟨⟨s,le_rfl,hT⟩⟩
  let F (t : Icc s T) (w₁ : Ω) := ENNReal.ofReal (d w₁ t)
  have hme : Measurable (fun w₁ => ⨅ t, F t w₁) := by
    have hh := measurable_iInf_of_upperSemicontinuous (f := F)
      (fun t => (hm t).ennreal_ofReal)
      (fun w₁ => (ENNReal.continuous_ofReal.comp (hc w₁)).upperSemicontinuous)
    have he : (fun w₁ => ⨅ t, F t w₁) = ⨅ t, F t := funext fun w₁ => iInf_apply.symm
    exact he.symm ▸ hh
  have he : {w₁ | ∃ t : Icc s T, d w₁ t ≤ η} =
      {w₁ | (⨅ t, F t w₁) ≤ ENNReal.ofReal η} := by
    ext w₁
    constructor
    · rintro ⟨t,ht⟩
      exact (iInf_le (fun t => F t w₁) t).trans (ENNReal.ofReal_le_ofReal ht)
    · intro h
      obtain ⟨t, _, ht⟩ := (isCompact_univ : IsCompact (univ : Set (Icc s T))).exists_isMinOn
        Set.univ_nonempty (hc w₁).continuousOn
      have ht' : F t w₁ ≤ ⨅ q, F q w₁ := le_iInf (fun q => ENNReal.ofReal_le_ofReal (ht (mem_univ q)))
      exact ⟨t, (ENNReal.ofReal_le_ofReal_iff hη).mp (ht'.trans h)⟩
  rw [he]
  exact measurableSet_le hme measurable_const

def lag (N : ℝ) := N ^ (-(3/100:ℝ))
def step (N : ℝ) := 4 * TreeVolume.allowance N
def again (r : Coordinates.Range) (B : ExtendedBackground) (C : ℝ) (L : RoughSpatialField)
    (j : Diagram q J root) (i₀ i₁ : J.verts) : Set (Tape J) :=
  {p | j.globalAt r B C L p.2 p.1 ∧
    ∃ t ∈ Kick.span B, lag n ≤ |t - (p.1 i₀).1| ∧ j.gap B L i₀ i₁ p t ≤ step n}

lemma again_m (j : Diagram q J root) :
    MeasurableSet (again r B C L j i₀ i₁) := by
  let d (p : Tape J) (t : Icc (-B.Tbar) B.T) :=
    max 0 (max (lag n - |(t:ℝ) - (p.1 i₀).1|) (j.gap B L i₀ i₁ p t - step n))
  have hm (t : Icc (-B.Tbar) B.T) : Measurable fun p => d p t :=
    measurable_const.max ((measurable_const.sub
      (measurable_const.sub ((measurable_pi_apply i₀).comp measurable_fst).fst).abs).max
      (((j.path_m B L i₀ t.property).fst.sub (j.path_m B L i₁ t.property).fst).norm.sub measurable_const))
  have cm (p : Tape J) : Continuous (d p) :=
    continuous_const.max ((continuous_const.sub (continuous_subtypeVal.sub continuous_const).abs).max
      ((continuousOn_iff_continuous_domRestrict.mp
        ((j.path_c B L p i₀).fst.sub (j.path_c B L p i₁).fst).norm).sub continuous_const))
  have e : again r B C L j i₀ i₁ = {p : Tape J | j.globalAt r B C L p.2 p.1} ∩
      {p | ∃ t, d p t ≤ 0} := by
    ext p
    simp only [again,mem_inter_iff,mem_ofPred_eq,d,max_le_iff,le_refl,true_and,sub_nonpos,
      Subtype.exists,exists_prop,Kick.span]
  rw [e]
  exact (j.global_m r B C L).inter
    (compact_exists ((Kick.zero B).1.trans (Kick.zero B).2) le_rfl d hm cm (fun _ _ => le_max_left ..))

end
end CoulombR3.Section3.VelocityTest
