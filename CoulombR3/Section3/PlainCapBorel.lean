import CoulombR3.Section3.PlainCases
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

lemma cycleRankB (w : X → Sym2 V → ℝ) (H : G.Subgraph)
    (u : ∀ e ∈ H.edgeSet, Measurable fun x => w x e) :
    Measurable fun z : X × ℝ => (cycleRankAbove (w z.1) H z.2 : ℝ) := by
  let f := fun (z : X × ℝ) (e : Sym2 V) => e ∈ H.edgeSet ∧ z.2 < w z.1 e
  apply measurable_bits f
  · intro e
    by_cases v : e ∈ H.edgeSet
    · exact (Known.const _).both (Known.lt measurable_snd ((u e v).comp measurable_fst))
    simp only [f,v,false_and]; exact Known.const _
  intro x y l
  have eq : subgraphAbove (w x.1) H x.2 = subgraphAbove (w y.1) H y.2 := by
    apply SimpleGraph.Subgraph.ext
    · rfl
    funext i j; exact propext (l s(i,j))
  unfold cycleRankAbove
  rw [eq]

lemma capB (w : X → Sym2 V → ℝ) (H : G.Subgraph) (p : 0 < M)
    (u : ∀ e ∈ H.edgeSet, Measurable fun x => w x e)
    (v : ∀ x, ∀ e ∈ H.edgeSet, 0 ≤ w x e) :
    Measurable fun x => capFactor M (w x) H := by
  have z := ((cycleRankB w H u).div measurable_snd).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioi M))
  have r := funext fun x => negLogCap_eq_integral M p (w x) H (v x)
  unfold capFactor
  simp_rw [show ∀ x, negLogCap M (w x) H =
    ∫ t in Ioi M, (cycleRankAbove (w x) H t : ℝ) / t from congrFun r]
  exact Real.continuous_exp.measurable.comp z.measurable.neg

lemma weightB (w : X → Sym2 V → ℝ) (l : X → Sym2 V → Fin m → ℝ)
    (H : ConnStampedSubgraph G (Fin m)) (p : 0 < M) (D Z L : ℝ)
    (u : ∀ e ∈ H.1.sub.edgeSet, Measurable fun x => w x e)
    (v : ∀ x, ∀ e ∈ H.1.sub.edgeSet, 0 ≤ w x e)
    (s : ∀ e ∈ H.1.sub.edgeSet, ∀ j, Measurable fun x => l x e j) :
    Measurable fun x => weightP M D Z L (w x) (l x) H := by
  unfold weightP
  refine (measurable_const.mul (capB w H.1.sub p u v)).mul ?_
  unfold edgeWeightProd
  apply Finset.measurable_prod
  intro e b
  rw [Section2.mem_edgeFinset] at b
  cases H.1.stamp e with
  | none => exact measurable_const
  | some j => exact s e b j

end
end CoulombR3.Section3.FirstEquality
