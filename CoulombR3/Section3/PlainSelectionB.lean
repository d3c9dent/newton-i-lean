import CoulombR3.Section3.PlainCapBorel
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

variable (F : X → Finset (Sym2 V))
   (W : X → ConnStampedSubgraph G (Fin m) → ℝ)
   (wm : ∀ H, Measurable fun x => W x H)
   (fm : ∀ j, Known fun x => j ∈ F x)
include wm

lemma extB (f : Finset (Sym2 V)) (n : ℕ) (H : ConnStampedSubgraph G (Fin m)) (j : ℕ) :
    Measurable fun x => extensionWeight f (W x) n H j := by
  unfold extensionWeight
  apply Finset.measurable_sum
  intro J _
  exact Measurable.ite (Known.const _) ((wm J).div (wm H)) measurable_const

include fm
lemma rankB (j : ℕ) : Measurable fun x => rankSum (F x) (W x) j := by
  intro S r
  refine Known.finite F (Known.finset F fm) (p:=fun x => rankSum (F x) (W x) j ∈ S) ?_
  intro f
  have u : Measurable fun x => rankSum f (W x) j := by
    unfold rankSum
    apply Finset.measurable_sum
    exact fun H _ => Measurable.ite (Known.const _) (wm H) measurable_const
  exact ⟨_,u r,fun x e => by simp [e]⟩

omit wm fm in
lemma witnessB (F : X → Finset (Sym2 V)) (w : X → Sym2 V → ℝ)
    (W : X → ConnStampedSubgraph G (Fin (blockCount N)) → ℝ)
    (wm : ∀ H, Measurable fun x => W x H)
    (fm : ∀ j, Known fun x => j ∈ F x)
    (u : ∀ e ∈ G.edgeSet, Measurable fun x => w x e)
    (K g r : ℕ) (δ α ε D Z : ℝ) (I H : G.Subgraph) (s : ℕ → ℝ) :
    Known fun x => H ∈ underlying (Witness K g r N δ α ε D Z (F x) (w x) (W x) I s) := by
  refine Known.finite F (Known.finset F fm) ?_
  intro f
  refine ⟨fun x => H ∈ underlying (Witness K g r N δ α ε D Z f (w x) (W x) I s),?_,
    fun x e => by simp only [e]⟩
  simp only [underlying_iff]
  apply Known.some
  intro J
  unfold Witness; dsimp only
  refine Known.both ?_ (Known.const _)
  refine (Known.const _).both ((Known.const _).both ((Known.const _).both ?_))
  refine Known.both (Known.each fun j _ => Known.le (extB W wm _ _ J j) measurable_const) ?_
  refine Known.both (Known.each ?_) (Known.lt measurable_const (wm J))
  intro e m
  exact Known.le measurable_const (u e (J.1.sub.edgeSet_subset m.1))

end
end CoulombR3.Section3.FirstEquality
