-- Adapted from CoulombR3/Section3/SpreadPhase.lean for Newton-I §8.7.
import NewtonI.Spread.Leaves
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

namespace Loop
variable (c : Loop V)

def phase (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ)
    (p q τ : V → ℝ) (P : V → PhasePoint) :=
  (boxPhase R V).indicator
    (fun Y => ∏ i, atom C (p i) (q i) (diff B L c.pred τ Y i)) P

lemma product_split (a : V → ℝ≥0∞) :
    (∏ i, a i) = (∏ i : c.rim, a i.val) * ∏ i : {i // i ∉ c.rim}, a i.val := by
  rw [← Finset.prod_mul_prod_compl c.rim a,
    c.rim.prod_subtype (p:=(· ∈ c.rim)) (F:=inferInstanceAs (Fintype c.rim)) (fun _ => Iff.rfl),
    c.rimᶜ.prod_subtype (p:=(· ∉ c.rim)) (fun _ => Finset.mem_compl)]

lemma on_rim (i : c.rim) :
    diff B L c.circ.pred (skim c.rim τ)
      (skim c.rim (patch (diff B L c.pred τ) c.rimᶜ P)) i =
        diff B L c.pred τ P i.val := by
  simp [skim,diff,patch,c.step]

lemma phase_le :
    c.phase B L C R p q τ P ≤
      c.leaves B L C R p q τ (patch (diff B L c.pred τ) c.rimᶜ P) := by
  by_cases g : P ∈ boxPhase R V
  · have b : skim c.rim (patch (diff B L c.pred τ) c.rimᶜ P) ∈ boxPhase R c.rim := by
      intro i
      simpa [skim,patch] using g i.val
    rw [phase,indicator_of_mem g,c.product_split,leaves,ringPart,indicator_of_mem b]
    apply le_of_eq
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      rw [c.on_rim]
    apply Finset.prod_congr rfl
    intro i _
    simp [patch,i.2]
  rw [phase,indicator_of_notMem g]
  exact bot_le

lemma fixed (g : Scales C p q) (data : RoughFieldData B.Tbar B.T) :
    (∫⁻ P, c.phase B data.field C R p q τ P) ≤
      phaseMass B data.field c.circ C R (skim c.rim p) (skim c.rim q) (skim c.rim τ) *
      leaf C ^ c.rem := by
  refine (lintegral_mono fun P => c.phase_le (P:=P)).trans ?_
  exact ((diff_mp data c.rest τ).1.lintegral_comp (c.leaves_m (B:=B) (L:=data.field)
    (C:=C) (R:=R) (p:=p) (q:=q) (τ:=τ))).le.trans (c.leaves_sum g)
end Loop

end
end NewtonI.Spread
