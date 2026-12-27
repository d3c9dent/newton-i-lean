-- Adapted from CoulombR3/Section3/SpreadUnroot.lean for Newton-I §8.7.
import NewtonI.Spread.Inverse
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

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}


namespace Layout
variable (h : Layout D I) {y₁ : (I → PhasePoint) × PhasePoint}

def edge (i : I) := line h.tree h.root h.root (h.index i).val

lemma edge_mem (i : I) : h.edge i ∈ D.edgeSet :=
  stem_edge h.tree _ _ _ (h.index i).2

def reindex (u v : V) : I ≃ {y : V // y ≠ u} :=
  (h.index.trans (lane h.tree h.root h.root)).trans (lane h.tree u v).symm

lemma reindex_eq (u v : V) (i : I) :
    line h.tree u v (h.reindex u v i).val = h.edge i := by
  have a := (lane h.tree u v).apply_symm_apply (lane h.tree h.root h.root (h.index i))
  exact congrArg Subtype.val a

def extend (u v : V) (t : I → X) (s : X) (x : V) : X :=
  if w : x ≠ u then t ((h.reindex u v).symm ⟨x,w⟩) else s

lemma extend_at (u v : V) (t : I → X) (s : X) (i : I) :
    h.extend u v t s (h.reindex u v i).val = t i := by
  simp [extend,(h.reindex u v i).2]

lemma extend_root (u v : V) (t : I → X) (s : X) : h.extend u v t s u = s := by simp [extend]

lemma extend_eq (u v : V) (x : V → X) :
    h.extend u v (liftOut (h.reindex u v) x).1 (liftOut (h.reindex u v) x).2 = x := by
  funext i
  by_cases l : i = u
  · subst i; exact h.extend_root _ _ _ _
  obtain ⟨j,b⟩ := (h.reindex u v).surjective ⟨i,l⟩
  have a := h.extend_at u v (liftOut (h.reindex u v) x).1 (liftOut (h.reindex u v) x).2 j
  simpa only [liftOut,b] using a

lemma extend_m (u v : V) :
    Measurable (fun x : (I → X) × X => h.extend u v x.1 x.2) := by
  apply Measurable.of_eval
  intro i
  by_cases l : i = u
  · subst i; simp only [extend_root]; exact measurable_snd
  simp only [extend,dite_eq_left l]
  exact (measurable_pi_apply _).comp measurable_fst

lemma product (u v : V) (f : V → ℝ≥0∞) :
    (∏ i, f i) = (∏ i, f (h.reindex u v i).val) * f u := by
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ u),
    Finset.prod_subtype _ (p:=(· ≠ u)) (by simp),←Equiv.prod_comp (h.reindex u v)]
end Layout

end
end NewtonI.Spread
