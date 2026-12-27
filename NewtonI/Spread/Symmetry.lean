-- Adapted from CoulombR3/Section3/SpreadSymmetry.lean for Newton-I §8.7.
import NewtonI.Spread.Unroot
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

def alongEdge (B : Coarse.Kit) (L : RoughSpatialField) (C p q : ℝ)
    (t : ℝ) (P : V → PhasePoint) (u v : V) :=
  atom C p q (move B L t (P u) - move B L t (P v))

lemma along_symm {u v i j : V} (h : s(u,v) = s(i,j)) (B : Coarse.Kit)
    (L : RoughSpatialField) (C p q t : ℝ) (P : V → PhasePoint) :
    alongEdge B L C p q t P u v = alongEdge B L C p q t P i j := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  unfold alongEdge atom
  simp only [indicator,box_mem,Prod.fst_sub,Prod.snd_sub]
  rw [norm_sub_rev (move B L t (P u)).1, norm_sub_rev (move B L t (P u)).2]

lemma pin_eq (u v : V) (i : I) (p q : I → ℝ) (b d : ℝ) (r : ℝ) :
    let k := (h.reindex u v i).val
    atom C (p i) (q i) ((h.readout B L t P).1 i) =
      atom C (h.extend u v p b k) (h.extend u v q d k)
        (diff B L (stem h.tree u v) (h.extend u v t r) P k) := by
  simp only [readout,phases_at, h.extend_at,diff,at_index]
  exact along_symm (h.reindex_eq u v i).symm .. 

lemma full_product (u v : V) (p q : I → ℝ) (b d : ℝ) (r : ℝ) :
    (∏ i, atom C (p i) (q i) ((h.readout B L t P).1 i)) *
        alongEdge B L C b d r P u v =
      ∏ i, atom C (h.extend u v p b i) (h.extend u v q d i)
        (diff B L (stem h.tree u v) (h.extend u v t r) P i) := by
  rw [h.product u v]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun i _ => h.pin_eq u v i p q b d r
  simp only [alongEdge,diff,h.extend_root,begin_stem]
end Layout

end
end NewtonI.Spread
