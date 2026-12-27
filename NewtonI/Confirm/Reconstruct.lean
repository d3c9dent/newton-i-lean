-- Adapted from CoulombR3/Section3/ConfirmReconstruct.lean for Newton prefixes.
import NewtonI.Confirm.Scan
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
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
    {a : V → Fin A.n} {w : Grid n V} {M : TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

open NewtonI.Anchor
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
open CoulombR3.Section3.TwoChords.Paper (rows reversed deposit excess excess_m excess_mul excess_le clocks clocks_m split_left stitch)
open NewtonI.Spread (Layout)
variable {g : Frame D I} {X₀ : ℝ → NewtonI.Anchor.Pair}

variable (g : Frame D I)

variable (B : Coarse.Kit) (L : RoughSpatialField) (X₀ : ℝ → NewtonI.Anchor.Pair)
   (u₀ : Others g.slot → ℝ)


lemma stitch_at (j : RoughPin) (z : Others g.slot → PhasePoint) (i : sites g) :
    merge g.slot j (stitch u₀ z) (g.idx i.val) =
      (u₀ ((place g).symm i),z ((place g).symm i)) :=
  merge_other g.slot j _ ((place g).symm i)

lemma reconstruct (p : sites g → PhasePoint) (j : RoughPin) :
    g.plant B L X₀ (merge g.slot j (stitch u₀ (scan g B L X₀ u₀ p))) = insertAll g p := by
  let w := merge g.slot j (stitch u₀ (scan g B L X₀ u₀ p))
  funext i
  induction i using WellFounded.induction (measure (D.dist g.left)).wf with
  | h i ih =>
    by_cases m : g.free i
    · let v : sites g := ⟨i,(site_iff g _).mpr m⟩
      let b := (place g).symm v
      have y : (place g b) = v := (place g).apply_symm_apply v
      have e : w (g.idx i) = (u₀ b,scan g B L X₀ u₀ p b) := stitch_at g u₀ j _ v
      have d : g.plant B L X₀ w (g.pred i) = insertAll g p (g.pred i) := ih (g.pred i) (Nat.lt_of_succ_le (g.below i m.1).le)
      have a := scan_at g B L X₀ u₀ p b
      rw [y,show g.out b.val = i from g.out_idx m.1] at a
      apply move_inj B L (u₀ b)
      change NewtonI.Lag.move B L _ (g.plant B L X₀ w i) = _
      conv_lhs => rw [Frame.plant,dite_eq_left m]
      simp only [e,Frame.move_start,d]
      rw [show g.direct (g.idx i) (scan g B L X₀ u₀ p b) = _ from a,add_sub_cancel,
        show insertAll g p i = p v from insert_here g p v]
    have z : i ∉ sites g := mt (site_iff g _).mp m
    conv_lhs => rw [Frame.plant,dite_eq_right m]
    simp [insertAll,updateFinset_def,z]
end Paper

end
end NewtonI.TwoChords
