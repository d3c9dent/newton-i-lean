import CoulombR3.Section3.ConfirmScan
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

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

open Anchor
variable {g : Frame D I} {X₀ : ℝ → Anchor.Pair}

variable (g : Frame D I)

variable (B : ExtendedBackground) (L : RoughSpatialField) (X₀ : ℝ → Anchor.Pair)
   (u₀ : Others g.slot → ℝ)


def stitch (t : I → ℝ) (p : I → PhasePoint) (i : I) : RoughPin := (t i,p i)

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
      change Lag.move B L _ (g.plant B L X₀ w i) = _
      conv_lhs => rw [Frame.plant,dite_eq_left m]
      simp only [e,Frame.move_start,d]
      rw [show g.direct (g.idx i) (scan g B L X₀ u₀ p b) = _ from a,add_sub_cancel,
        show insertAll g p i = p v from insert_here g p v]
    have z : i ∉ sites g := mt (site_iff g _).mp m
    conv_lhs => rw [Frame.plant,dite_eq_right m]
    simp [insertAll,updateFinset_def,z]
end Paper

end
end CoulombR3.Section3.TwoChords
