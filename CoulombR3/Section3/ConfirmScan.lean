import CoulombR3.Section3.ConfirmSite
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


def row (p : sites g → PhasePoint) (x : sites g) :=
  let t := u₀ ((place g).symm x)
  g.direct (g.idx x.val) (Lag.move B L t (p x) -
    g.view B L X₀ (g.pred x.val) t (insertAll g p (g.pred x.val)))

def scan (p : sites g → PhasePoint) (j : Others g.slot) :=
  row g B L X₀ u₀ p (place g j)

theorem scan_mp (d : RoughFieldData B.Tbar B.T) :
    MeasurePreserving (scan g B d.field X₀ u₀) volume volume := by
  have m : Measurable (row g B d.field X₀ u₀) := by
    apply Measurable.of_eval
    intro i
    have v : Measurable (fun p => insertAll g p (g.pred i.val)) :=
      (measurable_pi_apply _).comp measurable_updateFinset
    refine (g.direct_m _).comp (((move_mp d _).measurable.comp (measurable_pi_apply i)).sub ?_)
    unfold Frame.view
    split_ifs
    · exact measurable_const
    · exact measurable_const
    exact (move_mp d _).measurable.comp v
  have a : MeasurePreserving (Lag.patch (row g B d.field X₀ u₀) Finset.univ)
      volume volume := by
    apply rows (fun v => D.dist g.left v.val) _ m
    · intro i p q e
      have eq : insertAll g p (g.pred i.val) = insertAll g q (g.pred i.val) := by
        simp only [insertAll,updateFinset_def]
        split
        next m =>
          exact e _ (Or.inr (Nat.lt_of_succ_le (g.below _
            ((site_iff g _).mp i.property).1).le))
        rfl
      simp only [row,e _ (Or.inl rfl),eq]
    · intro i p
      simp only [row,update_self,inserted]
      exact (direct_mp g _).comp ((shift_mp _).comp (move_mp d _))
  rw [show Lag.patch (row g B d.field X₀ u₀) Finset.univ = row g B d.field X₀ u₀ from by
    funext p i; simp [Lag.patch] ] at a
  exact (reindex_mp g).comp a

lemma scan_at (p : sites g → PhasePoint) (j : Others g.slot) :
    g.direct j.val (scan g B L X₀ u₀ p j) =
      Lag.move B L (u₀ j) (p (place g j)) -
        g.view B L X₀ (g.pred (g.out j.val)) (u₀ j) (insertAll g p (g.pred (g.out j.val))) := by
  have e : g.idx (place g j).val = j.val := g.idx_out j.val
  simp only [scan,row,Equiv.symm_apply_apply,e,g.direct_sq]
  rfl
end Paper

end
end CoulombR3.Section3.TwoChords
