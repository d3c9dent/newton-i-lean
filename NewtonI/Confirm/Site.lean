-- Adapted from CoulombR3/Section3/ConfirmSite.lean for Newton prefixes.
import NewtonI.Confirm.Peel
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


def sites : Finset V := Finset.univ.filter g.free

lemma site_iff (x : V) : x ∈ sites g ↔ g.free x := by
  simp [sites]

def place : Others g.slot ≃ ↥(sites g) where
  toFun j := ⟨g.out j.val, (site_iff g _).mpr ((g.free_iff j.val).mpr j.property)⟩
  invFun y := ⟨g.idx y.val, (g.free_iff _).mp (by
    have v := (site_iff g _).mp y.property
    rw [g.out_idx v.1]
    exact v)⟩
  left_inv _ := Subtype.ext (g.idx_out _)
  right_inv y := Subtype.ext (g.out_idx ((site_iff g _).mp y.property).1)

def insertAll (p : sites g → PhasePoint) : V → PhasePoint := updateFinset 0 (sites g) p

@[simp] lemma insert_here (p : sites g → PhasePoint) (i : sites g) :
    insertAll g p i.val = p i := by
  simp [insertAll,updateFinset_def,i.property]

lemma inserted (i : sites g) (u : PhasePoint) (p : sites g → PhasePoint) :
    insertAll g (update p i u) (g.pred i.val) = insertAll g p (g.pred i.val) := by
  have d := g.below _ ((site_iff g _).mp i.property).1
  simp only [insertAll,updateFinset_def]
  split
  next m =>
    rw [update_of_ne]
    intro h
    have e : g.pred i.val = i.val := congrArg Subtype.val h
    rw [e] at d
    omega
  rfl

lemma reindex_mp :
    MeasurePreserving (fun p : sites g → PhasePoint => fun j => p (place g j)) volume volume := by
  let d := MeasurableEquiv.piCongrLeft (fun _ : Others g.slot => PhasePoint) (place g).symm
  have v : MeasurePreserving d volume volume :=
    measurePreserving_piCongrLeft (fun _ => volume) (place g).symm
  have e : (fun p : sites g → PhasePoint => fun j => p (place g j)) = d := by
    funext p j
    have a := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => PhasePoint)
      (place g).symm p (place g j)
    rw [Equiv.symm_apply_apply] at a
    exact a.symm
  exact e.symm ▸ v
end Paper

end
end NewtonI.TwoChords
