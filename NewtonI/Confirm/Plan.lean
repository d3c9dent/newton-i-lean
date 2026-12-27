-- Adapted from CoulombR3/Section3/ConfirmPlan.lean for Newton prefixes.
import NewtonI.TwoChords.RetainLow
import NewtonI.Occupy.Paper
import CoulombR3.Section3.ConfirmAssign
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
    {n k m : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K b t s d μ : ℝ}
    {A : Cover.Family} {P : Trial A}
    {L₁ : NewtonI.TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

structure Level (n : ℕ) (K μ C : ℝ) where
  pn : 1 ≤ (n:ℝ)
  kp : 1 ≤ K
  cp : K ≤ C
  large : 4 ≤ C
  cut : Cutoffs (thin μ n) (base μ n) (thick μ n)
  direct : Bool
  fixed : ℝ
  up : 1 ≤ fixed

abbrev Grid (n : ℕ) (V : Type) := Sym2 V → PairBin (n:ℝ)
namespace Level
variable (l : Level n K μ C)
def loss := if l.direct then C else C*(n:ℝ)^(1/3:ℝ)

lemma loss_le : 1 ≤ l.loss := by
  have c : 1 ≤ C := by linarith [l.large]
  unfold loss
  split
  · exact c
  exact one_le_mul_of_one_le_of_one_le c (Real.one_le_rpow l.pn (by norm_num))

def model (w : Grid n V) : Model V where
  C := C
  b := thin μ n
  base := base μ n
  R := thick μ n
  fixed := l.fixed
  gain := l.direct
  loss := l.loss
  p e := min (px (w e)) (C*speed (w e))
  q e := speed (w e)
  cp := by linarith [l.large]
  cut := l.cut
  rp := Real.rpow_pos_of_pos (zero_lt_one.trans_le l.pn) _
  up := l.up
  dp := l.loss_le
  pp _ := lt_min (bin_pos (zero_lt_one.trans_le l.pn) _)
    (mul_pos (by linarith [l.large]) (speed_pos (zero_lt_one.trans_le l.pn) _))
  qp _ := speed_pos (zero_lt_one.trans_le l.pn) _
  qt _ := speed_top _

lemma fit (w : Grid n V) (e : Sym2 V) : (l.model w).p e ≤ C*(l.model w).q e :=
  min_le_right ..

def valid (G : SimpleGraph V) (S : Finset V) (w : Grid n V) : Prop :=
  (∀ x ∈ S, ∀ u v, G.Adj x u → G.Adj x v → u ≠ v →
    (l.model w).pays s(x,u) ∨ (l.model w).pays s(x,v)) ∧
  (l.direct = true → ∀ x y, G.Adj x y → (l.model w).pays s(x,y))

lemma ready {w : Grid n V} (h : l.valid G S w)
    (v : ∀ x ∈ S, L₁.view x = path B L₁.data.field) :
    (l.model w).ready L₁ G S := ⟨v,h⟩

end Level
end Paper

end
end NewtonI.TwoChords
