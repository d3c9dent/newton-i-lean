-- Adapted from CoulombR3/Section3/ConfirmSum.lean for Newton prefixes.
import NewtonI.Confirm.Group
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
    {L₁ : NewtonI.TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level A.n K μ C} {O : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
    {a : V → Fin A.n} {w : Grid A.n V} {M : NewtonI.TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

lemma one_sum {D : Type} [Fintype D] {P : D → Prop} [DecidablePred P] {f : D → ℝ≥0∞}
    (j : D) (m : P j) : f j ≤ ∑ i, if P i then f i else 0 := by
  apply le_trans _ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j))
  simp [m]

lemma Sheet.high (m : Sheet h P a B K Y t₀ α₀ β₀)
    (e : Evidence l G S B P O o a Y)
    (v : Fixed l P S o a) (st : P.P.s ≤ B.T) :
    ∏ i, α₀ i ≤ (∏ i, β₀ i) * l.highPoint G S Y B (h.fill 0 t₀) := by
  obtain ⟨w,j,d⟩ := m.assign l
  exact (m.stamp (e.high j v st) d).trans
    (mul_le_mul' le_rfl (one_sum (f:=fun v => (l.model v).stamped G.edgeFinset
      ((l.model v).window B G S Y) Y (h.fill 0 t₀)) w (e.valid j)))

def natural (B : Coarse.Kit) (L : RoughSpatialField) (Z : V → PhasePoint) :=
  fun i => path B L (Z i)

lemma Sheet.low (m : Sheet h P a B K (natural B L Z) t₀ α₀ β₀)
    (e : Evidence l G Finset.univ B P O o a (natural B L Z))
    (v : C*(A.n:ℝ)^(1/3:ℝ) ≤ l.fixed) (st : P.P.s ≤ B.T)
    (wide : Wide E (h.fill 0 t₀) d) (inside : Z ∈ boxPhase R V) :
    ∏ i, α₀ i ≤ (∏ i, β₀ i) * l.lowPoint G E B L R d Z (h.fill 0 t₀) := by
  obtain ⟨w,j,pay⟩ := m.assign l
  have z : (l.model w).lowPoint B L G E R d Z (h.fill 0 t₀) =
      (l.model w).stamped G.edgeFinset ((l.model w).strict B G (natural B L Z))
        (natural B L Z) (h.fill 0 t₀) := by
    simp only [Model.lowPoint,ite_eq_left (And.intro inside wide)]
    rfl
  refine (m.stamp (e.low j v st) pay).trans (mul_le_mul' le_rfl ?_)
  rw [←z]
  exact one_sum (f:=fun v => (l.model v).lowPoint B L G E R d Z (h.fill 0 t₀)) w (e.valid j)

end Paper

end
end NewtonI.TwoChords
