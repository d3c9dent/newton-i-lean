import CoulombR3.Section3.ConfirmPoint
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

structure Sheet (h : Slots G I) (P : GroupSystem n) (a : V → Fin n)
    (B : ExtendedBackground) (K : ℝ) (Y : V → ℝ → PhasePoint) (t₀ : I → ℝ)
    (α₀ β₀ : I → ℝ≥0∞) : Prop where
  clock : ∀ i, t₀ i ∈ Icc (-B.Tbar) P.t₁
  mark : ∀ i, MarkedAt P a K Y (t₀ i) (α₀ i) (β₀ i) (h.edge i)

namespace Sheet
variable (m : Sheet h P a B K Y t₀ α₀ β₀)
include m
lemma assign (l : Level n K μ C) :
    ∃ w : Grid n V, Binned (l.model w) G P a K ∧
      ∀ i, α₀ i ≤ β₀ i * (l.model w).test Y (h.edge i) (t₀ i) := by
  choose f d using fun i => Marks.index l (m.mark i)
  let b : Bin (n:ℝ) := ⟨0,by unfold Spread.count;omega⟩
  let w : Grid n V := h.fill (b,b) f
  have z (i) := d i w (h.fill_edge _ f i)
  refine ⟨w,?_,fun i => (z i).2⟩
  intro x y g
  obtain ⟨i,u⟩ := h.pick (e:=s(x,y)) (mem_edgeFinset.mpr g)
  have f := (z i).1 x y u.symm
  rwa [u] at f

lemma stamp {J : Set ℝ} (sub : ∀ t ∈ Icc (-B.Tbar) P.t₁, t ∈ J)
    (pay : ∀ i, α₀ i ≤ β₀ i * M.test Y (h.edge i) (t₀ i)) :
    ∏ i, α₀ i ≤ (∏ i, β₀ i) * M.stamped G.edgeFinset J Y (h.fill 0 t₀) := by
  rw [Model.stamped,h.product,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod' fun i _ => ?_
  rw [Slots.fill_edge,indicator_of_mem (sub _ (m.clock i))]
  exact pay i

end Sheet

namespace Level
variable (l : Level n K μ C)

def highPoint (G : SimpleGraph V) (S : Finset V) (Y : V → ℝ → PhasePoint)
    (B : ExtendedBackground) (τ : Sym2 V → ℝ) :=
  ∑ w : Grid n V, if l.valid G S w then
    (l.model w).stamped G.edgeFinset ((l.model w).window B G S Y) Y τ else 0

def lowPoint (G : SimpleGraph V) (E : Finset (Sym2 V)) (B : ExtendedBackground)
    (L : RoughSpatialField) (R d : ℝ) (Z : V → PhasePoint) (τ : Sym2 V → ℝ) :=
  ∑ w : Grid n V, if l.valid G Finset.univ w then
    (l.model w).lowPoint B L G E R d Z τ else 0

end Level
end Paper

end
end CoulombR3.Section3.TwoChords
