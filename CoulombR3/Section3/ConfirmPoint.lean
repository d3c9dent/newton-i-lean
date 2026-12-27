import CoulombR3.Section3.ConfirmAssign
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

def MarkedAt (P : GroupSystem n) (a : V → Fin n) (K : ℝ)
    (Y : V → ℝ → PhasePoint) (t : ℝ) (price budget : ℝ≥0∞) (e : Sym2 V) :=
  ∃ x y, e = s(x,y) ∧ Permit P (a x) (a y) K (Y x t - Y y t) price budget

lemma comparison (X Y : ℝ → PhasePoint) (t : ℝ) (p q : ℝ) (pp : 0 < p) (pq : 0 < q)
    (le : K ≤ C) :
    atom K p q (X t - Y t) ≤
      WIntegrand C p q (fun t => (X t).1) (fun t => (X t).2)
        (fun t => (Y t).1) (fun t => (Y t).2) t := by
  by_cases g : X t - Y t ∈ box (K*p) (K*q)
  · rw [atom,indicator_of_mem g]
    obtain ⟨u,v⟩ := box_mem.mp g
    have h : ‖(X t).1 - (Y t).1‖ ≤ C*p ∧ ‖(X t).2 - (Y t).2‖ ≤ C*q :=
      ⟨u.trans (mul_le_mul_of_nonneg_right le pp.le),v.trans (mul_le_mul_of_nonneg_right le pq.le)⟩
    simp only [WIntegrand,ite_eq_left h,le_refl]
  rw [atom,indicator_of_notMem g]
  exact bot_le

def ReadAt (l : Level n K μ C) (P : GroupSystem n) (a : V → Fin n)
    (Y : V → ℝ → PhasePoint) (t : ℝ) (price budget : ℝ≥0∞)
    (e : Sym2 V) (f : PairBin (n:ℝ)) :=
  ∀ w : Grid n V, w e = f →
    (∀ x y, s(x,y) = e →
      Residence.Test P (a x) (a y) K ((l.model w).p e) ((l.model w).q e)) ∧
    price ≤ budget * (l.model w).test Y e t

lemma Marks.index (l : Level n K μ C) (m : MarkedAt P a K Y t α β e) :
    ∃ f, ReadAt l P a Y t α β e f := by
  obtain ⟨x,y,rfl,f,test,d,c⟩ := m
  refine ⟨f,fun w v => ?_⟩
  have p : (l.model w).p s(x,y) = px f := by
    change min (px (w _)) (C*speed (w _)) = _
    rw [v,min_eq_left (d.trans (mul_le_mul_of_nonneg_right l.cp test.speed.le))]
  have q : (l.model w).q s(x,y) = speed f := congrArg speed v
  constructor
  · rw [p,q]
    intro x' y' e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact test
    exact test.swap
  rw [Model.test_pair,p,q]
  exact c.trans (mul_le_mul' le_rfl (comparison _ _ _ _ _ test.positive test.speed l.cp))

end Paper

end
end CoulombR3.Section3.TwoChords
