-- Adapted from CoulombR3/Section3/SpreadExchange.lean for Newton-I §8.7.
import NewtonI.Spread.Lift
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


lemma exchange_mp (tree : D.IsTree) (o : V) (data : RoughFieldData B.Tbar B.T)
    (τ : V → ℝ) (s₀ : ℝ) :
    MeasurePreserving (exchange tree o B data.field τ s₀) volume volume ∧
      Injective (exchange tree o B data.field τ s₀) := by
  let s := Finset.univ.erase o
  let f (P : V → PhasePoint) := move B data.field s₀ (P o)
  let h (P : V → PhasePoint) := update P o (f P)
  have g : MeasurePreserving h volume volume := by
    refine update_mp (μ:=fun _ => volume) (i:=o) (F:=f)
      ((move_mp data s₀).measurable.comp (measurable_pi_apply o)) ?_
    intro P
    simpa [f] using move_mp data s₀
  have i : Injective h := by
    intro x y e
    funext u
    have p := congrFun e u
    by_cases w : u = o
    · subst u
      apply move_inj B data.field s₀
      simpa [h,f] using p
    simpa [h,w] using p
  have l : o ∉ s := Finset.notMem_erase _ _
  obtain ⟨m,j⟩ := diff_mp data (stem_cut tree o o s l) τ
  have a : exchange tree o B data.field τ s₀ =
      h ∘ patch (diff B data.field (stem tree o o) τ) s := by
    funext P y
    by_cases n : y = o
    · subst y; simp [h,f,patch,l,exchange]
    simp [h,f,patch,s,n,exchange]
  rw [a]
  exact ⟨g.comp m,i.comp j⟩

def phases (tree : D.IsTree) (a : I ≃ {y : V // y ≠ o}) (B : Coarse.Kit)
    (L : RoughSpatialField) (τ : V → ℝ) (s₀ : ℝ) (P : V → PhasePoint) :=
  liftOut a (exchange tree o B L τ s₀ P)

lemma phases_mp (tree : D.IsTree) (a : I ≃ {y : V // y ≠ o})
    (data : RoughFieldData B.Tbar B.T) (τ : V → ℝ) (s₀ : ℝ) :
    MeasurePreserving (phases tree a B data.field τ s₀) volume (volume.prod volume) ∧
      Injective (phases tree a B data.field τ s₀) :=
  ⟨(lift_mp a).comp (exchange_mp tree o data τ s₀).1,
    (lift_inj a).comp (exchange_mp tree o data τ s₀).2⟩

lemma phases_at (i : I) :
    (phases tree a₀ B L τ s₀ P).1 i =
      diff B L (stem tree o o) τ P (a₀ i).val :=
  update_of_ne (a₀ i).property _ _

end
end NewtonI.Spread
