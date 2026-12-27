-- Adapted from CoulombR3/Section3/SpreadLift.lean for Newton-I §8.7.
import NewtonI.Spread.Line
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

def liftOut (a : I ≃ {y : V // y ≠ o}) (f : V → X) : (I → X) × X :=
  (fun j => f (a j).val, f o)

lemma lift_mp (a : I ≃ {y : V // y ≠ o}) :
    MeasurePreserving (liftOut (X:=X) a) volume (volume.prod volume) := by
  let _ : Unique {i : V // ¬ i ≠ o} := ⟨⟨⟨o,not_not_intro rfl⟩⟩,fun i =>
    Subtype.ext (not_not.mp i.2)⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => X) (· ≠ o)
  let d := MeasurableEquiv.piCongrLeft (fun _ : I => X) a.symm
  let b := MeasurableEquiv.piUnique (fun _ : {i : V // ¬ i ≠ o} => X)
  have w : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ => X) _
  have g : MeasurePreserving d volume volume := measurePreserving_piCongrLeft (fun _ => volume) a.symm
  have h : MeasurePreserving b volume volume := volume_preserving_piUnique _
  have eq : liftOut (X:=X) a = (Prod.map d b) ∘ e := by
    funext f
    apply Prod.ext
    · funext i
      have v := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => X) a.symm (e f).1 (a i)
      rw [Equiv.symm_apply_apply] at v
      exact v.symm
    rfl
  rw [eq]
  exact (g.prod h).comp w

lemma lift_inj (a : I ≃ {y : V // y ≠ o}) : Injective (liftOut (X:=X) a) := by
  intro x y h
  funext i
  by_cases b : i = o
  · subst i; exact congrArg Prod.snd h
  obtain ⟨j,e⟩ := a.surjective ⟨i,b⟩
  have := congrFun (congrArg Prod.fst h) j
  simpa [liftOut,e] using this

def exchange (tree : D.IsTree) (o : V) (B : Coarse.Kit) (L : RoughSpatialField)
    (τ : V → ℝ) (s₀ : ℝ) (P : V → PhasePoint) :=
  update (diff B L (stem tree o o) τ P) o (move B L s₀ (P o))

end
end NewtonI.Spread
