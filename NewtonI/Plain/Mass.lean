import NewtonI.Plain.Region
import NewtonI.Tree.Density
import CoulombR3.Section3.PlainSections

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}

def clockMass (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (D₀ : Full A.n) (f₀ : ℕ → ℝ) (t : Entry bg h₀ g H) (d : Badge A t) :=
  Measure.pi (fun e => (treeSignal P t.q e).law)
    {v | Region P ch Mp D₀ f₀ t d v}

def tariff (bg : Background) {err : ℝ} {h : 0 < err} (t : Entry bg h g H) :=
  ENNReal.ofReal (40^H.edgeSet.ncard * (A.n:ℝ)^(zeta bg * ((omitted t.q).card:ℝ)))

def invoice (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (D₀ : Full A.n) (f₀ : ℕ → ℝ) (t : Entry bg h₀ g H) (d : Badge A t) :=
  tariff bg t * clockMass P ch Mp D₀ f₀ t d

lemma tree_project (P : Trial A) (t : Entry bg h₀ g H) :
    (Pins.timeProduct P.eventμ H).map (project t.q) =
      ENNReal.ofReal (∏ e ∈ omitted t.q, P.eventW e) •
        Measure.pi (fun e => (treeSignal P t.q e).law) := by
  haveI : ∀ e, IsFiniteMeasure (P.eventμ e) := P.event_finite
  rw [project_times t.span,ENNReal.ofReal_prod_of_nonneg (fun i _ => (P.event_pos i).le)]
  simp_rw [tree_law]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  rw [← P.event_mass e,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma projection_bound {E : Set (Pins.Times A.n)}
    (h : ∀ u ∈ E, Region P ch Mp D₀ f₀ t d (project t.q u)) :
    ENNReal.ofReal ((Pins.timeProduct P.eventμ H).real E) ≤
    ENNReal.ofReal (∏ e ∈ omitted t.q, P.eventW e) * clockMass P ch Mp D₀ f₀ t d := by
  let Z := {v | Region P ch Mp D₀ f₀ t d v}
  haveI : ∀ e, IsFiniteMeasure (P.eventμ e) := P.event_finite
  have y := measure_mono (μ:=Pins.timeProduct P.eventμ H) (show E ⊆ project t.q ⁻¹' Z from h)
  have k := y.trans (Measure.le_map_apply (project_meas t.q).aemeasurable Z)
  rw [tree_project P t,Measure.smul_apply,smul_eq_mul] at k
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact k

lemma projection_paid {E : Set (Pins.Times A.n)} (a : Script P bg (decode t) (moves t))
    (he : Pins.rankH (P.marked (nu bg)) H = g)
    (h : ∀ u ∈ E, Region P ch Mp D₀ f₀ t d (project t.q u)) :
    ENNReal.ofReal (Pins.retainedCost (P.marked (nu bg)) (plain29 g) (P.N ^ zeta bg) P.eventW H *
      (Pins.timeProduct P.eventμ H).real E) ≤ invoice P ch Mp D₀ f₀ t d := by
  have pos := capFactor_pos (P.N^zeta bg) P.eventW H
  rw [Pins.retainedCost,Pins.outerWeight,he,plain29,if_pos rfl,one_mul,
    ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right (projection_bound h) _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_assoc,invoice]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Count.l_chordfactor a (frameOf t)).2 (by positivity))) _

end
end NewtonI.Plain

