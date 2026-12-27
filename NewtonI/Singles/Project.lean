import NewtonI.Singles.Bill

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}

/-- The unnormalized law on all graph coordinates before projection. -/
def fullLaw (P : Trial A) (e : Edge A.n) : Levels A.n → PairId A.n → Measure ℝ
  | none => P.eventμ
  | some _ => fun j => if j = key e then
      ENNReal.ofReal (P.G.w e) • (replacement P e).law else P.eventμ j

lemma full_target (s : P.Stopped) (d : P.deep e) (j : Fin (Weights.bins A.n)) :
    fullLaw P e (some j) = P.targetFamily s d := by
  funext i
  rw [fullLaw,replacement_eq s d,new_law,Trial.targetFamily]
  rfl

lemma full_other (u : Levels A.n) {j : PairId A.n} (h : j ≠ key e) :
    fullLaw P e u j = P.eventμ j := by cases u <;> simp [fullLaw,h]

lemma Hit.finite (a : Hit P ch e u) (s : P.Stopped) (j : PairId A.n) :
    IsFiniteMeasure (fullLaw P e u j) := by
  cases u with
  | none => exact P.event_finite j
  | some k => rw [full_target s (DepthBand.deep a)]; infer_instance

lemma time_finite (s : P.Stopped) (a : Hit P ch e u)
    (w : TreeVolume.label q i = key e) (j : Ed q) :
    IsFiniteMeasure (clocks P q i u j).law := by
  by_cases z : j = i
  · subst j
    have eq : physicalEdge P q i = e := by
      rw [physicalEdge,w];simp only [Trial.label,edge_key]
    simp only [clocks,ite_true,eq_self]
    cases u with
    | none =>
      change IsFiniteMeasure (normSignal P q i).law
      rw [norm_law]
      have := P.event_finite (TreeVolume.label q i)
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    | some k =>
      change IsFiniteMeasure (replacement P (physicalEdge P q i)).law
      rw [eq,replacement_eq s (DepthBand.deep a),new_law]
      exact P.newtime_finite s _
  · simp only [clocks,z,ite_false,tree_law];exact P.event_finite _

lemma recover (P : Trial A) (u : Levels A.n)
    (w : TreeVolume.label q i = key e) (j : Ed q) :
    fullLaw P e u (TreeVolume.label q j) =
      if j = i then ENNReal.ofReal (P.G.w e) • (clocks P q i u j).law
      else (clocks P q i u j).law := by
  by_cases z : j = i
  · subst j
    have eq : physicalEdge P q i = e := by
      rw [physicalEdge,w];simp only [Trial.label,edge_key]
    simp only [ite_true,eq_self,clocks]
    cases u with
    | none =>
      change P.eventμ _ = _ • (normSignal P q i).law
      rw [norm_law,w,edge_weight,smul_smul,← ENNReal.ofReal_mul (P.G.ww e).le,
        mul_inv_cancel₀ (P.G.ww e).ne',ENNReal.ofReal_one,one_smul]
    | some k => simp only [fullLaw,w,ite_true,eq_self,eq]
  · have d : TreeVolume.label q j ≠ key e := fun r => z (label_injective q (r.trans w.symm))
    rw [full_other u d,ite_eq_right z]
    simp only [clocks,z,ite_false,tree_law]

lemma mapped (s : P.Stopped) (a : Hit P ch e u) (w : TreeVolume.label t.q h = key e) :
    (Pins.timeProduct (fullLaw P e u) H).map (project t.q) =
      ENNReal.ofReal (∏ j ∈ omitted t.q, P.eventW j) •
        (ENNReal.ofReal (P.G.w e) • Measure.pi (fun j => (clocks P t.q h u j).law)) := by
  have fm := a.finite s
  let U : Ed t.q → Measure ℝ := fun j => (clocks P t.q h u j).law
  have fu : ∀ j, IsFiniteMeasure (U j) := time_finite s a w
  let r := ENNReal.ofReal (P.G.w e)
  have w1 : (∏ j ∈ omitted t.q, fullLaw P e u j univ) =
      ENNReal.ofReal (∏ j ∈ omitted t.q, P.eventW j) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (P.event_pos i).le)]
    apply Finset.prod_congr rfl
    intro j y
    have z : j ≠ key e := fun z => (Finset.mem_sdiff.mp y).2
      ((mem_retained t.q).mpr ⟨h,w.trans z.symm⟩)
    rw [full_other u z,← P.event_mass j,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have w2 : fullLaw P e u ∘ TreeVolume.label t.q =
      (fun j => if j = h then r • U j else U j) := funext (recover P u w)
  have w3 : Measure.pi (fullLaw P e u ∘ TreeVolume.label t.q) = r • Measure.pi U :=
    (congrArg Measure.pi w2).trans (pi_scale_coord U h r ENNReal.ofReal_ne_top)
  rw [project_times t.span,w1,w3]

end
end NewtonI.Singles
