import NewtonI.Stop.Readings

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open Pair Weights Passage FirstEquality
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {q : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}

private lemma apply_pair {V W : Type} [MeasurableSpace V] [MeasurableSpace W]
    {p : V → Prop} {f : X → V} {g : X → W} (H : V → W → ℝ)
    (m : Measurable (fun z : Subtype p × W => H z.1.val z.2))
    (j : ∀ x, p (f x)) (v : Measurable f) (w : Measurable g) :
    Measurable (fun x => H (f x) (g x)) :=
  m.comp ((show Measurable (fun x => (⟨f x,j x⟩ : Subtype p)) from v.subtype_mk).prodMk w)

lemma measured_cap {V : Type} [Fintype V] {G : SimpleGraph V} {M : ℝ}
    (hm : 0 < M) (c B L : ℝ) (w : X → Sym2 V → ℝ) (hw : ∀ x e, 0 < w x e)
    (hc : ∀ e, Measurable fun x => w x e) {k : ℕ}
    (wl : X → Sym2 V → Fin k → ℝ) (hl : ∀ e l, Measurable fun x => wl x e l)
    (H : ConnStampedSubgraph G (Fin k)) :
    Measurable (fun x => weightP M c B L (w x) (wl x) H) := by
  let Z := {v : Sym2 V → ℝ // ∀ e, 0 < v e} × (Sym2 V → Fin k → ℝ)
  have d := continuous_P hm c B L (fun z : Z => z.1.val) (fun z => z.1.property)
    (fun e => (continuous_apply e).comp (continuous_subtype_val.comp continuous_fst))
    (fun z : Z => z.2) (fun e l => (continuous_apply l).comp ((continuous_apply e).comp continuous_snd)) H
  exact apply_pair (p:=fun v => ∀ e, 0 < v e) (f:=w) (g:=wl)
    (fun u l => weightP M c B L u l H) d.measurable hw (Measurable.of_eval hc)
    (Measurable.of_eval fun e => Measurable.of_eval (hl e))

lemma switch {I : Type} [Finite I] {f : X → I} {g : I → X → Prop}
    (u : ∀ i, MeasurableSet {x | f x = i}) (v : ∀ i, MeasurableSet {x | g i x}) :
    MeasurableSet {x | g (f x) x} := by
  rw [show {x | g (f x) x} = ⋃ i, {x | f x = i} ∩ {x | g i x} by ext;simp]
  exact MeasurableSet.iUnion (fun i => (u i).inter (v i))

namespace Known
variable (b : Known R q α₀)
include b

lemma labelW (l : PairId A.n) : Measurable (fun x => (R x).eventW l) := by
  rcases isEmpty_or_nonempty X with a|u
  · exact measurable_of_empty _
  let x := Classical.choice u
  exact b.weight ((R x).label l)

lemma labelQ (l : PairId A.n) (p : ℝ) : Measurable (fun x => (R x).eventQ l p) := by
  rcases isEmpty_or_nonempty X with a|u
  · exact measurable_of_empty _
  let x := Classical.choice u
  exact b.quant ((R x).label l) (measurable_const (a:=p))

lemma labelStamp (l : PairId A.n) (j : Fin (blockCount A.n)) :
    Measurable (fun x => (R x).partW l j) := by
  rcases isEmpty_or_nonempty X with a|u
  · exact measurable_of_empty _
  let x := Classical.choice u
  simp_rw [fun y => ((R y).part_measure l j).symm]
  exact b.omega ((R x).label l) (Section.fixed ((R x).time_meas l j))

lemma labels (ν : ℝ) (F : Finset (PairId A.n)) :
    MeasurableSet {x | (R x).marked ν = F} := by
  rcases isEmpty_or_nonempty X with a|u
  · simp [Set.eq_empty_of_isEmpty]
  let z := Classical.choice u
  simp only [Finset.ext_iff,ofPred_forall]
  apply MeasurableSet.iInter
  intro l
  have m : MeasurableSet {x | l ∈ (R x).marked ν} := by
    simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases j : l.IsDiag
    · simp [j]
    simp only [j,not_false_eq_true,true_and]
    exact measurableSet_le (b.scale ((R z).label l)) (measurable_const (a:=(A.n:ℝ)^(-(1/3:ℝ)+ν)))
  by_cases h : l ∈ F
  · simpa [h] using m
  simp only [h,iff_false]
  exact m.compl

lemma paper (P : Ranks) (c B : ℝ) (H : Trial.Chart A) :
    Measurable (fun x => (R x).paperWeight P c B H) := by
  rcases isEmpty_or_nonempty X with a|u
  · exact measurable_of_empty _
  let z := Classical.choice u
  exact measured_cap (zero_lt_one.trans_le ((R z).cap_ge P)) c B (Real.log A.n)
    (fun x => (R x).eventW) (fun x => (R x).event_pos) (b.labelW)
    (fun x => (R x).partW) b.labelStamp H

lemma rankValue (P : Ranks) (c B : ℝ) (j : ℕ) :
    Measurable (fun x => (R x).rankZ P c B j) := by
  unfold rankZ rankSum
  refine Finset.measurable_sum (f:=fun (H : Trial.Chart A) (x : X) => if stampedRank ((R x).marked P.ν) H.1 = j then (R x).paperWeight P c B H else 0) Finset.univ ?_
  intro H _
  apply Measurable.ite _ (b.paper P c B H) measurable_const
  apply switch (f:=fun x => (R x).marked P.ν)
    (g:=fun F _ => stampedRank F H.1 = j) (b.labels P.ν)
  intro F
  by_cases h : stampedRank F H.1 = j <;> simp [h]

lemma stars (P : Ranks) (c B α : ℝ) (e : Edge A.n) :
    Measurable (fun x => (R x).starZ P c B α e) := by
  unfold starZ selectionZ specifiedRankSum
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul (measurable_const (a:=tilt29 (A.n:ℝ) α 1 j))
  refine Finset.measurable_sum (f:=fun (H : Trial.Chart A) (x : X) => if dimer e ≤ H.1.sub ∧ stampedRank ((R x).marked P.ν) H.1 = j then (R x).paperWeight P c B H else 0) Finset.univ ?_
  intro H _
  apply Measurable.ite _ (b.paper P c B H) measurable_const
  apply switch (f:=fun x => (R x).marked P.ν)
    (g:=fun F _ => dimer e ≤ H.1.sub ∧ stampedRank F H.1 = j) (b.labels P.ν)
  intro F
  by_cases h : dimer e ≤ H.1.sub ∧ stampedRank F H.1 = j <;> simp only [h] <;> simp
end Known

end
end NewtonI.Stop


