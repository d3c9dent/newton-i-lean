import NewtonI.Plain.Read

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

section
abbrev TestsOf (p : PinLedger.Plan H) :=
  let E := Sym2 H.verts
  let I := Fin (p.L.length+1)
  (E × E) ⊕ (I × E) ⊕ (I × E) ⊕ I × (Σ C : Finset E, ↥C)

def flags (P : Trial A) (bg : Background) (p : PinLedger.Plan H) : TestsOf p → Prop
  | .inl (e,f) => W P H e ≤ W P H f
  | .inr (.inl (i,e)) => W P H e ≤ P.N^(-pinA bg p.i i)
  | .inr (.inr (.inl (i,e))) => W P H e ≤ P.N^pinB bg p.i i
  | .inr (.inr (.inr (i,⟨C,e⟩))) =>
    cycleSpan (clocks P H) C ⟨e.val,e.property⟩ * W P H e.val ≤ P.N^(-(2*pinA bg p.i i))

lemma flags_compare (h : ∀ j, flags P bg p j ↔ flags Q bg p j) : Compares P Q bg p where
  order e f := (h (.inl (e,f))).mp
  low i k e := h (.inr (.inl (⟨i,Nat.lt_succ_of_le k⟩,e)))
  high i k e := h (.inr (.inr (.inl (⟨i,Nat.lt_succ_of_le k⟩,e))))
  sync i k C e m := (h (.inr (.inr (.inr (⟨i,Nat.lt_succ_of_le k⟩,⟨C,⟨e,m⟩⟩))))).mp
end

open Pair Weights Passage
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {s : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}
variable (b : Stop.Known R s α₀)
include b

lemma flagsB (bg : Background) (p : PinLedger.Plan H) (j : TestsOf p) :
    Known fun x => flags (R x) bg p j := by
  rcases j with ⟨e,f⟩|⟨i,e⟩|⟨i,e⟩|⟨i,C,e⟩
  · exact Known.le (b.labelW (embedEdge H e)) (b.labelW (embedEdge H f))
  · exact Known.le (b.labelW (embedEdge H e)) (measurable_const (a:=(A.n:ℝ)^(-pinA bg p.i i)))
  · exact Known.le (b.labelW (embedEdge H e)) (measurable_const (a:=(A.n:ℝ)^pinB bg p.i i))
  exact Known.le ((spanB b H C ⟨e.val,e.property⟩).mul (b.labelW (embedEdge H e.val)))
    (measurable_const (a:=(A.n:ℝ)^(-(2*pinA bg p.i i))))

lemma scriptB (bg : Background) (p : PinLedger.Plan H) (l : List (Move H.verts)) :
    Known fun x => Script (R x) bg p l := by
  let f (x : X) : Unit ⊕ TestsOf p → Prop := Sum.elim (fun _ =>
    Pins.Gap H (R x).pinQ (R x).N (pinLevels bg) p.i ∧
      p.M = pinPairs (R x) H (pinLevels bg (p.i+1))) (flags (R x) bg p)
  apply Known.bits f
  · rintro (_|j)
    · exact (gapB b p bg).both (graphB b p (pinLevels bg (p.i+1)))
    exact flagsB b bg p j
  intro x y t u
  have h := (t (.inl ())).mp ⟨u.valid.2.1,u.valid.2.2.1⟩
  exact script (flags_compare fun j => t (.inr j)) h.1 h.2 u

end
end NewtonI.Plain
