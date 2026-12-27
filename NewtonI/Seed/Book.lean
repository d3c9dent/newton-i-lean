import NewtonI.Seed.Root
import NewtonI.Seed.Lower

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

variable {y : J.verts}

lemma ChosenPlan.sound (a : ChosenPlan P bg V x cut p q) (he : 0 < err) :
    q.order.Sound (scaleRange bg he) := by
  obtain ⟨s,o,t⟩ := NewtonI.Coordinates.support a.valid
  obtain ⟨_,_,_,mt,_,_,sub,ac,_,ass,_⟩ := a.valid
  have f := a.frame
  refine ⟨by rwa [f.forest],by rwa [f.forest,f.root],by rwa [f.forest,f.pair],
    by rwa [f.pair],⟨?_,a.missing,?_,?_,?_⟩⟩
  · rw [a.eq,f.pair];exact o
  · rw [a.eq];exact s
  · rw [a.eq];exact t
  exact a.short.trans (step_budget a.valid)

/-- An ordinary ledger is enough in the absence of a prescribed removal.
The ordering and the locked roots are retained in the branch itself. -/
lemma ChosenPlan.flatten (a : ChosenPlan P bg V x none p q) :
    NewtonI.Coordinates.Script P bg p q.order.moves := by
  have len : q.order.moves.length = q.order.π.count := List.length_append
  refine ⟨a.valid,?_,?_,len.le.trans a.short⟩
  · have t := a.written.full
    unfold Order.blank at t
    rw [a.frame.forest,a.frame.pair,a.frame.root] at t
    rw [len]
    exact t
  rw [← a.eq,Order.moves,covered_append,CoulombR3.Section3.Coordinates.Plan.omitted,
    CoulombR3.Section3.Coordinates.Plan.core,a.mid]
  simp

lemma retained_le (m : H ∈ retained P ch J) : J ≤ H ∧ H.Connected := by
  obtain ⟨X,u,rfl⟩ := exists_witness_stamp m
  exact ⟨u.1,X.2⟩

abbrev localize (J H : Full A.n) := J.comap H.hom

def rootAt (y : J.verts) (m : J ≤ H) : (localize J H).verts :=
  ⟨⟨y.val,m.1 y.2⟩,y.2⟩

abbrev CutList (J : Full A.n) := ∀ H : Full A.n, J ≤ H → Option (Sym2 (localize J H).verts)

theorem Grown.plans (h : Grown P bg I J) (s : Stop.Usable P ch C₀ C) (a : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (y : J.verts) (cuts : CutList J)
    (ok : ∀ H, ∀ b : H ∈ retained P ch J, CutOK P (localize J H) (cuts H (retained_le b).1)) :
    ∃ book : PinLedger.Book A.n,
      PinLedger.Pays P s.stop bg h₀ ch.c ch.B J (tilt P bg J) (Singles.tiltFloor P bg) Mp book ∧
      ∀ H, ∀ b : H ∈ retained P ch J, ∃ q,
        ChosenPlan P bg (localize J H) (rootAt y (retained_le b).1) (cuts H (retained_le b).1)
          (book H) q := by
  have make (H : Full A.n) : ∃ p : PinLedger.Plan H, ∀ b : H ∈ retained P ch J, ∃ q,
        ChosenPlan P bg (localize J H) (rootAt y (retained_le b).1) (cuts H (retained_le b).1)
          p q := by
    by_cases b : H ∈ retained P ch J
    · have u := retained_le b
      obtain ⟨r,M,w⟩ := prepare s h b (Specification.within u.1) (rootAt y u.1) (ok H b)
      obtain ⟨p,q,f⟩ := w.compile u.2
      exact ⟨p,fun _ => ⟨q,f⟩⟩
    exact ⟨⟨0,⊥,[],id,∅⟩,fun t => (b t).elim⟩
  choose book cert using make
  have b := s.toPrefixOK
  have pay := ((a.times rfl m P s.choice).2 s.rankOK s.stop
    (b.word b a m).tl s.groups J _ _ (h.cases ch)).2
  exact ⟨book,pay book (fun H m => (cert H m).choose_spec.valid),cert⟩

lemma Grown.ordinary (h : Grown P bg I J) (s : Stop.Usable P ch C₀ C) (a : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (y : J.verts) :
    ∃ book : PinLedger.Book A.n,
      PinLedger.Pays P s.stop bg h₀ ch.c ch.B J (tilt P bg J) (Singles.tiltFloor P bg) Mp book ∧
      ∀ H, ∀ b : H ∈ retained P ch J, ∃ q,
        ChosenPlan P bg (localize J H) (rootAt y (retained_le b).1) none (book H) q ∧
        NewtonI.Coordinates.Script P bg (book H) q.order.moves := by
  obtain ⟨book,pay,cert⟩ := h.plans s a m y (fun _ _ => none) (by intros H b e he;contradiction)
  exact ⟨book,pay,fun H b => (cert H b).imp fun _ t => ⟨t,t.flatten⟩⟩

end
end NewtonI.Seed
