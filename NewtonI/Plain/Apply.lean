import NewtonI.Plain.Mass
import NewtonI.Tree.Accounts
import CoulombR3.Section3.PlainData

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

def emptyList (P : Trial A) (Mp : ℕ) : P.Prescribed Mp :=
  ⟨∅,fun _ => univ,by simp,by simp,by simp⟩

def domain (P : Trial A) (bg : Background) (Mp : ℕ) (B : ℝ) (p : PinLedger.Plan H) :=
  Pins.admissible H A.T P.P.sample B (clockBudget bg Mp)
    (pairException P (d2 bg)) (P.goodQ bg (emptyList P Mp) (p.iq P))

lemma project_in (s : P.Stopped) (x : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B D₀ f₀))
    (r : Script P bg (decode t) (moves t)) (a : t.F = marks P bg H)
    (w : Records P bg (decode t) (book t d)) {u : Pins.Times A.n}
    (y : u ∈ domain P bg Mp ch.B (decode t)) :
    Region P ch Mp D₀ f₀ t d (project t.q u) := by
  have k := read_time s (emptyList P Mp) r.valid y
  refine ⟨x,r,a,w,on_tree (frameOf t) r.valid k y.2.2,?_,?_,?_⟩
  · exact mem_feasible _ _ _ ((time_transfer t.span P.P.sample u).trans y.2.1)
  · exact Coarse.centered_project s t.span (pr:=emptyList P Mp) (iq:=(decode t).iq P)
      (fun e he => (y.1 e he).1)
  exact fun i => (y.1 _ (mem_label t.span i)).2

lemma Region.ready {v : TreeVolume.Times t.q} (u : Region P ch Mp D₀ f₀ t d v)
    (s : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n) :
    NewtonI.Coordinates.Ready P ch Mp C₀ (decode t) (moves t) (Tree.pad t.q v) (fun _ => 0) :=
  tree_ready (s.toPrefixOK.chosen c u.witness) u.script.play (frameOf t) t.x
    (s.pin _ u.script.valid.1) u.clock (fun _ _ => ⟨le_rfl,P.P.origin⟩)

lemma Region.observed {v : TreeVolume.Times t.q} (u : Region P ch Mp D₀ f₀ t d v)
    (s : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    {d₀ : ℝ} (z : Restore.Band bg d₀) (bk : P.P.a.a = a)
    {f : ℝ≥0∞} {g₀ : TreeVolume.Config (Ed t.q) → ℝ≥0∞}
    (dom : ∀ y, MatchesPins t.turn t.x ∅ v
      (lay (decode t) (moves t) t.q v (fun _ => 0)) (rad H d₀) P y → f ≤ g₀ (pack v y)) :
    Observed P ch Mp C₀ (Stop.armPower ch.c) C (decode t) (moves t) (book t d)
      t.turn t.x ∅ v (fun _ => 0) a d₀ f g₀ := by
  have r := u.ready s c
  refine ⟨⟨r,u.stamp,fun _ => u.script.covered,fun _ => s.bulk⟩,bk,fun _ h => False.elim h,?_,dom⟩
  intro i hi
  exact edgeException_speed P _ (bridge_not_fast (schemeOf (t:=t) z) r t.turn hi) (u.good i)

def charge (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (D₀ : Full A.n) (f₀ : ℕ → ℝ) (g : ℕ) (H : Full A.n) :=
  ∑ t : Entry bg h₀ g H, ∑ d : Badge A t, invoice P ch Mp D₀ f₀ t d

lemma charge_paid (s : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    (x : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B D₀ f₀)) (r : Script P bg p l) :
    ENNReal.ofReal (Pins.retainedCost (P.marked (nu bg)) (plain29 g) (P.N ^ zeta bg) P.eventW H *
      (Pins.timeProduct P.eventμ H).real (domain P bg Mp ch.B p)) ≤ charge P ch Mp D₀ f₀ g H := by
  by_cases he : Pins.rankH (P.marked (nu bg)) H = g
  · obtain ⟨t,rfl,rfl,a⟩ := entry_of r (s.toPrefixOK.chosen c x) he
    obtain ⟨d,k⟩ := book_exists r s.toPrefixOK a
    exact (projection_paid r he (fun u m => project_in s.stop x r a k m)).trans
      ((Finset.single_le_sum (f:=fun d : Badge A t => invoice P ch Mp D₀ f₀ t d)
        (fun _ _ => bot_le) (Finset.mem_univ d)).trans
          (Finset.single_le_sum (f:=fun t : Entry bg h₀ g H => ∑ d : Badge A t, invoice P ch Mp D₀ f₀ t d)
            (fun _ _ => bot_le) (Finset.mem_univ t)))
  simp [Pins.retainedCost,Pins.outerWeight,plain29,he]

end
end NewtonI.Plain



