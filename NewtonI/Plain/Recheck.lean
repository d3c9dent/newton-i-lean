import NewtonI.Plain.Trace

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

abbrev Compares (P Q : Trial A) (bg : Background) (p : PinLedger.Plan H) :=
  Compare (W P H) (W Q H) (clocks P H) (clocks Q H) (pinRates P bg p).lo (pinRates P bg p).hi
    (pinA bg p.i) P.N p.L.length

lemma manual {i j : ℕ} {L : Layout H.verts} {Z : Finset (Sym2 H.verts)}
    (h : Compares P Q bg p) (m : Manual L p.M (pinRates P bg p) Z i l j)
    (u : i + l.length ≤ p.L.length) : Manual L p.M (pinRates Q bg p) Z i l j := by
  induction m with
  | nil i => exact .nil i
  | @cons i j x l y d _ ih =>
    rw [List.length_cons] at u
    have b : i ≤ p.L.length := by omega
    refine .cons ⟨?_,y.common⟩ d (ih (by omega))
    intro d' L' k v
    have w := y.apply L' k v
    cases x with
    | weak e => exact (h.low i b e).mp w
    | ordinary e r => exact ⟨(h.high i b e).mp w.1,w.2⟩
    | group E =>
      intro e m
      obtain ⟨C,t,a,s⟩ := w e m
      refine ⟨C,⟨t.mem,t.loop,?_,fun f m => h.order _ _ (t.least f m),
        h.sync i b _ _ t.mem t.span⟩,a,s⟩
      exact lt_of_not_ge (fun y => t.heavy.not_ge ((h.low _ b _).mpr y))

lemma script (h : Compares P Q bg p)
    (gap : Pins.Gap H Q.pinQ Q.N (pinLevels bg) p.i)
    (eq : p.M = pinPairs Q H (pinLevels bg (p.i+1)))
    (m : Script P bg p l) : Script Q bg p l := by
  refine ⟨?_,manual h m.manual (by rw [Nat.zero_add];exact m.short),m.covered,m.short⟩
  obtain ⟨hi,_,_,mt,nd,len,sub,ac,st,root,num,mem,rest⟩ := m.valid
  exact ⟨hi,gap,eq,mt,nd,len,sub,ac,st,root,num,mem,rest⟩

end
end NewtonI.Plain

