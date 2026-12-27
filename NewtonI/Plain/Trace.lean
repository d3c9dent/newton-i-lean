import NewtonI.Plain.Transport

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

variable {V : Type} [Fintype V] {J M U : SimpleGraph V}
  {w w' : Sym2 V → ℝ} {lo hi γ : ℕ → ℝ} {z : M.ConnectedComponent → V}
  {i j r : ℕ} {S K T : Finset (Live J M)} {L : List (Sym2 V)}
  {W : List (M.ConnectedComponent × Live J M)} {Y : List (Live J M)}
  {f f' : Sym2 V → ℝ → ℝ} {N : ℝ} {F : Finset (Sym2 V)}

namespace Compare
variable (h : Compare w w' f f' lo hi γ N r)
include h

lemma cover (a : i ≤ r) (c : Chords K T w) (ac : (liftGraph T).IsAcyclic)
    (u : Covers J M U f w N γ k F i K T) :
    Covers J M U f' w' N γ k F i K T := by
  constructor
  · intro e he
    obtain ⟨C,m,l,t,s⟩ := u.1 e he
    exact ⟨C,m,l,fun d y z => ⟨(t d y z).1,(t d y z).2.1,h.order _ _ (t d y z).2.2⟩,
      h.sync _ a C _ m s⟩
  intro c'
  obtain ⟨v,y⟩ := u.2 c
  constructor
  · intro e he
    obtain ⟨m,l,t,s,j⟩ := v e he
    have eq : chordCycle c' e he = chordCycle c e he := by
      rw [chordCycle,chordCycle,h.walk c c' ac e he]
    have u₁ := h.sync _ a _ _ m s
    have u₂ : ∀ (D : Finset (Sym2 V)) (m' : e.val ∈ D), D = chordCycle c e he →
        cycleSpan f' D ⟨e.val,m'⟩ * w' e.val ≤ N ^ (-(2*γ i)) := by
      rintro _ _ rfl
      exact u₁
    refine ⟨mem_chordCycle c' e he,eq.symm ▸ l,?_,u₂ _ (mem_chordCycle c' e he) eq,by rw [eq]; exact j⟩
    intro d z n
    obtain ⟨r₀,r₁,b⟩ := t d (eq ▸ z) n
    exact ⟨r₀,r₁,h.order _ _ b⟩
  · intro e he d z
    exact y e he d (by rwa [h.walk c c' ac e he])

lemma trace (u : BoundTrace J M none w lo hi z (Covers J M U f w N γ k F) i S L j W K)
    (a : j ≤ r) :
    BoundTrace J M none w' lo hi z (Covers J M U f' w' N γ k F) i S L j W K := by
  induction u with
  | stop t => exact .stop (h.rootRun t a)
  | @batch i S C Q K B T L j W H t b d c v incl ac u y tail ih =>
    have t₀ : i+C.length ≤ r := (Nat.le_succ _).trans ((boundTrace_start tail).trans a)
    exact .batch (h.rootRun t t₀) b d c (h.ready t₀ v) incl ac (h.chords u)
      (h.cover t₀ u ac y) (ih a)
end Compare

end
end NewtonI.Plain

