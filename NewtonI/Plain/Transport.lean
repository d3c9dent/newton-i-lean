import NewtonI.Plain.Forest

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

/-- Only finitely many comparison outcomes are read by a bounded trace. -/
structure Compare (w w' : Sym2 V → ℝ) (f f' : Sym2 V → ℝ → ℝ)
    (lo hi γ : ℕ → ℝ) (N : ℝ) (r : ℕ) : Prop where
  order : ∀ e d, w e ≤ w d → w' e ≤ w' d
  low : ∀ i ≤ r, ∀ e, w e ≤ lo i ↔ w' e ≤ lo i
  high : ∀ i ≤ r, ∀ e, w e ≤ hi i ↔ w' e ≤ hi i
  sync : ∀ i ≤ r, ∀ (C : Finset (Sym2 V)) (e) (m : e ∈ C),
    cycleSpan f C ⟨e,m⟩ * w e ≤ N ^ (-(2*γ i)) →
    cycleSpan f' C ⟨e,m⟩ * w' e ≤ N ^ (-(2*γ i))

namespace Compare
variable (h : Compare w w' f f' lo hi γ N r)
include h

lemma ready (a : i ≤ r) (m : Blocks.Ready left right none S i (fun e => w e.val) lo hi) :
    Blocks.Ready left right none S i (fun e => w' e.val) lo hi :=
  ⟨fun e he => lt_of_not_ge (fun x => (m.1 e he).not_ge ((h.low _ a _).mpr x)),
    fun e he => lt_of_not_ge (fun x => (m.2 e he).not_ge ((h.high _ a _).mpr x))⟩

lemma rootRun (u : RootRun J M none w lo hi z i S Y W K) (a : i + Y.length ≤ r) :
    RootRun J M none w' lo hi z i S Y W K := by
  induction u with
  | done c t => exact .done c (h.ready a t)
  | @next S i e J₀ K L C R c d p b _ ih =>
    have l : i ≤ r := by simp at a; omega
    refine .next c ?_ p ?_ (ih (by simp at a; omega))
    · rcases d with ⟨m,t⟩|⟨m,o,t,k⟩
      · exact .inl ⟨m,(h.low _ l _).mp t⟩
      exact .inr ⟨fun u y => lt_of_not_ge (fun v => (m u y).not_ge ((h.low _ l _).mpr v)),
        o,(h.high _ l _).mp t,k⟩
    intro e₀ y
    exact b e₀ fun u t => lt_of_not_ge (fun v => (y u t).not_ge ((h.low _ l _).mp v))

lemma chords (c : Chords K T w) : Chords K T w' := by
  intro e he
  obtain ⟨a,b,j,t⟩ := c e he
  exact ⟨a,b,j,fun d y => ⟨(t d y).1,h.order _ _ (t d y).2⟩⟩

lemma walk (c : Chords K T w) (c' : Chords K T w') (ac : (liftGraph T).IsAcyclic)
    (e : Live J M) (he : e ∈ K \ T) :
    (chordWalk c e he).edges = (chordWalk c' e he).edges := by
  obtain ⟨a,d⟩ := chordWalk_spec c e he
  exact chordWalk_eq_of_witness c' ac he
    ⟨_,a,fun f m => ⟨(d f m).1,h.order _ _ (d f m).2⟩⟩
end Compare

end
end NewtonI.Plain
