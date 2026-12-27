import NewtonI.Plain.Camera
import NewtonI.Plain.Apply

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

variable {x : H.verts} {L : Layout H.verts} {y : Phases (Ed q) × PhasePoint}
  {s : ℝ}

lemma lens_eq (P : Trial A) (i : H.verts) {t : ℝ} (m : t ∈ P.P.J) :
    lens (H:=H) P i t = P.P.z t i := by rw [lens,P.live_eq m]

lemma camera_eq (fit : L.Fits P.P.s)
    (u : ∀ i : Ed q, max (v i) 0 ∈ P.P.J) :
    capture P o use v L = pinData o use v L P := by
  funext j
  have c : L.anchor (o.child j) ∈ P.P.J :=
    ⟨le_max_right ..,fit _⟩
  unfold capture pinData
  split
  · rw [lens_eq _ _ c,lens_eq _ _ c]; rfl
  rw [lens_eq _ _ (u j),lens_eq _ _ (u j)]; rfl

lemma identify_at (f : Frame p q) (a : Playback P bg p l) (fit : L.Fits P.P.s)
    (u : ∀ i : Ed q, max (v i) 0 ∈ P.P.J) :
    FirstEquality.code q s (pack v y) = FirstEquality.code q s (imageAt P o x use v L) ↔
      MatchesPins o x use v L s P y := by
  have st (j : Ed q) (m : lost q j) : pinData o use v L P j = actual o v P j := by
    have g : q.order.R ≤ q.order.forest := by rw [f.pair,f.forest];exact a.valid.2.2.2.2.2.2.1
    exact if_neg (fun h => m (edgeSet_mono g h.1))
  have t : L.anchor x ∈ P.P.J := ⟨le_max_right ..,fit x⟩
  simp only [FirstEquality.code,imageAt,TreeVolume.pack,Prod.mk.injEq,lens_eq _ _ t,camera_eq fit u]
  constructor
  · rintro ⟨_,e,h₁,h₂⟩
    refine ⟨e,fun j g => ?_,fun j g => ?_⟩
    · simpa only [show ¬lost q j from not_not.mpr g,↓reduceIte] using congrFun h₁ j
    simpa only [g,↓reduceIte,st j g] using congrFun h₂ j
  intro b
  refine ⟨rfl,b.root,?_,?_⟩
  · funext j
    split
    · rfl
    rename_i l
    exact b.kept j (not_not.mp (show ¬(j.val ∉ q.order.forest.edgeSet) from l))
  funext j
  split
  · rename_i g; rw [st j g]; exact b.free j g
  rfl

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}

abbrev plainLayout (t : Entry bg h₀ g H) (v : TreeVolume.Times t.q) :=
  lay (decode t) (moves t) t.q v (fun _ => 0)

lemma Region.identity {v : TreeVolume.Times t.q} (u : Region P ch Mp D₀ f₀ t d v)
    (k : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    {y : Phases (Ed t.q) × PhasePoint} :
    FirstEquality.code t.q s (pack v y) =
      FirstEquality.code t.q s (imageAt P t.turn t.x ∅ v (plainLayout t v)) ↔
      MatchesPins t.turn t.x ∅ v (plainLayout t v) s P y := by
  have r := u.ready k c
  apply identify_at (frameOf t) u.script.play (fun i => (r.fits r i).trans (min_le_left ..))
  intro i
  exact ⟨le_max_right ..,max_le (u.clock.span i).2 P.P.origin⟩

end
end NewtonI.Plain

