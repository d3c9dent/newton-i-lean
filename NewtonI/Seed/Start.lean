import NewtonI.Seed.Growth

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

def InitialGraph (P : Trial A) (bg : Background) (I : Full A.n) :=
  Reduction.Seed P.N P.eventW (seedK bg) I

def Adjacent (P : Trial A) (bg : Background) (e f : Edge A.n) :=
  e.Adj f ∧ (P.localHit e f ∨ ∃ i ≤ Gcut bg, Stop.IntervalHit P (pinParam bg i) e)

def Numbers (bg : Background) (m : ℕ) (a b : ℝ) :=
  (m = kCyc bg ∧ a = aCyc bg ∧ b = bCyc bg) ∨
    ∃ i ≤ Gcut bg, ∃ j < Pins.Powers.count (Gcut bg),
      m = Sync.size (Gcut bg) (pinB bg i j) ∧ a = pinA bg i j ∧ b = pinB bg i j

lemma Numbers.range (u : Numbers bg k a b) :
    0 < a ∧ 0 < b ∧ seedB bg ≤ b ∧ k ≤ seedK bg ∧ a*k ≤ alpha bg := by
  rcases u with ⟨rfl,rfl,rfl⟩|⟨i,hi,j,hj,rfl,rfl,rfl⟩
  · refine ⟨aCyc_pos bg,bCyc_pos bg,seedB_le_main bg,mainK bg,?_⟩
    have x : aCyc bg ≤ alpha bg/(2*max (kCyc bg:ℝ) 1) := min_le_right _ _
    have y : 0 < max (kCyc bg:ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    refine le_trans (mul_le_mul_of_nonneg_left (show (kCyc bg:ℝ) ≤ 2*max (kCyc bg:ℝ) 1 by
      linarith only [y,le_max_left (kCyc bg:ℝ) 1]) (aCyc_pos bg).le) ?_
    exact (le_div_iff₀ (by positivity)).mp x
  obtain ⟨a,_,c,d,_,e,_,v⟩ := (pinLimits bg).tests i hi j hj
  exact ⟨a,d,c,e,v.le.trans (min_le_left ..)⟩

lemma Adjacent.large (u : Adjacent P bg e f) : 1 ≤ P.G.w e ∨ 1 ≤ P.G.w f := by
  rcases u.2 with h|⟨i,_,a,b,_,_,_,_,_,l,_⟩
  · exact P.local_large h
  let := (P.G.extra e).ω.finite
  have z := (pinParam bg i).hlam_pos
  exact .inl ((Real.one_le_rpow P.one (by linarith : 0 ≤ 2*(pinParam bg i).lam)).trans
    ((P.G.threshold_large _ e).trans (l.trans (measureReal_mono (subset_univ _)))))

lemma Adjacent.start (u : Adjacent P bg e f) :
    ∃ I : Full A.n, InitialGraph P bg I ∧ edges I = {key e,key f} := by
  obtain ⟨I,hc,he⟩ := Trial.local_graph u.1
  refine ⟨I,⟨hc,fun l _ => P.event_pos l,?_,?_⟩,he⟩
  · rw [← card_edges,he]
    exact (Finset.card_insert_le ..).trans (by simp)
  refine pair_loss P.G.N_one P.eventW (key e) (key f) ?_ ?_ ?_ (by ext x; rw [he]; simp)
  · rw [Singles.edge_weight]; exact P.minimum_weight e
  · rw [Singles.edge_weight]; exact P.minimum_weight f
  · rw [Singles.edge_weight,Singles.edge_weight]; exact u.large

lemma other (r : Run.Other P bg) :
    (∃ e f, Adjacent P bg e f) ∨ ∃ m a b, Numbers bg m a b ∧ Stop.CycleHit P m a b := by
  rcases r with l|⟨i,hi,e,w⟩|c|v
  · unfold localClear at l
    push Not at l
    obtain ⟨e,f,h,k⟩ := l
    exact .inl ⟨e,f,h,.inl k⟩
  · obtain ⟨f,t⟩ := P.has_neighbor e
    exact .inl ⟨e,f,t,.inr ⟨i,hi,w⟩⟩
  · exact .inr ⟨_,_,_,.inl ⟨rfl,rfl,rfl⟩,c⟩
  unfold Stop.NoPin at v
  push Not at v
  obtain ⟨i,hi,j,hj,h⟩ := v
  exact .inr ⟨_,_,_,.inr ⟨i,hi,j,hj,rfl,rfl,rfl⟩,h⟩

end
end NewtonI.Seed
