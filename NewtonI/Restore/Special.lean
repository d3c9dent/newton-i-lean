import NewtonI.Restore.Deleted

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay

def Spot (P : Trial A) (i j : Fin A.n) :=
  P.G.fuse P.L (P.label s(i,j)) ∨ P.G.angle P.L (P.label s(i,j))

lemma conflict (a : P.Stopped) {e f : Edge A.n}
    (he : P.G.fuse P.L e) (hf : P.G.angle P.L f) (h : e.Adj f) : False := by
  have l := (P.proposition_local a).neighbors f hf e (P.adj.mpr h.symm)
  have gap : P.L.lamStar < 1/3-5*P.L.nu := by
    have hl := P.L.hlamStar_lt
    norm_num at hl
    linarith [P.L.hnu_lt,P.L.hlamStar_lo]
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one gap).not_ge
    ((P.G.fuse_weight P.L (P.sizes a) he).trans l)

lemma unique (a : P.Stopped) (ij : i ≠ j) (ik : i ≠ k)
    (x : Spot P i j) (y : Spot P i k) : k = j := by
  by_contra h
  have ne : (P.label s(i,j)).Adj (P.label s(i,k)) := by
    rw [Trial.label,Trial.label,edge_pair P.thre ij,edge_pair P.thre ik]
    exact Edge.adjacent ij ik (Ne.symm h)
  rcases x with x|x <;> rcases y with y|y
  · exact (P.proposition_local a).matching _ x _ y (P.adj.mpr ne)
  · exact conflict a x y ne
  · exact conflict a y x ne.symm
  exact (P.proposition_local a).angle _ x _ y (P.adj.mpr ne)

lemma level_gap (bg : Background) {i : ℕ} (hi : i ≤ (Gcut bg)) :
    1000000000 * pinLevels bg (i+1) < (pinParam bg i).chi := by
  obtain ⟨a,b,c⟩ := pin_stage bg hi (show 0 < Pins.Powers.count (Gcut bg) by unfold Pins.Powers.count; omega)
  linarith only [a,b,c]

def Border (P : Trial A) (H : Full A.n) (d : ℝ) :=
  ∀ i ∈ H.verts, ∀ j, i ≠ j → s(i,j) ∉ H.edgeSet → P.w i j ≤ P.N^d
lemma border (a : NewtonI.Coordinates.Ready P ch Mp C₀ p l u t₀) (hd : 2*eps bg err ≤ d) :
    Border P H d := by
  obtain ⟨G,rfl₀,b⟩ := a.boundary
  intro i hi j ij miss
  have hh : 2*eps bg err < (Physical.ranks bg err h).ζ := ch.hEpsZeta
  rw [← P.event_pair ij]
  have ht : touching29 G.1.sub s(i,j) := by
    refine ⟨?_, i,j,rfl,by simpa [rfl₀] using hi,(SimpleGraph.top_adj _ _).2 ij⟩
    intro e
    exact miss (by simpa [rfl₀] using e)
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le P.one hd)
  by_cases hj : ∀ x ∈ s(i,j), x ∈ G.1.sub.verts
  · have g := (b.2 _ ht).1 hj
    rcases min_le_iff.mp g with m|m
    · exact m.trans (Real.rpow_le_rpow_of_exponent_le P.one (sub_le_self _ (alpha_pos bg).le))
    exact False.elim ((Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
      (show 2*eps bg err-alpha bg < (Physical.ranks bg err h).ζ by linarith [alpha_pos bg])).not_ge m)
  exact (b.2 _ ht).2 hj

end
end NewtonI.Restore

