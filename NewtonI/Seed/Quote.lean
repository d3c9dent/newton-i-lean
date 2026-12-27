import NewtonI.Seed.Badge
import NewtonI.Seed.Picture
import NewtonI.Count.Ranks
import NewtonI.Plain.Quote
import CoulombR3.Section3.SeedSize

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
variable {e : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t} {u : Pins.Times A.n}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

lemma edge_v (t : Pass bg h₀ H) : Fintype.card (Ed t.q) + 1 = Fintype.card H.verts := by
  rw [(size_tree t.tree).1,← Set.fintypeCard_eq_ncard]

variable (f : Quote F ch Mp C₀ a J₀)
include f



lemma fixed (t : Pass bg h₀ H) {m : ℝ≥0∞} (h : m ≤ J₀) :
    m ≤ J₀^Fintype.card H.verts := h.trans (le_self_pow₀ f.one t.order_pos.ne')

lemma edges_all (t : Pass bg h₀ H) {m : ℝ≥0∞} (h : m ≤ J₀) :
    m^Fintype.card (Ed t.q) ≤ J₀^Fintype.card H.verts :=
  (pow_le_pow_left' h _).trans (pow_le_pow_right₀ f.one (by have := edge_v t; omega))

lemma full (t : Pass bg h₀ H) {m : ℝ≥0∞} (h : m^(Gcut bg+1) ≤ J₀) :
    m^H.edgeSet.ncard ≤ J₀^Fintype.card H.verts := by
  rcases le_total 1 m with s|s
  · refine (pow_le_pow_right₀ s t.sparsity).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left' h _
  exact (pow_le_one₀ (by simp) s).trans (one_le_pow₀ f.one)

omit f in
lemma nu_exterior (bg : Background) :
    13*nu bg*(Gcut bg:ℝ) ≤ roughD0/2 := by
  have z := (Count.rank_scales bg (err:=1) one_pos).2.2.2.1
  have h : 0 ≤ ((Gcut bg:ℝ) * (zeta bg + 24 * lam bg)) := by
    unfold zeta; have := lam_pos bg; positivity
  change _ ≤ d0/2
  have y : 0 < d0 := by norm_num [d0]
  linarith only [z,h,y]

end
end NewtonI.Seed

