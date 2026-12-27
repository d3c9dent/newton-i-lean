import NewtonI.Seed.Margins

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 420000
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

def base (P : Trial A) (bg : Background) (J : Full A.n) :=
  capFactor (P.N^zeta bg) P.eventW J * ∏ e ∈ edges J, P.eventW e

def rank (P : Trial A) (bg : Background) (J : Full A.n) :=
  seedRank29 (P.marked (nu bg)) J

def tilt (P : Trial A) (bg : Background) (J : Full A.n) :=
  tilt29 P.N (alpha bg) (rank P bg J)

structure Grown (P : Trial A) (bg : Background) (I J : Full A.n) : Prop where
  ended : Ended P.N (seedEta bg) (alpha bg) (seedB bg) P.eventW (Gcut bg) (seedK bg) I J
  room : rank P bg J < Gcut bg
  mass : P.N^(-2:ℝ) ≤ base P bg J

lemma Grown.connected (h : Grown P bg I J) : J.Connected := h.ended.2.2.2.1
lemma Grown.size (h : Grown P bg I J) : J.edgeSet.ncard ≤ seedLimit bg :=
  h.ended.2.2.2.2.1

lemma Grown.rank_le (h : Grown P bg I J) (h₀ : 0 < err) : rank P bg J ≤ (ranks bg err h₀).r := by
  have v := (ranks bg err h₀).range.2.2
  have k : rank P bg J < (ranks bg err h₀).g := by rw [ranks_g];exact h.room
  omega

lemma Grown.cases (h : Grown P bg I J) (ch : FixedChoice bg err h₀) :
    P.Cases (ranks bg err h₀) ch.c ch.B (alpha bg) (k1 bg err) J (tilt P bg J)
      (Singles.tiltFloor P bg) :=
  .inr ⟨h.connected,h.size.trans (k1_ge_seed bg err),h.rank_le h₀,h.mass,rfl,rfl⟩

lemma grow (s : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    (r : Reduction.Seed P.N P.eventW (seedK bg) I) : ∃ J, Grown P bg I J := by
  have st : P.bounded (ranks bg err h₀) (seedLimit bg) := by
    intro U v h l t
    exact (c.base.graphs rfl P s.rankOK).2.2.2 U v h (l.trans (k1_ge_seed bg err)) t
  have work := P.lemma_grow (P:=ranks bg err h₀) (k:=seedK bg) (I:=I) (alpha_pos bg)
    (seedB_pos bg) (seedEta_pos bg)
  rw [ranks_g] at work
  obtain ⟨J,w,e,u⟩ := (work (small_alpha bg) st r).1
  exact ⟨J,w,e,u⟩

lemma Grown.loss_small (h : Grown P bg I J) (v : loss P.N P.eventW I ≤ alpha bg) :
    loss P.N P.eventW J ≤ negativeAllowance bg := by
  have m := h.ended.2.2.2.2.2
  have d : 1 ≤ ((Gcut bg:ℝ)+1)^3 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  unfold negativeAllowance
  linarith only [m,v,alpha_pos bg,le_mul_of_one_le_left (alpha_pos bg).le d]

end
end NewtonI.Seed

