import NewtonI.Singles.Seed

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

abbrev Levels (n : ℕ) := Option (Fin (Weights.bins n))

def mode {n : ℕ} : Levels n → Special
  | none => .binary
  | some j => .depth (dyad j)

def bonus (bg : Physical.Background) (err : ℝ) {n : ℕ} : Levels n → ℝ
  | none => xi bg err
  | some _ => 0

def baseRank {n : ℕ} : Levels n → ℕ
  | none => 1
  | some _ => 0

def Hit (P : Trial A) (ch : FixedChoice bg err h₀) (e : Edge A.n) : Levels A.n → Prop
  | none => P.P.tiny e ∧ P.N^(xi bg err)*P.G.w e ≤ P.starZ (ranks bg err h₀) ch.c ch.B (alpha bg) e
  | some j => DepthBand P e (dyad j) (df bg err)

variable {u : Levels A.n}

lemma hit_of_singles (p : PrefixOK P ch C₀) (h : Run.Singles P ch) :
    ∃ e : Edge A.n, ∃ u, Hit P ch e u := by
  rcases h with r|⟨e,hd,ha,hl,ht⟩
  · unfold starClear at r
    push Not at r
    obtain ⟨e,k,l⟩ := r
    exact ⟨e,none,k,l⟩
  · have hq : P.q.c = cf bg err := by rw [p.choice];rfl
    have hf : P.q.df = df bg err := by rw [p.choice];rfl
    have x : (P.G.path e).S ≤ P.G.Q e :=
      (Real.rpow_le_rpow_of_exponent_le P.one
        (by norm_num : -(1:ℝ)/3 ≤ -(7:ℝ)/25)).trans ha.le
    have y : P.G.Q e ≤ 1 := hl.le.trans (Real.rpow_le_one_of_one_le_of_nonpos
      P.one (by rw [hq]; exact neg_nonpos.mpr (cf_pos bg h₀).le))
    obtain ⟨j,hj,l,r⟩ := (P.G.path e).exists_bin x y
    exact ⟨e,some ⟨j,Finset.mem_range.mp hj⟩,hd,ha,by rw [ht,hf],l.le,r,(df_pos bg h₀).le⟩

namespace Hit

lemma rank (v : Hit P ch e u) (s : PrefixOK P ch C₀) :
    P.markRank (ranks bg err h₀) (dimer e) = baseRank u := by
  have hn : (ranks bg err h₀).ν = P.L.nu := (Tree.nu_eq s).symm
  rw [pair_rank]
  cases u with
  | none => rw [ite_eq_left ((P.marked_iff _ hn).mpr (P.binary_fuse v.1))];rfl
  | some j =>
    have t : key e ∉ P.marked (ranks bg err h₀).ν := fun y => DepthBand.outside v s ((P.marked_iff _ hn).mp y)
    rw [ite_eq_right t];rfl

lemma lower (v : Hit P ch e u) (s : PrefixOK P ch C₀)
    (small : Real.exp (1/(ch.c^2 * Real.log P.N)) ≤ 2) :
    P.N^(bonus bg err u)*P.G.w e ≤ 2*seedZ P ch e := by
  cases u with
  | none =>
    have r := v.rank s
    have z : seedZ P ch e = P.starZ (ranks bg err h₀) ch.c ch.B (alpha bg) e := by
      unfold seedZ tilt
      rw [r]; rfl
    rw [z]
    exact v.2.trans (le_mul_of_one_le_left
      (le_trans (mul_nonneg (Real.rpow_pos_of_pos P.nn _).le (P.G.ww _).le) v.2) (by norm_num))
  | some j =>
    rw [bonus,Real.rpow_zero,one_mul]
    exact seed_half P ch e small

end Hit

end
end NewtonI.Singles
