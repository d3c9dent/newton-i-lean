import NewtonI.Coordinates.Move

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}
open Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Forest
variable {bg : Background} {p : PinLedger.Plan H} {u : PairId A.n → ℝ}
  {a b c B α ε m : ℝ} {k : Trial.Ranks}
open Replay
open CoulombR3.Section3.Coordinates.Tree
attribute [local instance high] Replay.liveEq
variable {l : List (Move H.verts)} {i j : ℕ} {t₀ : H.verts → ℝ}
abbrev stages (bg : Background) := Pins.Powers.count (Gcut bg)
def gate (bg : Background) := toll (stages bg)
def limit (bg : Background) := ((2*(Gcut bg):ℕ):ℝ)

variable {W : CoordPowers (stages bg)} {g h : ℝ}
structure Rails (T : Twin P Q) (L : Layout H.verts) (bg : Background) (p : PinLedger.Plan H)
    (u : PairId A.n → ℝ) (W : CoordPowers (stages bg)) (g δ : ℝ) : Prop where
  lo : ∀ i : Fin (stages bg), W.a i = pinA bg p.i i
  hi : ∀ i : Fin (stages bg), W.b i = pinB bg p.i i
  bands : Bands W (pinParam bg p.i) 2 (P.L.chi/5) g P.N δ
  estimates : Estimates P Q bg p u
  ac : p.U.IsAcyclic
  wf : (↑p.paths : Set _) ⊆ p.U.edgeSet
  wire : Weld p L u
  rooted : ∃ d, L.Rooted p.M d
  fit : L.Fits (P.commonTime Q)

variable (v : Rails T L bg p u W g δ)
include v
lemma Rails.start_at (hi : i < (stages bg)) (h2 : h ≤ 2)
    (old : Ordered T H.verts L J (h * cap W (i+1) P.N) X) :
    Ordered T H.verts L J (start (pinA bg p.i i) P.N) X := by
  have a := v.bands.next i hi
  rw [v.lo] at a
  exact old.mono ((mul_le_mul_of_nonneg_right h2 (v.bands.cap_nn _)).trans a) le_rfl

lemma Rails.finish_at (hi : i < (stages bg)) (h1 : 1 ≤ h)
    (old : Ordered T H.verts L J (finish (pinB bg p.i i) P.N) X) :
    Ordered T H.verts L J (h * cap W i P.N) X := by
  apply old.mono _ le_rfl
  apply le_trans _ (le_mul_of_one_le_left (v.bands.cap_nn _) h1)
  rw [cap,level,dite_eq_left hi,v.hi]; exact le_rfl

lemma Rails.room (hi : i < (stages bg)) :
    Slot 2 (pinA bg p.i i) (pinB bg p.i i) (P.L.chi/5) g P.N δ := by
  have f := v.bands.atSlot ⟨i,hi⟩
  rwa [v.lo,v.hi] at f

theorem Rails.reinsert
    (lft : Book L p.M (pinRates P bg p) Z i l j)
    (rgt : Book L p.M (pinRates Q bg p) Z i l j)
    (bound : j ≤ (stages bg)) (cl : Anchored L l)
    (mem : covered l ⊆ edges H.coe) (cnt : ((covered l).card:ℝ) ≤ g)
    (dis : Disjoint (edges p.M) (covered l ∪ Z))
    (h1 : 1 ≤ h) (h2 : h ≤ 2)
    (old : Ordered T H.verts L (edges p.M ∪ Z) (h * cap W j P.N) X) :
    Ordered T H.verts L (edges p.M ∪ (covered l ∪ Z))
      (h * cap W i P.N) (l.length*δ+X) := by
  induction lft with
  | nil => simpa using old
  | @cons i j s l e dd a ih =>
    cases rgt with
    | cons e' _ a' =>
      have q := a.length
      have hi : i < (stages bg) := by omega
      rw [covered_cons,Finset.union_assoc,Finset.disjoint_union_right] at dis
      rw [covered_cons] at mem cnt
      have c : (s.edges.card:ℝ) ≤ g :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)).trans cnt
      have c' : ((covered l).card:ℝ) ≤ g :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)).trans cnt
      have b' := ih a' bound cl.tail
        (Finset.subset_union_right.trans mem) c' dis.2 old
      obtain ⟨d,o⟩ := v.rooted
      have r := insert_move v.estimates hi v.ac v.wf v.wire o v.fit (v.room hi) e e'
        (by rintro _ _ rfl; exact cl _ _ (List.mem_cons_self ..))
        c (Finset.subset_union_left.trans mem)
        dis.2 (Finset.disjoint_union_right.mpr ⟨dis.1.symm,dd⟩) (v.start_at hi h2 b')
      rw [covered_cons,Finset.union_assoc,Finset.union_left_comm (edges p.M) s.edges,
        List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ,add_assoc δ]
      exact v.finish_at hi h1 r
end
end NewtonI.Coordinates
