import NewtonI.Singles.Mass
import NewtonI.Plain.Quote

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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
open Coarse
open FirstEquality (power)
variable {Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))}
variable (b : Plate ch Mp C₀ C a δ t d h u Q Z)
variable {J : ℝ≥0∞} (f : Plain.Quote A.D.B ch Mp C₀ a J)

def freeRank (t : Entry bg h₀ g H) (u : Levels A.n) :=
  (omitted t.q).card = 0 ∧ g ≤ baseRank u

def gain (t : Entry bg h₀ g H) (u : Levels A.n) : ℝ :=
  if freeRank t u then 0 else -d0

lemma freeRank.links (i : freeRank t u) : bridges t.q = 0 :=
  t.low (no_chord t.tree t.span i.1)

def others (t : Entry bg h₀ g H) (h : Ed t.q) :=
  (Finset.univ.erase h).filter (· ∈ tags t)

lemma alone_of_zero (a : (others t h).card = 0) : tags t ⊆ {h} := by
  intro i hi
  by_contra ne
  have h₀ : i ∈ others t h := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,hi⟩
  rw [Finset.card_eq_zero.mp a] at h₀
  contradiction

include b in
lemma Plate.small_rank (ne : (⋃ r, Z r).Nonempty)
    (solo : tags t ⊆ {h}) (zero : (omitted t.q).card = 0) : freeRank t u := by
  refine ⟨zero,?_⟩
  have eq := slots_rank t
  rw [zero,zero_add] at eq
  rw [←eq]
  cases u with
  | none =>
    exact (Finset.card_le_card (t:=({h} : Finset (Ed t.q))) fun i hi =>
      Finset.mem_singleton.mpr (solo (Finset.mem_filter.mp hi).2)).trans_eq (Finset.card_singleton _)
  | some j =>
    exact le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i hi => by
      have m := (Finset.mem_filter.mp hi).2
      exact b.zero_depth rfl ne ((show i = h from solo m) ▸ m)))

include b f
lemma Plate.product :
    (∏ i ∈ Finset.univ.erase h, Tree.laws (Plain.fees Q ch a δ t) i univ) ≤
      J^Fintype.card H.verts * power A.n (-(1/2:ℝ)*(others t h).card) := by
  refine (Finset.prod_le_prod (fun i _ => b.rate i)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,←Finset.prod_filter,Finset.prod_const,power_times]
  refine mul_le_mul' ?_ le_rfl
  refine le_trans ?_ (f.edges t f.mass)
  exact pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr (le_max_left ..))
    ((Finset.card_le_univ _))

lemma Plate.no_chord_needed
    (ok : freeRank t u ∨ 0 < (others t h).card) :
    lawAt Q ch a δ t h u (⋃ r, Z r) ≤
      (J^Fintype.card H.verts)^2 *
      (ENNReal.ofReal ((mode u).cost A bg a (df bg err)) *
        power A.n (gain t u + 3*dg bg err/2)) := by
  have a₁ : -(1/2:ℝ)*(others t h).card ≤ gain t u := by
    unfold gain
    split
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    · rename_i n
      have l : 1 ≤ ((others t h).card:ℝ) := by exact_mod_cast (ok.resolve_left n)
      norm_num [d0]; linarith
  have e := b.product f
  have v := e.trans (mul_le_mul' le_rfl (power_le (show 1 ≤ (A.n:ℝ) from Q.one) a₁))
  refine b.rectangle.trans ((mul_le_mul' (mul_le_mul' le_rfl v)
    (mul_le_mul' (f.fixed t f.root) le_rfl)).trans_eq ?_)
  rw [power_plus (show 0 < (A.n:ℝ) from Q.nn),sq]
  ac_rfl

end
end NewtonI.Singles


