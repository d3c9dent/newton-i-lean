import NewtonI.Singles.Charge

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

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
def books (P : Trial A) (ch : FixedChoice bg err h₀) (e : Edge A.n) :=
  Pins.underlying (Good P bg h₀ ch.c ch.B (dimer e) (tiltFloor P bg))

lemma choose_book (s : Stop.Usable P ch C₀ C) (a : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (v : Hit P ch e u) :
    ∃ L : PinLedger.Book A.n,
      (∀ H ∈ books P ch e, ∃ l, Script P bg (L H) l) ∧
      seedZ P ch e / 2 ≤ ∑ H ∈ books P ch e, entryCost P bg h₀ Mp ch.B e u (L H) := by
  obtain ⟨L,pay,rd⟩ := pin_coordinates s.toPrefixOK a m s.groups s.pin (v.cases m a s.toPrefixOK)
  refine ⟨L,?_,?_⟩
  · intro H x
    obtain ⟨l,_,r,_⟩ := rd H x
    exact ⟨l,r⟩
  have get := pay (fun _ => emptyList P Mp)
    (fun _ _ _ he => False.elim (Finset.notMem_empty _ he))
  change _ ≤ timeCost P bg h₀ ch.c ch.B (dimer e) (tilt P bg h₀ e) (tiltFloor P bg)
    Mp (fullLaw P e u) (fun H => policy P bg Mp (L H) e u)
  cases u with
  | none =>
    simp only [policy_binary]
    exact get.1
  | some j =>
    have hd := DepthBand.deep v
    have hw := replace_bound v m a s.toPrefixOK
    have t : P.label (key e) = e := by simp only [Trial.label,edge_key]
    have hyp := get.2.1 (key e) (dimer_mem.mp (le_refl (dimer e)))
    rw [t] at hyp
    simp only [full_target s.stop hd,policy_deep s.stop hd]
    exact hyp hd hw

lemma entry_nn (P : Trial A) (bg : Physical.Background) (h₀ : 0 < err)
    (Mp : ℕ) (B : ℝ) (e : Edge A.n) (u : Levels A.n) (p : PinLedger.Plan H) :
    0 ≤ entryCost P bg h₀ Mp B e u p :=
  mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (Real.rpow_pos_of_pos P.nn _).le (capFactor_pos _ _ _).le)) measureReal_nonneg

def pooled (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (u : Levels A.n) :=
  ∑ H : Full A.n, allGrades P ch Mp u H

lemma retain (s : Stop.Usable P ch C₀ C) (a : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (v : Hit P ch e u)
    (small : Real.exp (1/(ch.c^2 * Real.log P.N)) ≤ 2) :
    ENNReal.ofReal (1/4) ≤ pooled P ch Mp u := by
  obtain ⟨L,k,w⟩ := choose_book s a m v
  have hl := v.lower s.toPrefixOK small
  have b : 0 < normal P bg err e u := mul_pos (Real.rpow_pos_of_pos P.nn _) (P.G.ww e)
  have z : normal P bg err e u * (1/4) ≤
      ∑ H ∈ books P ch e, entryCost P bg h₀ Mp ch.B e u (L H) := by
    unfold normal;linarith only [hl,w]
  have f := ENNReal.ofReal_le_ofReal z
  rw [ENNReal.ofReal_mul b.le,ENNReal.ofReal_sum_of_nonneg
    (fun H _ => entry_nn P bg h₀ Mp ch.B e u (L H))] at f
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr b).ne' ENNReal.ofReal_ne_top).mp
  unfold pooled
  rw [Finset.mul_sum]
  refine f.trans ((Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (books P ch e)) (fun _ _ _ => bot_le)))
  intro H he
  obtain ⟨l,r⟩ := k H he
  exact entry_paid s a m v he r

end
end NewtonI.Singles

