import NewtonI.Probe.Proposition
import NewtonI.Net.Components

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

abbrev w (i j : Fin A.n) : ℝ := Mask.weight R.G.w i j
abbrev logN (_ : Trial A) := probeLog A.n
abbrev step (_ : Trial A) := probeH A.n
abbrev rho := varrho A.n R.q.γ

include R in
lemma thre : 3 ≤ A.n := by exact_mod_cast R.ready.sample
include R in
lemma two : 2 ≤ A.n := le_trans (by decide : 2 ≤ 3) R.thre
lemma log_pos : 0 < R.logN := probeLog_pos R.two
lemma step_pos : 0 < R.step := probeH_pos R.two
lemma wp (hij : i ≠ j) : 0 < R.w i j := by rw [w,Mask.value _ hij]; exact R.G.ww _
lemma wn (i j : Fin A.n) : 0 ≤ R.w i j := by
  by_cases hij : i = j
  · subst j; simp [w,Mask.weight]
  · exact (R.wp hij).le
lemma ws (i j : Fin A.n) : R.w i j = R.w j i := Mask.symmetric _ _ _

def kmax := (exists_offDiag_maximizer R.two R.w).choose
abbrev topW (j : Fin A.n) := R.w j (R.kmax j)
lemma k_ne (j : Fin A.n) : R.kmax j ≠ j :=
  (exists_offDiag_maximizer R.two R.w).choose_spec.1 j
lemma Wp (j : Fin A.n) : 0 < R.topW j := R.wp (R.k_ne j).symm
lemma max_le (hij : i ≠ j) : R.w i j ≤ R.topW i :=
  (exists_offDiag_maximizer R.two R.w).choose_spec.2 i j hij.symm

abbrev arms (C : ℝ) := ∀ i, armSum R.w i ⌊R.logN⌋₊ ≤ R.N^C
def paths (i : Fin A.n) :=
  Finset.univ.filter fun j => j ≠ i ∧ R.F < R.topW j ∧ R.kmax j ≠ i
def rowCost (C : ℝ) := Real.exp (2*C)
def pathCost (K : ℕ) (C : ℝ) := (K:ℝ)*rowCost C
lemma rowCost_pos (C : ℝ) : 0 < rowCost C := Real.exp_pos _
lemma pathCost_nn (K : ℕ) (C : ℝ) : 0 ≤ pathCost K C :=
  mul_nonneg (Nat.cast_nonneg _) (rowCost_pos _).le
lemma floor_one (hl : 2 ≤ R.logN) : 1 ≤ ⌊R.logN⌋₊ :=
  Nat.le_floor (by push_cast; linarith)

structure Rows (C : ℝ) : Prop where
  first : ∀ i, ∑ j ∈ Finset.univ.erase i, min 1 (R.w i j) ≤ rowCost C * R.logN
  second : ∀ i, ∑ j ∈ R.paths i, min 1 (R.w i j * R.topW j) ≤ pathCost R.q.K C * R.logN

theorem rows (hl : 2 ≤ R.logN) (hc : 0 ≤ C) (ha : R.arms C)
    (ht : R.trees R.q.β) : R.Rows C := by
  have hb := floor_log_mul_rpow_bound R.two hl C hc
  have nn : 0 ≤ R.N^C := (Real.rpow_pos_of_pos R.nn C).le
  constructor
  · intro i
    exact (rowSum_le_of_armSum R.w (fun i j _ => R.wn i j) i _ (R.floor_one hl)
      _ nn (ha i)).trans hb
  · intro i
    apply (rowTwoEdgeSum_le_of_armSum (R.strong R.q.β) R.w (fun i j _ => R.wn i j)
      R.F (fun _ _ => Iff.rfl) i R.q.K (R.block_size ht R.q.bp) R.kmax R.k_ne
      (fun _ _ h => R.max_le h.symm) _ (R.floor_one hl) _ nn (ha i)).trans
    rw [pathCost,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

lemma clipped_sum (h : R.Rows C) {T : Finset (Fin A.n)} (hi : i ∉ T) :
    ∑ j ∈ T, min 1 (R.w i j) ≤ rowCost C * R.logN := by
  apply le_trans _ (h.first i)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun j hj => Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hj),Finset.mem_univ _⟩
  · exact fun j _ _ => le_min zero_le_one (R.wn i j)


end
end NewtonI.Physical.Trial
