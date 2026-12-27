import NewtonI.Bulk.Windows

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

open Bulk
variable {B T : Finset (Fin A.n)}

def omitSet (i : Fin A.n) (B : Finset (Fin A.n)) :=
  i ∉ B ∧ B.card < 2*R.q.K ∧ ∀ j, i ≠ j → R.F < R.w i j → j ∈ B
def excluded {n : ℕ} (i : Fin n) (B : Finset (Fin n)) := insert i B
def live {n : ℕ} (i : Fin n) (B : Finset (Fin n)) := Finset.univ \ excluded i B
def reject (i : Fin A.n) (B : Finset (Fin A.n)) (u t r : ℝ) :=
  (excluded i B ∪ R.heavySet i) ∪ R.hits i r (Icc u t)
def nearSet (i : Fin A.n) (B : Finset (Fin A.n)) (u t r : ℝ) :=
  live i B ∩ R.reject i B u t r
def farSet (i : Fin A.n) (B : Finset (Fin A.n)) (u t r : ℝ) :=
  Finset.univ \ R.reject i B u t r

lemma live_mem (h : j ∈ live i B) : i ≠ j ∧ j ∉ B := by
  simpa [live,excluded,ne_comm] using h
lemma live_small (h : R.omitSet i B) (hj : j ∈ live i B) : R.w i j ≤ R.F := by
  obtain ⟨hne,hj'⟩ := live_mem hj
  exact le_of_not_gt fun hw => hj' (h.2.2 _ hne hw)
lemma live_skip (i : Fin A.n) (B : Finset (Fin A.n)) : i ∉ live i B :=
  fun h => (live_mem h).1 rfl
lemma split_live (i : Fin A.n) (B : Finset (Fin A.n)) (u t r : ℝ) :
    live i B \ R.reject i B u t r = R.farSet i B u t r := by
  ext j
  simp only [live,reject,farSet,Finset.mem_sdiff,Finset.mem_union]
  tauto

lemma far_mem (h : R.omitSet i B) (hj : j ∈ R.farSet i B u t r) :
    R.offHeavy i j ∧ j ∉ R.hits i r (Icc u t) := by
  rw [← R.split_live] at hj
  obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp hj
  exact ⟨⟨(live_mem hl).1,R.live_small h hl,fun he =>
    hn (Finset.mem_union_left _ (Finset.mem_union_right _ he))⟩,
    fun he => hn (Finset.mem_union_right _ he)⟩

lemma span_large (a : R.Control G) (h : R.start ≤ r) :
    (1 + 2*R.q.K + pathCost R.q.K G) * R.logN * R.N^(R.q.β/2) ≤ span A.n r :=
  over_log A.D.B.hL0 a.size (R.scale ▸ A.b1) R.one h (expense_major _ A.D.B.hL0 _).1

lemma span_low (a : R.Control G) (h : R.start ≤ r) :
    R.logN * R.N^(R.q.β/2) ≤ span A.n r := by
  have h₁ := over_log A.D.B.hL0 a.size (R.scale ▸ A.b1) R.one h
    (expense_major _ A.D.B.hL0 _).2.2.2
  rwa [one_mul] at h₁
lemma span_one (a : R.Control G) (h : R.start ≤ r) : 1 ≤ span A.n r :=
  (one_le_mul_of_one_le_of_one_le (R.log_one a)
    (Real.one_le_rpow R.one (half_pos R.q.bp).le)).trans (R.span_low a h)

lemma reject_count (x : R.Slice G C D i u t r) (h : R.omitSet i B) :
    ((R.reject i B u t r).card:ℝ) ≤ (C+1)*span A.n r ^ 2 := by
  have he : ((excluded i B).card:ℝ) ≤ 1+2*R.q.K := by
    rw [excluded,Finset.card_insert_of_notMem h.1,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add le_rfl (by exact_mod_cast h.2.1.le)
  have hb := R.heavy_count (R.arm_rows x.ctrl) i
  have hl := R.span_large x.ctrl x.listed.1
  have hx : 1 ≤ R.logN*R.N^(R.q.β/2) := one_le_mul_of_one_le_of_one_le (R.log_one x.ctrl)
    (Real.one_le_rpow R.one (half_pos R.q.bp).le)
  have hh : ((excluded i B).card:ℝ)+((R.heavySet i).card:ℝ) ≤ span A.n r ^ 2 := by
    apply le_trans _ (le_self_pow₀ (R.span_one x.ctrl x.listed.1) (by decide : (2:ℕ) ≠ 0))
    have hk : 0 ≤ 1+2*(R.q.K:ℝ) := by positivity
    linarith only [he,hb,hl,le_mul_of_one_le_right hk hx]
  unfold reject
  have hc := x.count
  rw [add_mul,one_mul,add_comm (C*_)]
  apply le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _))
  rw [Nat.cast_add]
  apply add_le_add
  · apply le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _))
    rw [Nat.cast_add]
    exact hh
  · rw [span_sq _ R.step_pos.le]
    exact hc.trans_eq (by unfold N Local.Edges.N step; change C*(A.n:ℝ)*r^2*probeH A.n = _; ring)


end
end NewtonI.Physical.Trial
