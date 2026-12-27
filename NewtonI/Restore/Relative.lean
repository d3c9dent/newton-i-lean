import NewtonI.Restore.RowBound
import NewtonI.Coordinates.Compare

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


open Timing
variable {e : Edge A.n} {C : ℝ}
def X (P Q : Trial A) (i : Fin A.n) (t : ℝ) := P.P.X i t - Q.P.X i t
def V (P Q : Trial A) (i : Fin A.n) (t : ℝ) := P.P.V i t - Q.P.V i t
def rel (P Q : Trial A) (i j : Fin A.n) (t : ℝ) :=
  ‖X P Q i t - X P Q j t‖+‖V P Q i t - V P Q j t‖
def Held (P Q : Trial A) (U : Set (Fin A.n)) (Y : ℝ) :=
  ∀ i ∈ U, ∀ t ∈ P.commonSet Q, phase P Q i t ≤ Y

lemma sw (P Q : Trial A) (i j : Fin A.n) (t : ℝ) : rel P Q j i t = rel P Q i j t := by
  rw [rel,rel,norm_sub_rev (X P Q j t),norm_sub_rev (V P Q j t)]
lemma located (P : Trial A) (h : i ≠ j) :
    let e := P.label s(i,j)
    e.l = i ∧ e.r = j ∨ e.l = j ∧ e.r = i := by
  rw [Trial.label,Timing.edge_pair _ h]
  exact Edge.orientation h

lemma coords (P Q : Trial A) (e : Edge A.n) (t : ℝ) :
    Slow.x P Q e t = X P Q e.l t-X P Q e.r t ∧
    Slow.w P Q e t = V P Q e.l t-V P Q e.r t := by
  exact ⟨sub_sub_sub_comm _ _ _ _,sub_sub_sub_comm _ _ _ _⟩
lemma as_phase (P Q : Trial A) (e : Edge A.n) (t : ℝ) :
    Slow.phase P Q e t = rel P Q e.l e.r t := by
  rw [Slow.phase,(coords P Q e t).1,(coords P Q e t).2]; rfl
lemma read_rel (P Q : Trial A) (h : i ≠ j) (t : ℝ) :
    Slow.phase P Q (P.label s(i,j)) t = rel P Q i j t := by
  rw [as_phase]
  rcases located P h with a|a
  · rw [a.1,a.2]
  rw [a.1,a.2,sw]
lemma read_X (P Q : Trial A) (h : i ≠ j) (t : ℝ) :
    ‖Slow.x P Q (P.label s(i,j)) t‖ = ‖X P Q i t-X P Q j t‖ := by
  rw [(coords ..).1]
  rcases located P h with a|a
  · rw [a.1,a.2]
  rw [a.1,a.2,norm_sub_rev]

lemma rel_zero (h : Slow.phase P Q e s = 0) :
    Slow.x P Q e s = 0 ∧ Slow.w P Q e s = 0 := by
  unfold Slow.phase at h
  exact ⟨norm_le_zero_iff.mp (by linarith [norm_nonneg (Slow.w P Q e s)]),
    norm_le_zero_iff.mp (by linarith [norm_nonneg (Slow.x P Q e s)])⟩
lemma x_move (P Q : Trial A) (e : Edge A.n) (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    Slow.x P Q e t - Slow.x P Q e s = ∫ v in s..t, Slow.w P Q e v := by
  have sub := uIcc_subset_Icc hs ht
  exact (Linear.segment_ftc (fun _ hw => (Slow.dx P Q e (sub hw)).hasDerivWithinAt)
    ((Slow.cw P Q e).mono sub)).symm

lemma displacement (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q)
    (hx : Slow.x P Q e s = 0)
    (hw : ∀ u ∈ uIcc s t, ‖Slow.w P Q e u‖ ≤ C) : ‖Slow.x P Q e t‖ ≤ C*|t-s| := by
  have h := x_move P Q e hs ht
  rw [hx,sub_zero] at h
  rw [h]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ hu => hw _ (uIoc_subset_uIcc hu))

lemma x_test (ht : t ∈ P.commonSet Q) (h : phase P Q i t ≤ Y) : ‖X P Q i t‖ ≤ Y :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans h
lemma v_test (h : phase P Q i t ≤ Y) : ‖V P Q i t‖ ≤ Y :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans h

def Bounded (P Q : Trial A) (e : Edge A.n) (Y : ℝ) :=
  ∀ u ∈ P.commonSet Q, phase P Q e.l u ≤ Y ∧ phase P Q e.r u ≤ Y
lemma Bounded.nn (h : Bounded P Q e Y) : 0 ≤ Y :=
  (norm_nonneg _).trans (v_test (h _ ⟨le_rfl,P.common_zero Q⟩).1)
lemma Bounded.w (h : Bounded P Q e Y) (ht : t ∈ P.commonSet Q) :
    ‖Slow.w P Q e t‖ ≤ 2*Y := by
  rw [(coords ..).2,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (v_test (h _ ht).1) (v_test (h _ ht).2))
lemma Bounded.pull (h : Bounded P Q e Y) (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q)
    (hx : Slow.x P Q e s = 0) : ‖Slow.x P Q e t‖ ≤ 2*Y*|t-s| :=
  displacement hs ht hx (fun _ h' => h.w (uIcc_subset_Icc hs ht h'))

end
end NewtonI.Restore
