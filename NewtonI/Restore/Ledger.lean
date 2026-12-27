import NewtonI.Restore.Rows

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


open Prefix
variable {e : Edge A.n} {L G C E : ℝ}

lemma light {u : ℝ} (p : P.Stopped) (q : Q.Stopped)
    (h : i ≠ j) (ht : t ∈ P.commonSet Q)
    (l : P.w i j ≤ P.N^u) (m : Q.w i j ≤ Q.N^u) :
    ‖impact P Q i j t‖ ≤ 2*charge P.N A.b (P.N^u) := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (P.P.one_push (P.mask p) h (P.common_left Q ht) (Real.rpow_nonneg P.nn.le _) l)
    (Q.P.one_push (Q.mask q) h (P.common_right Q ht) (Real.rpow_nonneg Q.nn.le _) m))

lemma prim (P : Trial A) (i j : Fin A.n) (ht : t ∈ P.P.J) :
    P.P.prim i j t = dev P i t - P.P.push i j t := by
  unfold Prefix.prim Prefix.U dev push
  rw [intervalIntegral.integral_add ((P.P.cforce i j).mono (P.sub_I ht)).intervalIntegrable
    ((P.P.cE i).mono (P.sub_I ht)).intervalIntegrable]
  abel

lemma balance (ht : t ∈ P.commonSet Q) :
    Slow.residual P Q e t =
      (delta P Q e.l t - impact P Q e.l e.r t) -
      (delta P Q e.r t - impact P Q e.r e.l t) := by
  simp only [Slow.residual,Prefix.g,prim P _ _ (P.common_left Q ht),
    prim Q _ _ (P.common_right Q ht),delta,impact]
  abel

lemma flip (P Q : Trial A) (i j : Fin A.n) (t : ℝ) :
    impact P Q j i t = -impact P Q i j t := by
  have g (R : Trial A) : R.P.push j i t = -R.P.push i j t := by
    simp_rw [push,force,pairForce_antisymmetric (R.P.z _) i j,intervalIntegral.integral_neg]
  rw [impact,g P,g Q,impact,neg_sub_neg,neg_sub]

def Partial (P Q : Trial A) (i j : Fin A.n) (r : ℝ) :=
  ∀ t ∈ P.commonSet Q, ‖delta P Q i t - impact P Q i j t‖ ≤ r

lemma partial_osc (a : Partial P Q e.l e.r r) (b : Partial P Q e.r e.l r)
    (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    ‖Slow.err P Q e s t‖ ≤ 4*r := by
  have h (u) (hu : u ∈ P.commonSet Q) : ‖Slow.residual P Q e u‖ ≤ r+r := by
    rw [balance hu]
    exact (norm_sub_le _ _).trans (add_le_add (a _ hu) (b _ hu))
  rw [show 4*r = (r+r)+(r+r) by ring]
  exact (norm_sub_le _ _).trans (add_le_add (h _ ht) (h _ hs))

lemma omit_one (h : P.BulkBounds G C) (o : P.omitSet i (row P Q i))
    (ht : t ∈ P.commonSet Q) (ha : allowance A.n P.q.γ P.q.C₁ A.T ≤ L) :
    ‖P.remainder i (row P Q i) t‖ ≤ L/2 :=
  (h.remainder _ _ o _ (P.common_left Q ht)).trans
    (div_le_div_of_nonneg_right ((allowance_mono P.P.sample P.q.cost.le _
      (P.P.full (P.common_left Q ht)).2).trans ha) (by norm_num))

lemma omit_both (h : P.BulkBounds G C) (h' : Q.BulkBounds G C)
    (p : P.Stopped) (q : Q.Stopped) (w : P.q = Q.q)
    (ha : allowance A.n P.q.γ P.q.C₁ A.T ≤ L) (i : Fin A.n) (ht : t ∈ P.commonSet Q) :
    ‖delta P Q i t - ∑ j ∈ row P Q i, impact P Q i j t‖ ≤ L := by
  obtain ⟨a,b⟩ := admissible p q w i
  rw [deviation ht,add_sub_cancel_right]
  apply (norm_sub_le _ _).trans
  have k := h'.remainder _ _ b _ (P.common_right Q ht)
  have r := allowance_mono Q.P.sample Q.q.cost.le Q.q.γ (Q.P.full (P.common_right Q ht)).2
  rw [← w] at k r
  linarith only [k,r,ha,omit_one h a ht ha]

end
end NewtonI.Restore
