import NewtonI.Single.Feedback

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}
open Particles Physical Physical.Trial Physical.Prefix
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s v Z Y : ℝ} {i j : Fin A.n}
open Binary Tube

lemma reset {D : Setup} {n : ℕ} {p : ℝ → Fin 2 → R3} {z : ℝ → Two}
    (h : Members D n z p 0 v E) (hv : 0 ≤ v)
    (hs : s ∈ Icc 0 v) (ht : t ∈ Icc 0 v) :
    Members D n z (fun u i => p u i - p s i) s t (2*E) := by
  have sub : uIcc s t ⊆ uIcc 0 v := by rw [uIcc_of_le hv]; exact uIcc_subset_Icc hs ht
  refine ⟨⟨hs.1,hs.2.trans h.finish.2⟩,⟨ht.1,ht.2.trans h.finish.2⟩,fun i => sub_self _,
    fun i => ((h.prim i).mono sub).sub continuousOn_const,?_,
    fun _ hu i => (h.dx _ (sub hu) i).mono sub,?_⟩
  · intro u hu i
    exact (norm_sub_le _ _).trans ((add_le_add (h.bound _ (sub hu) i)
      (h.bound _ (sub left_mem_uIcc) i)).trans_eq (two_mul E).symm)
  intro u hu i
  simp_rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact ((h.dv u (sub hu) i).mono sub).add_const _

lemma centre_estimate {x y x' y' : R3} (h : ‖x-x'‖ ≤ Y) (k : ‖y-y'‖ ≤ Y) :
    ‖(1/2:ℝ) • (x+y) - (1/2:ℝ) • (x'+y')‖ ≤ Y := by
  rw [←smul_sub,add_sub_add_comm,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  linarith [norm_add_le (x-x') (y-y')]

def beside (R S : Trial A) (e : Edge A.n) (s Y : ℝ) :=
  ∀ i ∈ ({e.l,e.r} : Set (Fin A.n)), ‖R.P.X i s-S.P.X i s‖ ≤ Y ∧ ‖R.P.V i s-S.P.V i s‖ ≤ Y

lemma cen_gap (h : beside R S e s Y) :
    (R.P.actual e.l e.r).cenGap (S.P.actual e.l e.r) s ≤ Y := by
  rw [Tube.History.cen_eq]
  have l := h _ (Or.inl rfl)
  have r := h _ (Or.inr rfl)
  exact max_le (centre_estimate l.1 r.1) (centre_estimate l.2 r.2)

lemma rel_gap (h : x R S e s = 0) (k : w R S e s = 0) :
    (R.P.actual e.l e.r).relGap (S.P.actual e.l e.r) s = 0 := by
  rw [Tube.History.rel_eq]
  change max ‖A.S⁻¹ • R.P.y e.l e.r s - A.S⁻¹ • S.P.y e.l e.r s‖
    ‖A.S⁻¹ • R.P.v e.l e.r s - A.S⁻¹ • S.P.v e.l e.r s‖ = 0
  rw [sub_eq_zero.mp h,sub_eq_zero.mp k,sub_self,sub_self,norm_zero,max_self]

lemma rel_lower :
    ‖x R S e t‖ ≤ A.S * (R.P.actual e.l e.r).relGap (S.P.actual e.l e.r) t := by
  rw [Tube.History.rel_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) A.D.hs.le)
  change ‖x R S e t‖ ≤ A.S * ‖A.S⁻¹ • R.P.y e.l e.r t - A.S⁻¹ • S.P.y e.l e.r t‖
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr A.D.hs.le),←mul_assoc,
    mul_inv_cancel₀ A.D.hs.ne',one_mul]
  exact le_rfl

end
end NewtonI.Slow

