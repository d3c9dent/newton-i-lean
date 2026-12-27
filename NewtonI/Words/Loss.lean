import NewtonI.Words.KeepBound

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

variable {X : Type} [Fintype X] {G' : SimpleGraph X}
  {D H : G'.Subgraph} {Reg B : Set (Sym2 X)} {m R M b k' : ℕ}
  {p a L T s d u v C : ℝ}

variable {k f : Sym2 X → ℝ → ℝ≥0∞} {bills : Sym2 X → ℝ}

lemma losses (D H : G'.Subgraph) (Reg B : Set (Sym2 X)) (R M : ℕ)
    (s : ℝ) (bin : ℝ → Fin m) (hb : Measurable bin) (hn : ∀ e ∈ support D, 0 ≤ bills e)
    (he : ∀ e ∈ support D, ∀ t ∈ Icc 0 s, k e t ≤ ENNReal.ofReal (bills e) * f e t) :
    keptValue D H Reg B R M k s bin ≤
      ENNReal.ofReal (∏ e ∈ support D, bills e) * keptValue D H Reg B R M f s bin := by
  unfold keptValue
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : MeasurableSet {t : support D → ℝ | ∀ e, t e ∈ Icc 0 s} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e => measurableSet_Icc.preimage (measurable_pi_apply e)
  refine setLIntegral_mono' (hm.inter (measurable_pattern (Realized D H Reg B R M) hb)) ?_
  intro t ht
  have h₁ := Finset.prod_le_prod (s:=Finset.univ)
    (fun (e : support D) _ => he e.val e.2 (t e) (ht.1 e))
  rw [Finset.prod_mul_distrib,Finset.prod_coe_sort (support D) (fun e => ENNReal.ofReal (bills e)),
    ← ENNReal.ofReal_prod_of_nonneg hn] at h₁
  rw [← mul_assoc]
  exact mul_le_mul' h₁ le_rfl

lemma pay_losses {Z W : ℝ} (hz : 1 ≤ Z) (hm : 0 < m) (P Q : Layer D H R k' m p)
    (n : ℕ) (hW : 0 ≤ W) :
    2*(2:ℝ≥0∞)^n * (ENNReal.ofReal Z)⁻¹ ^ b * (ENNReal.ofReal W *
      ENNReal.ofReal ((max 1 T)^R * walkLn R n T * mixCost u v a L R k' *
        (2*v*a*L)^n * Real.sqrt (P.F hm C * Q.F hm C))) =
    ENNReal.ofReal (2*(max 1 T)^R*mixCost u v a L R k' * W *
      (4*v*a*L)^n * walkLn R n T * (Z⁻¹)^b * Real.sqrt (P.F hm C * Q.F hm C)) := by
  have hx := zero_le_one.trans hz
  have he : (4*v*a*L)^n = 2^n*(2*v*a*L)^n := by rw [← mul_pow]; ring
  rw [he]
  rw [← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans_le hz),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul hW,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end
end NewtonI.Words
