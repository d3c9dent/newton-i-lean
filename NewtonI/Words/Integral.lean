import NewtonI.Words.Loss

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

variable {k f : Sym2 X → ℝ → ℝ≥0∞} {bills : Sym2 X → ℝ} {Z W : ℝ}

/-- The complete fixed-support integral estimate before the numerical
absorption of the bounded list and the aggregate power. A fixed step
multiplier is allowed in k. -/
theorem integral (F : Frame D H B) (P Q : Layer D H R k' m p)
    (hm : 0 < m) (hn : (support H).card ≤ 200*m)
    (hp : 1 ≤ p) (hs : 0 ≤ s) (ht : s ≤ T)
    (ha : 0 < a) (hl : 0 < L) (hu : 0 ≤ u) (hv : 0 < v)
    (bin : ℝ → Fin m) (hb : Measurable bin) (ho : MonotoneOn bin (Icc 0 s))
    (Reg : Set (Sym2 X)) (M b : ℕ) (C : ℝ) (hC : complexity R M k' ≤ C)
    (hk : ∀ e, Measurable (k e)) (Y : Centers (Sym2 X)) (hz : 1 ≤ Z)
    (hmom : ∀ e ∈ support D, moment k Y s e ≠ ⊤)
    (hf : ∀ e, Measurable (f e)) (hw : P.Bound Q s a L u v bin f)
    (hbn : ∀ e ∈ support D, 0 ≤ bills e)
    (hbb : ∀ e ∈ support D, ∀ t ∈ Icc 0 s,
      charged k Y s (ENNReal.ofReal Z) Reg e t ≤ ENNReal.ofReal (bills e)*f e t)
    (hc : ∏ e ∈ support D, bills e ≤ W) :
    value D H Reg B R M b k s ≤ ENNReal.ofReal (
      2*(max 1 T)^R * mixCost u v a L R k' * W *
        (4*v*a*L)^(support D).card * walkLn R (support D).card T * (Z⁻¹)^b *
          Real.sqrt (P.F hm C * Q.F hm C)) := by
  have he := fold D H Reg B R M b k hk Y s (ENNReal.ofReal Z)
    (ENNReal.one_le_ofReal.mpr hz) ENNReal.ofReal_ne_top hmom hm bin hb ho
  have hi := losses D H Reg B R M s bin hb hbn hbb
  have hj := keep_bound F P Q hm hn hp hs ht ha hl hu hv bin hb f hf hw Reg M C hC
  have hm' := hi.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hj)
  exact (he.trans (mul_le_mul' le_rfl hm')).trans_eq
    (pay_losses hz hm P Q _ ((Finset.prod_nonneg hbn).trans hc))

end
end NewtonI.Words
