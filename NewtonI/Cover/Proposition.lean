import NewtonI.Cover.Common
import NewtonI.Tube.Members

/-! l:binarytube, with p fixed independently of n and b. We use the
maximum norm of the four vector errors. The last two fields transfer
histories to the cell representative, including their initial offset. -/
open Set MeasureTheory Function
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI
open Tube Binary Particles Cover
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 8192

namespace Cover.Family
variable (A : Family) {x : Two} {s t e f d : ℝ}
    {z w : ℝ → Two} {p q : ℝ → Fin 2 → R3}

theorem tube (hx : x ∈ A.valid) (h : Members A.D A.n z p s t e)
    (h₀ : (physical A.S z p).gap (A.arc x) s + e/A.S ≤ A.δ) :
    ∀ u ∈ uIcc s t, (physical A.S z p).gap (A.arc x) u ≤
      A.b^A.p*((physical A.S z p).gap (A.arc x) s + e/A.S) :=
  (A.model x hx).stability (h.solves A.scale) h₀

theorem pair (hx : x ∈ A.valid) (h : Members A.D A.n z p s t e)
    (h' : Members A.D A.n w q s t f)
    (hu : ∀ u ∈ uIcc s t, (physical A.S z p).gap (A.arc x) u ≤ thickness A.b A.p 3)
    (hv : ∀ u ∈ uIcc s t, (physical A.S w q).gap (A.arc x) u ≤ thickness A.b A.p 3)
    (hd : ∀ u ∈ uIcc s t, ‖meanX (z u)-meanX (w u)‖ ≤ d) :
    ∀ u ∈ uIcc s t, A.S * (physical A.S z p).relGap (physical A.S w q) u ≤
      A.b^A.p*(A.S * (physical A.S z p).relGap (physical A.S w q) s+max e f+A.S*d) :=
  (A.model x hx).difference (h.solves A.scale) (h'.solves A.scale) hu hv hd

structure Certificate (A : Family) : Prop where
  exponent : 100 ≤ A.p
  count : (A.occupied.card : ℝ) ≤ prefactor A.M * A.b^(60*A.p+6)
  partition : (⋃ i ∈ A.occupied, A.cell i) = A.valid
  separate : ∀ ⦃i j⦄, i ≠ j → Disjoint (A.cell i) (A.cell j)
  borel : ∀ i, MeasurableSet (A.cell i)
  selected : Measurable (fun x => A.representative (A.key x))
  realizes : ∀ ⦃i⦄, i ∈ A.occupied → A.representative i ∈ A.cell i
  weight : Measurable (fun z : A.I × Two => A.Ω z.2 z.1)
  factors : ∀ B, Measurable (fun z : Two × ℝ × ℝ => A.amp B z.1 z.2.1 z.2.2)
  comparable : ∀ ⦃i x y⦄, x ∈ A.cell i → y ∈ A.cell i →
    ∀ u ∈ A.I, A.Ω x u ≤ 4*A.Ω y u ∧ A.Ω y u ≤ 4*A.Ω x u
  single : ∀ ⦃x U s t e⦄, x ∈ A.valid → Solves A.D U s t e →
    U.gap (A.arc x) s + e/A.S ≤ A.δ →
    ∀ u ∈ uIcc s t, U.gap (A.arc x) u ≤ A.b^A.p*(U.gap (A.arc x) s + e/A.S)
  relative : ∀ ⦃x U V s t e f d⦄, x ∈ A.valid → Solves A.D U s t e → Solves A.D V s t f →
    (∀ u ∈ uIcc s t, U.gap (A.arc x) u ≤ thickness A.b A.p 3) →
    (∀ u ∈ uIcc s t, V.gap (A.arc x) u ≤ thickness A.b A.p 3) →
    (∀ u ∈ uIcc s t, ‖U.c u - V.c u‖ ≤ d) →
    ∀ u ∈ uIcc s t, A.S*U.relGap V u ≤ A.b^A.p*(A.S*U.relGap V s+max e f+A.S*d)
  transfer : ∀ ⦃i x U t e⦄, i ∈ A.occupied → x ∈ A.cell i → Solves A.D U 0 t e →
    U.gap (A.arc x) 0 ≤ A.δ → e/A.S ≤ A.δ/4 →
    ∀ u ∈ uIcc 0 t, U.gap (A.arc (A.representative i)) u ≤
      A.b^A.p*(U.gap (A.arc (A.representative i)) 0+e/A.S) ∧
      U.gap (A.arc (A.representative i)) u ≤ thickness A.b A.p 3
  paired : ∀ ⦃i x y U V t e f d⦄, i ∈ A.occupied → x ∈ A.cell i → y ∈ A.cell i →
    Solves A.D U 0 t e → Solves A.D V 0 t f →
    U.gap (A.arc x) 0 ≤ A.δ → V.gap (A.arc y) 0 ≤ A.δ →
    e/A.S ≤ A.δ/4 → f/A.S ≤ A.δ/4 → (∀ u ∈ uIcc 0 t, ‖U.c u - V.c u‖ ≤ d) →
    ∀ u ∈ uIcc 0 t, A.S*U.relGap V u ≤ A.b^A.p*(A.S*U.relGap V 0+max e f+A.S*d)

theorem certificate : A.Certificate := by
  refine ⟨A.hundred,A.occupied_count,A.covers,fun _ _ => A.disjoint,A.cell_meas,A.rep_meas,
    fun _ => A.rep_mem,A.omega_meas,A.amp_meas,?_,?_,?_,?_,?_⟩
  · intro i x y hx hy
    exact A.cell_profile hx.1 hy.1 (Eq.trans hx.2 (Eq.symm hy.2))
  · intro x U s t e hx h h₀
    exact (A.model x hx).stability h h₀
  · intro x U V s t e f d hx h h' hu hv hd
    exact (A.model x hx).difference h h' hu hv hd
  · intro i x U t e hi hx h h₀ hp
    exact A.common hx (A.rep_mem hi) h h₀ hp
  · intro i x y U V t e f d hi hx hy h h' h₀ h₁ hp hp' hd
    exact A.common_pair hi hx hy h h' h₀ h₁ hp hp' hd

end Cover.Family

namespace VP.Picard.Initial
variable (I : Initial) {T b : ℝ} {n : ℕ} (ht : 0 < T) (hT : T ≤ I.T₀)
    (hn : 0 < n) (hb : 2 ≤ b) (hs : Pair.scale n * b < 1)

def family : Family where
  D := I.comparison ht hT hn (by linarith : 0 < b)
  n := n
  b := b
  H := I.H
  R := (I.positiveData ht hT).solution.C
  M := I.supportBound
  large := hb
  mass := le_add_of_nonneg_right (abs_nonneg _)
  small := hs
  scale := rfl
  cut := rfl
  field := I.curvature ht hT
  short := hT.trans_lt I.T_small
  quadratic := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hT 2) I.H_pos.le).trans
    I.quadratic_time

theorem lemma_binarytube :
    let A := I.family ht hT hn hb hs
    A.Certificate ∧ ∀ z ∈ I.binaryGood ht hT hn (by linarith : 0 < b),
      ∀ i j, i ≠ j → binary b z i j → select i j z ∈ A.valid := by
  intro A
  refine ⟨A.certificate,?_⟩
  intro z hz i j hij h
  have he : (z i).1 ≠ (z j).1 := norm_sub_pos_iff.mp (hz.1.1 i j hij)
  exact ⟨A.D.input_of_sample hn rfl hs h he (I.supportBound_le (hz.1.2 i).ne')
    (I.supportBound_le (hz.1.2 j).ne'),hz.2 i j hij⟩

end VP.Picard.Initial
end
end NewtonI
