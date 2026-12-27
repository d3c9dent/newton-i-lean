import NewtonI.Outside.Weighted

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 200000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

/-- go i e lists the endpoints allowed as inputs when expanding at i.
The branch weight is factored out of the time integral. -/
structure Network (V : Type) where
  measured : Set V
  go : V → Sym2 V → V → Prop
  back : Sym2 V → V → Prop
  pay : V → ℝ≥0∞

namespace Network
variable (A : Network V)

def next (i : V) (e : Sym2 V) := e.toFinset.filter (A.go i e)
def returning (e : Sym2 V) := e.toFinset.filter (A.back e)

def oneStep (k : Kernel V) (X : Signal V) (e : Sym2 V) (j : V) (t : ℝ) :=
  ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (k e u * X j u)

def advance (k : Kernel V) (X : Signal V) (i : V) (t : ℝ) :=
  A.pay i * ∑ e, ∑ j ∈ A.next i e, oneStep k X e j t

def iter (k : Kernel V) : ℕ → Signal V
  | 0 => fun _ _ => 0
  | m+1 => fun i => if i ∈ A.measured then fun _ => 1 else A.advance k (iter k m) i

def sol (k : Kernel V) (i : V) (t : ℝ) := ⨆ m, A.iter k m i t

def reflux (k : Kernel V) (X : Signal V) (s : ℝ) :=
  ∑ e, ∑ j ∈ A.returning e, ∫⁻ t in Icc (0:ℝ) s, k e t * X j t

omit [Fintype V] in
lemma next_two (r : Finset V) (h : r ⊆ e.toFinset) : r.card ≤ 2 := by
  apply (Finset.card_le_card h).trans
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hi : s(a,b).toFinset = {a,b} := by ext; simp [Sym2.mem_iff]
    rw [hi]
    exact (Finset.card_insert_le _ _).trans (by simp)

omit [Fintype V] in
lemma two {r : Finset V} (h : r ⊆ e.toFinset) {a : ℝ≥0∞} {f : V → ℝ≥0∞}
    (hf : ∀ i ∈ r, f i ≤ a) : ∑ i ∈ r, f i ≤ 2*a := by
  refine (Finset.sum_le_card_nsmul r f a hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast next_two r h) _

omit [Fintype V] in
lemma step_mono (k : Kernel V) (h : X ≤ Z) (e : Sym2 V) (j : V) (t : ℝ) :
    oneStep k X e j t ≤ oneStep k Z e j t :=
  lintegral_mono fun u => mul_le_mul_right (mul_le_mul_right (h j u) _) _

lemma inc (k : Kernel V) : Monotone (A.iter k) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d with
  | zero => exact bot_le
  | succ d ih =>
    intro i t
    simp only [iter]
    split
    · exact le_rfl
    exact mul_le_mul_right (Finset.sum_le_sum fun e _ =>
      Finset.sum_le_sum fun j _ => step_mono k ih e j t) _

omit [Fintype V] in
lemma step_meas (mk : ∀ e, Measurable (k e)) (mx : ∀ i, Measurable (X i)) (e : Sym2 V) (j : V) :
    Measurable (oneStep k X e j) := delay_meas _ ((mk _).mul (mx _))

lemma it_meas (mk : ∀ e, Measurable (k e)) (d : ℕ) (i : V) : Measurable (A.iter k d i) := by
  induction d generalizing i with
  | zero => exact measurable_const
  | succ d ih =>
    simp only [iter]
    split
    · exact measurable_const
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun e _ =>
      Finset.measurable_fun_sum _ fun j _ => step_meas mk ih e j)

lemma sol_meas (mk : ∀ e, Measurable (k e)) (i : V) : Measurable (A.sol k i) :=
  Measurable.iSup (fun n => A.it_meas mk n i)

lemma inside (k : Kernel V) (hi : i ∈ A.measured) (t : ℝ) : A.sol k i t = 1 := by
  apply le_antisymm
  · apply iSup_le
    rintro (_|d) <;> simp [iter,hi]
  exact le_iSup_of_le 1 (by simp [iter,hi])

end Network

end
end NewtonI.Outside
