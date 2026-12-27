import CoulombR3.Section3.DiagonalRepetition
import CoulombR3.Section3.DiagonalBags
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior

/-- Each exterior edge is charged by its geometric mean. Only the internal
edge uses the absolute mass allowance U. -/
def coin (r : Rules V) (w : Sym2 V → ℝ) (L U : ℝ) (e : Sym2 V) :=
  if e ∈ edges r.H then U else L * w e

def Envelope (r : Rules V) (J : Family V) (k : Kernel V) (s C L U : ℝ)
    (w : Sym2 V → ℝ) : Prop :=
  (∀ e, Measurable (k e)) ∧
  (∃ z : Sym2 V → ℝ, ∀ e ∈ J, edgeMoment k z s e ≤ ENNReal.ofReal C) ∧
  (∀ e ∈ J, (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (coin r w L U e))

def front (C U T : ℝ) (R : ℕ) := 2 * (max 1 T)^(R+1) * (1+2*Real.exp (4*C)*U)
def perEdge (C L : ℝ) := 2 * Real.exp (4*C) * L

variable {r : Rules V} {J D : Family V} {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
  {k : Kernel V} {s T C L U : ℝ} {w : Sym2 V → ℝ}

lemma coin_pos (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e) (r : Rules V) (e : Sym2 V) :
    0 ≤ coin r w L U e := by
  unfold coin
  split
  · exact hu
  exact mul_nonneg hl (hw e)

lemma envelope_raw (sub : D ⊆ J) (env : Envelope r J k s C L U w)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e)
    (hs : 0 ≤ s) (ht : s ≤ T) (R : ℕ) :
    fibreWeight D k s ≤ ENNReal.ofReal
      (2 * 2^D.card * (Real.exp (4*C))^D.card *
        ((∏ e ∈ D, coin r w L U e) * ((max 1 T)^R * walkLn R D.card T))) := by
  obtain ⟨mk,⟨z,hz⟩,hm⟩ := env
  have first (e) (h : e ∈ D) := hz e (sub h)
  have fin (e) (h : e ∈ D) := ne_of_lt ((first e h).trans_lt ENNReal.ofReal_lt_top)
  apply (repetition_bound D k mk s).trans
  apply (fixed_support D R (fun _ => True) (fun _ => True) k mk z hs ht fin).trans
  have nn := coin_pos hl hu hw r
  have cp : 0 ≤ ∏ e ∈ D, coin r w L U e := Finset.prod_nonneg (fun e _ => nn e)
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul cp,ENNReal.ofReal_mul (by positivity),
                 ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
                 ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  apply mul_le_mul'
  · apply mul_le_mul' le_rfl
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro e he
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (first e he)
    rw [ENNReal.toReal_ofReal hc] at le
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  apply mul_le_mul' _ le_rfl
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => nn e),← Finset.prod_coe_sort D]
  exact Finset.prod_le_prod fun e _ => hm e.val (sub e.2)

lemma coin_prod (r : Rules V) (D : Family V) (w : Sym2 V → ℝ) (L U : ℝ) :
    ∏ e ∈ D, coin r w L U e =
      U^(D ∩ edges r.H).card * (L^(outer r D).card * ∏ e ∈ outer r D, w e) := by
  rw [← Finset.prod_inter_mul_prod_sdiff D (edges r.H),← Finset.prod_const,← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl fun e h => ite_eq_left (Finset.mem_inter.mp h).2
  exact Finset.prod_congr rfl fun e h => ite_eq_right (Finset.mem_sdiff.mp h).2

lemma price_algebra {T C L U : ℝ} {R n i : ℕ} {v : ℝ}
    (ht : 0 ≤ T) (hl : 0 ≤ L) (hu : 0 ≤ U) (hv : 0 ≤ v) (hi : i ≤ 1) :
    2 * 2^(n+i) * (Real.exp (4*C))^(n+i) *
      (U^i * (L^n * v) * ((max 1 T)^(R+i) * walkLn (R+i) (n+i) T)) ≤
    front C U T R * perEdge C L ^ n * walkLn R n T * v := by
  have ln : walkLn (R+i) (n+i) T = walkLn R n T := by
    unfold walkLn
    rw [show walkJn (R+i) (n+i) = walkJn R n by unfold walkJn; omega]
  rw [ln]
  have h0 := walkLn_nonneg R n ht
  have hi' : (2*Real.exp (4*C)*U)^i ≤ 1+2*Real.exp (4*C)*U := by
    interval_cases i <;> simp; positivity
  have hg := pow_le_pow_right₀ (le_max_left 1 T) (Nat.add_le_add_left hi R)
  calc
    _ = 2 * (max 1 T)^(R+i) * (2*Real.exp (4*C)*U)^i * perEdge C L ^ n * walkLn R n T * v := by
      simp only [perEdge,mul_pow,pow_add]; ring
    _ ≤ _ := by
      unfold front
      have p := mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)) hi'
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right p (by unfold perEdge; positivity)) h0) hv

theorem fibre_cost (tr : Along r J P) (sub : D ⊆ J) (env : Envelope r J k s C L U w)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e)
    (hs : 0 ≤ s) (ht : s ≤ T) (R : ℕ) :
    fibreWeight D k s ≤ ENNReal.ofReal
      (front C U T R * perEdge C L ^ (outer r D).card * walkLn R (outer r D).card T *
        ∏ e ∈ outer r D, w e) := by
  have hi := (Finset.card_le_card (Finset.inter_subset_inter sub
    (Finset.Subset.refl (edges r.H)))).trans tr.oneInternal
  have eq : D.card = (outer r D).card + (D ∩ edges r.H).card :=
    (Finset.card_sdiff_add_card_inter D (edges r.H)).symm
  apply (envelope_raw sub env hc hl hu hw hs ht (R+(D ∩ edges r.H).card)).trans
  rw [coin_prod,eq]
  exact ENNReal.ofReal_le_ofReal (price_algebra (hs.trans ht) hl hu (Finset.prod_nonneg (fun e _ => hw e)) hi)

end
end CoulombR3.Section3.Diagonal
