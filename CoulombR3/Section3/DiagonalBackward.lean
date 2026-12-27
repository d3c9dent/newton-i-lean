import CoulombR3.Section3.DiagonalIntegral
open MeasureTheory Set SimpleGraph
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section2
noncomputable section
variable {V : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stopAt (H : Finset (Sym2 V)) (F : Finset (Sym2 V)) (old : Finset V)
    (K n : ℕ) (δ : ℝ) (D : Finset (Sym2 V)) :=
  let verts := old ∪ D.biUnion Sym2.toFinset
  let g := (H ∪ D).card + 1 + ((H ∪ D) ∩ F).card - verts.card
  n ≤ (D \ H).card ∨ rankThreshold K δ g ≤ -60

def expand (edges : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (A : Sym2 V → ℝ → E →L[ℝ] E) (gap : ℝ → ℝ → ℝ) (free X : ℝ → E) :
    ℕ → Finset (Sym2 V) → ℝ → E
  | 0, _, t => X t
  | d+1, D, t => if stop D then X t else free t +
    ∫ u in Icc 0 t, gap t u • ∑ e ∈ edges, A e u (expand edges stop A gap free X d (insert e D) u)

def charge (edges : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (k : Sym2 V → ℝ → ℝ≥0∞) (B Y : ℝ≥0∞) :
    ℕ → Finset (Sym2 V) → ℝ → ℝ≥0∞
  | 0, _, _ => Y
  | d+1, D, t => if stop D then Y else B +
    ∫⁻ u in Icc 0 t, ENNReal.ofReal (t-u) * ∑ e ∈ edges,
      k e u * charge edges stop k B Y d (insert e D) u

theorem stopped_transfer (edges : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (A : Sym2 V → ℝ → E →L[ℝ] E) (gap : ℝ → ℝ → ℝ) (free X : ℝ → E)
    (k : Sym2 V → ℝ → ℝ≥0∞) {B Y : ℝ≥0∞} {S : ℝ}
    (law : ∀ t ∈ Icc 0 S, X t = free t +
      ∫ u in Icc 0 t, gap t u • ∑ e ∈ edges, A e u (X u))
    (hg : ∀ t ∈ Icc 0 S, ∀ u ∈ Icc 0 t, |gap t u| ≤ t-u)
    (ha : ∀ e ∈ edges, ∀ u ∈ Icc 0 S, ‖A e u‖ₑ ≤ k e u)
    (hf : ∀ t ∈ Icc 0 S, ‖free t‖ₑ ≤ B)
    (hy : ∀ t ∈ Icc 0 S, ‖X t‖ₑ ≤ Y)
    (d : ℕ) (D : Finset (Sym2 V)) (t : ℝ) (ht : t ∈ Icc 0 S) :
    X t = expand edges stop A gap free X d D t ∧
    ‖X t‖ₑ ≤ charge edges stop k B Y d D t := by
  induction d generalizing D t with
  | zero => exact ⟨rfl,hy _ ht⟩
  | succ d ih =>
    rw [expand,charge]
    split
    · exact ⟨rfl,hy _ ht⟩
    have us (u) (hu : u ∈ Icc 0 t) : u ∈ Icc 0 S := ⟨hu.1,hu.2.trans ht.2⟩
    rw [law t ht]
    constructor
    · congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      exact congrArg (A e u) (ih (insert e D) u (us u hu)).1
    apply (eNorm_add_le ..).trans
    apply add_le_add (hf t ht)
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    apply setLIntegral_mono' measurableSet_Icc
    intro u hu
    apply (eNorm_smul_le ..).trans
    apply mul_le_mul'
    · simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hg t ht u hu)
    apply (eNorm_sum_le ..).trans
    apply Finset.sum_le_sum
    intro e he
    apply le_trans _ (mul_le_mul' (ha e he u (us u hu)) (ih (insert e D) u (us u hu)).2)
    simpa [ofReal_norm,ENNReal.ofReal_mul (norm_nonneg _)] using
      ENNReal.ofReal_le_ofReal ((A e u).le_opNorm (X u))

open Exterior Filter Topology
def bills (edges : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (k : Sym2 V → ℝ → ℝ≥0∞) (B Y : ℝ≥0∞) :
    ℕ → Finset (Sym2 V) → ℝ → ℝ≥0∞
  | 0, _, _ => 0
  | d+1, D, t => if stop D then Y else B +
    ∫⁻ u in Icc 0 t, ENNReal.ofReal (t-u) * ∑ e ∈ edges,
      k e u * bills edges stop k B Y d (insert e D) u


theorem charge_tail (edges : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (k : Sym2 V → ℝ → ℝ≥0∞) (B : ℝ≥0∞) {S Y L : ℝ}
    (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (hk : ∀ e ∈ edges, ∀ u ∈ Icc 0 S, k e u ≤ ENNReal.ofReal L)
    (d : ℕ) (D : Finset (Sym2 V)) (t : ℝ) (ht : t ∈ Icc 0 S) :
    charge edges stop k B (ENNReal.ofReal Y) d D t ≤
    bills edges stop k B (ENNReal.ofReal Y) d D t +
      tail (S * (edges.card : ℝ) * L) Y d t := by
  let A := S * (edges.card : ℝ) * L
  have hs := ht.1.trans ht.2
  have ha : 0 ≤ A := by unfold A; positivity
  induction d generalizing D t with
  | zero => simp [charge,bills,tail]
  | succ d ih =>
    rw [charge,bills]
    split
    · exact le_self_add
    rw [add_assoc,← tail_step ha hy ht.1 d]
    apply add_le_add le_rfl
    have meas : Measurable (fun u => ENNReal.ofReal A * tail A Y d u) := by
      unfold tail
      fun_prop
    rw [← lintegral_add_right _ meas]
    apply setLIntegral_mono' measurableSet_Icc
    intro u hu
    have us : u ∈ Icc 0 S := ⟨hu.1,hu.2.trans ht.2⟩
    have h (e) (he : e ∈ edges) := mul_le_mul' (le_refl (k e u)) (ih (insert e D) u us)
    have a := mul_le_mul' (le_refl (ENNReal.ofReal (t-u))) (Finset.sum_le_sum h)
    simp only [mul_add,Finset.sum_add_distrib] at a
    apply a.trans
    apply add_le_add le_rfl
    have rate : ENNReal.ofReal (t-u) * (∑ e ∈ edges, k e u) ≤ ENNReal.ofReal A := by
      apply le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (show t-u ≤ S by linarith [hu.1,ht.2]))
        (Finset.sum_le_sum (fun e he => hk e he u us)))
      simp only [Finset.sum_const,nsmul_eq_mul,A,ENNReal.ofReal_mul hs,
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc,le_refl]
    rw [← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul' rate le_rfl

theorem transfer_sup (edges : Finset (Sym2 V)) (stop : Finset (Sym2 V) → Prop)
    (A : Sym2 V → ℝ → E →L[ℝ] E) (gap : ℝ → ℝ → ℝ) (free X : ℝ → E)
    (k : Sym2 V → ℝ → ℝ≥0∞) {B : ℝ≥0∞} {S Y L : ℝ}
    (law : ∀ t ∈ Icc 0 S, X t = free t +
      ∫ u in Icc 0 t, gap t u • ∑ e ∈ edges, A e u (X u))
    (hg : ∀ t ∈ Icc 0 S, ∀ u ∈ Icc 0 t, |gap t u| ≤ t-u)
    (ha : ∀ e ∈ edges, ∀ u ∈ Icc 0 S, ‖A e u‖ₑ ≤ k e u)
    (hf : ∀ t ∈ Icc 0 S, ‖free t‖ₑ ≤ B)
    (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (hk : ∀ e ∈ edges, ∀ u ∈ Icc 0 S, k e u ≤ ENNReal.ofReal L)
    (bound : ∀ t ∈ Icc 0 S, ‖X t‖ₑ ≤ ENNReal.ofReal Y)
    (D : Finset (Sym2 V)) (t : ℝ) (ht : t ∈ Icc 0 S) :
    ‖X t‖ₑ ≤ ⨆ d, bills edges stop k B (ENNReal.ofReal Y) d D t := by
  let M := S * (edges.card : ℝ) * L
  have lim : Tendsto (fun d => tail M Y d t) atTop (𝓝 0) := by
    simpa [tail] using ENNReal.tendsto_ofReal
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (M*t)).const_mul Y)
  let U := ⨆ d, bills edges stop k B (ENNReal.ofReal Y) d D t
  have h : Tendsto (fun d => U + tail M Y d t) atTop (𝓝 U) := by
    simpa using lim.const_add U
  apply ge_of_tendsto h
  apply Eventually.of_forall
  intro d
  exact (stopped_transfer edges stop A gap free X k law hg ha hf bound d D t ht).2.trans
    ((charge_tail edges stop k B hy hl hk d D t ht).trans
      (add_le_add (le_iSup (fun j => bills edges stop k B (ENNReal.ofReal Y) j D t) d) le_rfl))
end
end CoulombR3.Section3.Diagonal
