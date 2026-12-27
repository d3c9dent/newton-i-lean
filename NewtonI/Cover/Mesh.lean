import NewtonI.Tube.Stability

/-! A product grid in the original six centre and six relative
coordinates, before splitting by orbit type. -/
open Set Function MeasureTheory
open CoulombR3.Section1
namespace NewtonI.Cover
open Tube Binary
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 8192

abbrev Triple := Fin 3 → ℕ
abbrev Six := Triple × Triple

def index (R h x : ℝ) := ⌊(x+R)*8/h⌋₊
def label (R h : ℝ) (z : R3) : Triple := fun i => index R h (z i)
def labels (R h : ℝ) (z : PhasePoint) : Six := (label R h z.1,label R h z.2)
def size (R h : ℝ) := ⌊R*16/h⌋₊+1
def triples (R h : ℝ) : Finset Triple :=
  Fintype.piFinset (fun _ => Finset.range (size R h))
def boxes (R h : ℝ) : Finset Six := triples R h ×ˢ triples R h

variable {R h x y : ℝ} {X Y : R3} {u v : PhasePoint}

lemma measurable_label (R h : ℝ) : Measurable (label R h) := by
  apply Measurable.of_eval
  intro i
  have hi : Continuous (fun x : R3 => x i) := PiLp.continuous_apply _ _ _
  exact (((hi.measurable.add_const R).mul_const (8:ℝ)).div_const h).nat_floor
lemma measurable_labels (R h : ℝ) : Measurable (labels R h) :=
  ((measurable_label R h).comp measurable_fst).prodMk ((measurable_label R h).comp measurable_snd)

lemma label_mem (hh : 0 < h) (hx : ‖X‖ ≤ R) : label R h X ∈ triples R h := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  have h₁ : |X i| ≤ R := (PiLp.norm_apply_le X i).trans hx
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp h₁).2]) hh.le)

lemma labels_mem (hh : 0 < h) (hx : ‖u‖ ≤ R) : labels R h u ∈ boxes R h :=
  Finset.mem_product.mpr ⟨label_mem hh ((norm_fst_le u).trans hx),label_mem hh ((norm_snd_le u).trans hx)⟩

lemma index_gap (hh : 0 < h) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (he : index R h x = index R h y) : |x-y| ≤ h/8 := by
  have h₁ : 0 ≤ (x+R)*8/h := div_nonneg (by linarith [(abs_le.mp hx).1]) hh.le
  have h₂ : 0 ≤ (y+R)*8/h := div_nonneg (by linarith [(abs_le.mp hy).1]) hh.le
  have h₃ := Nat.lt_floor_add_one ((x+R)*8/h)
  have h₄ := Nat.lt_floor_add_one ((y+R)*8/h)
  unfold index at he
  rw [he] at h₃
  rw [← he] at h₄
  have h₅ : ((x+R)*8-(y+R)*8)/h ≤ 1 := by
    rw [sub_div]; linarith [Nat.floor_le h₂]
  have h₆ : ((y+R)*8-(x+R)*8)/h ≤ 1 := by
    rw [sub_div]; linarith [Nat.floor_le h₁]
  exact abs_le.mpr ⟨by linarith [(div_le_iff₀ hh).mp h₆],by linarith [(div_le_iff₀ hh).mp h₅]⟩

lemma label_gap (hh : 0 < h) (hx : ‖X‖ ≤ R) (hy : ‖Y‖ ≤ R)
    (he : label R h X = label R h Y) : ‖X-Y‖ ≤ h/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  have hu (i : Fin 3) : ‖(X-Y) i‖^2 ≤ (h/8)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact index_gap hh ((PiLp.norm_apply_le X i).trans hx) ((PiLp.norm_apply_le Y i).trans hy)
      (congrFun he i)
  apply (Finset.sum_le_sum (fun i _ => hu i)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [sq_nonneg h]

lemma labels_gap (hh : 0 < h) (hx : ‖u‖ ≤ R) (hy : ‖v‖ ≤ R)
    (he : labels R h u = labels R h v) : ‖u-v‖ ≤ h/2 :=
  max_le (label_gap hh ((norm_fst_le u).trans hx) ((norm_fst_le v).trans hy)
    (congrArg Prod.fst he)) (label_gap hh ((norm_snd_le u).trans hx) ((norm_snd_le v).trans hy)
    (congrArg Prod.snd he))

lemma size_bound (hr : 1 ≤ R) (hh : 0 < h) (hh' : h ≤ 1) :
    (size R h : ℝ) ≤ 17*R/h := by
  have hp := zero_lt_one.trans_le hr
  rw [size,Nat.cast_add,Nat.cast_one,le_div_iff₀ hh]
  linarith only [(le_div_iff₀ hh).mp (Nat.floor_le (by positivity : 0 ≤ R*16/h)),hh',hr]

lemma boxes_bound (hr : 1 ≤ R) (hh : 0 < h) (hh' : h ≤ 1) :
    ((boxes R h).card : ℝ) ≤ (17*R/h)^6 := by
  rw [boxes,Finset.card_product,triples,Fintype.card_piFinset]
  simp only [Finset.card_range,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  push_cast
  rw [← pow_add]
  exact pow_le_pow_left₀ (by positivity) (size_bound hr hh hh') _

end
end NewtonI.Cover
