import CoulombR3.Section2.RoughOrdinaryCase
open Set SimpleGraph MeasureTheory Function Filter
open scoped ENNReal Interval
namespace CoulombR3.Section2
open CoulombR3.Section1

variable {n : ℕ} {i : Fin n} {δ H t b : ℝ} {τ : Fin n → ℝ} {hard : Fin n → Prop} {r : Fin 4}

theorem rough_prior_of_route (hr : r ≠ 0) (route : RoughShortRoute τ hard i b r) :
    hard i ∧ ∃ j : Fin n, j.val+1 = i.val ∧ ¬ hard j := by
  rw [RoughShortRoute,if_neg hr] at route
  obtain ⟨h,j,hj,hj',_⟩ := route
  exact ⟨h,j,hj,hj'⟩

theorem rough_prior_times (hr : r ≠ 0) (route : RoughShortRoute τ hard i b r)
    {j : Fin n} (hj : j.val+1 = i.val) :
    if r = 1 then τ i ∈ uIcc (τ j) b
    else if r = 2 then τ i < τ j ∧ τ i < b else τ j < τ i ∧ b < τ i := by
  rw [RoughShortRoute,if_neg hr] at route
  obtain ⟨_,j',hj',_,hh⟩ := route
  rwa [show j' = j from Fin.ext (by omega)] at hh

theorem rough_rotated_side (hr : r ≠ 0) (hr' : r ≠ 1)
    (route : RoughShortRoute τ hard i b r) {j : Fin n} (hj : j.val+1 = i.val)
    (hH : 0 < H) (hs : H ≤ |τ j-τ i|) (hb : H ≤ |b-τ i|) :
    let d := if r = 2 then H else -H
    if d = H then τ i+d ≤ τ j ∧ τ i+d ≤ b else τ j ≤ τ i+d ∧ b ≤ τ i+d := by
  have hh := rough_prior_times hr route hj
  rw [if_neg hr'] at hh
  intro d
  by_cases he : r = 2
  · rw [if_pos he] at hh
    rw [abs_of_pos (sub_pos.mpr hh.1)] at hs
    rw [abs_of_pos (sub_pos.mpr hh.2)] at hb
    simp only [d,he,ite_true]
    constructor <;> linarith
  rw [if_neg he] at hh
  rw [abs_of_neg (sub_neg.mpr hh.1)] at hs
  rw [abs_of_neg (sub_neg.mpr hh.2)] at hb
  simp only [d,he,ite_false,show -H ≠ H by linarith]
  constructor <;> linarith

theorem rough_stop_end (h : i.val+1 = n) (stop : RoughShortStop τ δ t i b) : b = t := by
  rcases stop with ⟨_,hh⟩|⟨j,hj,_⟩
  · exact hh
  · omega

theorem rough_stop_next (h : i.val+1 ≠ n) (stop : RoughShortStop τ δ t i b) :
    ∃ j : Fin n, j.val = i.val+1 ∧ j.val+1 = n ∧ b = τ j ∧ |b-t| ≤ δ^3 ∧ δ ≤ |τ i-b| :=
  stop.resolve_left (fun hh => h hh.1)

theorem rough_stop_identify {l : Fin n} (hl : l.val = i.val+1)
    (stop : RoughShortStop τ δ t i b) :
    b = τ l ∧ |t-τ l| ≤ δ^3 ∧ δ ≤ |τ l-τ i| := by
  obtain ⟨j,hj,_,rfl,h₁,h₂⟩ := rough_stop_next (by omega) stop
  rw [show j = l from Fin.ext (hj.trans hl.symm)]
  simpa only [show j = l from Fin.ext (hj.trans hl.symm),abs_sub_comm t (τ l),
    abs_sub_comm (τ l) (τ i),true_and] using And.intro h₁ h₂

theorem rough_case_small (P G : ℝ) (hp : 0 < P) :
    ∀ᶠ N : ℝ in Filter.atTop,
    let δ := roughDelta N
    let H := N ^ (-(1/4:ℝ))
    let p := P * δ ^ (150:ℝ)
    0 < δ ∧ δ ≤ 1 ∧ 0 < H ∧ H ≤ δ^3 ∧ δ^3 ≤ δ ∧
    0 < p ∧ p ≤ δ^4 ∧ δ^2 ≤ 1/2 ∧ G^2 * δ^2 ≤ 1/4 ∧ G^3 * δ^2 ≤ 1/4 := by
    have td : Tendsto roughDelta atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3000)
    filter_upwards [eventually_ge_atTop (1:ℝ),
      (td.const_mul P).eventually (ge_mem_nhds (by norm_num : P*0 < 1)),
      (td.pow 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2 < 1/2)),
      ((td.pow 2).const_mul (G^2)).eventually (gt_mem_nhds (by norm_num : G^2*(0:ℝ)^2 < 1/4)),
      ((td.pow 2).const_mul (G^3)).eventually (gt_mem_nhds (by norm_num : G^3*(0:ℝ)^2 < 1/4))]
      with N hN hP h2 hg hg'
    intro δ H p
    have hn := zero_lt_one.trans_le hN
    have hd : 0 < δ := Real.rpow_pos_of_pos hn _
    have hd1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
    refine ⟨hd,hd1,Real.rpow_pos_of_pos hn _,?_,?_,mul_pos hp (Real.rpow_pos_of_pos hd _),?_,
      h2.le,hg.le,hg'.le⟩
    · unfold H δ roughDelta
      rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    · simpa using pow_le_pow_of_le_one hd.le hd1 (show 1 ≤ 3 by decide)
    · have hh : δ^(150:ℝ) ≤ δ^5 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
      change P*δ ≤ 1 at hP
      exact (mul_le_mul_of_nonneg_left hh hp.le).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hP (show 0 ≤ δ^4 by positivity)])
end CoulombR3.Section2
