import NewtonI.Net.Weak
import NewtonI.Net.Coding

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ}

/-- A passage can spoil only O(k) cells at any dyadic level. -/
lemma passage_windows (s : R.Stopped) (h : R.passing e) (hk : 0 < k) (hd : 0 < d) :
    CoveredByIntervals (R.P.J ∩ {v | R.P.r e.l e.r v ≤ Net.radius k R.N d})
      1 ((160*k)*d) := by
  refine Curve.ball_cover (c:=(R.arc s h).τ) (r:=80*k*d) (by positivity)
    (by linarith) ?_
  rintro t ⟨ht,ht'⟩
  have hh : R.N⁻¹*(t-(R.arc s h).τ)^2 ≤ 3200*R.P.r e.l e.r t^3 :=
    ((R.arc s h).lower ht).2
  have hx := pow_le_pow_left₀ (R.P.rr e.ne ht).le
    (show R.P.r e.l e.r t ≤ Net.radius k R.N d from ht') 3
  rw [Net.cube hk R.nn hd,Net.factor,div_eq_mul_inv] at hx
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 2 ≠ (0:ℕ))).mp
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (inv_pos.mpr R.nn)
  linarith only [hx,hh]

/-- If a tracked binary is hit, even all cells at this level fit the budget. -/
lemma binary_level (s : R.Stopped) (hb : R.P.tiny e) (hk : 0 < k) (hd : 0 < d)
    (ht : t ∈ R.P.J) (h : R.P.r e.l e.r t ≤ Net.radius k R.N d) :
    1 ≤ (2*k*A.b^30)*d := by
  have hr := ((R.tracked s hb).1 _ ht).1
  have hh : A.S ≤ Net.radius k R.N d*A.b^20 :=
    (le_trans (by linarith only [A.D.hs] : A.S ≤ (3/2:ℝ)*A.S) hr.le).trans
      (mul_le_mul_of_nonneg_right h (pow_pos A.bp _).le)
  have hh' := pow_le_pow_left₀ A.D.hs.le hh 3
  rw [mul_pow,Net.cube hk R.nn hd,Net.factor,div_eq_mul_inv,← pow_mul,
    show 20*3 = (60:ℕ) from rfl,show A.S^3 = R.N⁻¹ from
      (congrArg (· ^ (3:ℕ)) A.scale).trans (scale_cube _)] at hh'
  have ha := A.bp
  apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) (by decide : 2 ≠ (0:ℕ))).mp
  apply le_of_mul_le_mul_left _ (inv_pos.mpr R.nn)
  rw [one_pow,mul_pow,mul_pow,← pow_mul,show 30*2 = (60:ℕ) from rfl]
  linarith only [hh', inv_pos.mpr R.nn]

def hit (R : Trial A) (e : Edge A.n) (k : ℕ) (u : ℝ) (m : ℕ) :=
  Icc 0 u ∩ {v | R.P.r e.l e.r v ≤ Net.radius k R.N (u/2^m)}

def cells (R : Trial A) (e : Edge A.n) (k : ℕ) (u : ℝ) (m : ℕ) :=
  Finset.univ.filter (fun j : Fin (2^m) => (R.hit e k u m ∩ dyadInterval u m j).Nonempty)

abbrev passageCost (k : ℕ) := Nat.ceil (160*(k:ℝ))+3
abbrev weakCost (K : ℕ) := (4*K+1)*(Nat.ceil (48+2*C₂ K)+3)
abbrev binaryCost (k : ℕ) (b : ℝ) := Nat.ceil (2*k*b^30)
def levelCost (k K : ℕ) (b : ℝ) := passageCost k + weakCost K + binaryCost k b

lemma passing_count (s : R.Stopped) (h : R.passing e) (hk : 0 < k)
    (hu : 0 < u) (hu' : u ≤ R.P.s) (m : ℕ) :
    (R.cells e k u m).card ≤ passageCost k := by
  have hh := R.passage_windows s h hk (show 0 < u/2^m by positivity)
  have he := card_dyadic_meet_cover_le hu m (E:=R.hit e k u m) inter_subset_left
    (show 0 ≤ 160*(k:ℝ) by positivity) (CoveredByIntervals.mono_set
      (inter_subset_inter (Icc_subset_Icc_right hu') (Subset.refl _)) hh)
  rw [one_mul] at he
  exact he

lemma cell_count (s : R.Stopped) (l : R.light) (e : Edge A.n) (hk : 0 < k)
    (a : 8*(Net.factor k)^2 ≤ A.b) (hu : 0 < u) (hu' : u ≤ R.P.s) (m : ℕ) :
    (R.cells e k u m).card ≤ levelCost k R.q.K A.b := by
  have ht := (hu'.trans R.P.duration).trans A.D.B.hT_le_one
  have hd : 0 < u/2^m := by positivity
  by_cases hb : R.P.tiny e
  · apply le_trans _ (Nat.le_add_left (binaryCost k A.b) _)
    rcases Finset.eq_empty_or_nonempty (R.cells e k u m) with he|⟨j,hj⟩
    · simp [he]
    obtain ⟨t,⟨ht',hh⟩,_⟩ := (Finset.mem_filter.mp hj).2
    have h := R.binary_level s hb hk hd (Icc_subset_Icc_right hu' ht') hh
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
    have ha := A.bp
    have hr : ((2^m:ℕ):ℝ) ≤ 2*k*A.b^30 := by
      push_cast
      exact h.trans (mul_le_of_le_one_right (by positivity) ht)
    exact (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans
      (Nat.cast_le.mp (hr.trans (Nat.le_ceil _))))
  by_cases hi : R.G.isolated R.L e
  · exact (R.passing_count s ⟨hi,hb⟩ hk hu hu' m).trans (by unfold levelCost; omega)
  have hd' : u/2^m ≤ 1 := (div_le_self hu.le (one_le_pow₀ (by norm_num))).trans ht
  have hh := R.weak_windows s l hi hk a hd hd'
  have he := card_dyadic_meet_cover_le hu m (E:=R.hit e k u m) inter_subset_left
    (show 0 ≤ 48+2*C₂ R.q.K by have := C₂_pos R.q.K; positivity)
    (CoveredByIntervals.mono_set (inter_subset_inter (Icc_subset_Icc_right hu') (Subset.refl _)) hh)
  exact he.trans (show weakCost R.q.K ≤ _ by unfold levelCost; omega)

end
end NewtonI.Physical.Trial
