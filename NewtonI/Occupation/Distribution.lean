import NewtonI.Occupation.Weak

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix CoulombR3.Section2 NewtonI.Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n} {t u U : ℝ} {i j : Fin A.n}

open Passage

def distCost (K : ℕ) (H M : ℝ) := Curve.fastCost K+36+600*((6+2*H)*(2*M))
abbrev Cdist := distCost R.q.K A.H A.M

lemma dist_large : Curve.fastCost R.q.K+36 ≤ R.Cdist := by
  have hm : 0 < A.M := by linarith [A.mass]
  have hn := A.field.nn
  exact le_add_of_nonneg_right (by positivity)
lemma dist_base : 36 ≤ R.Cdist :=
  (le_add_of_nonneg_left (Curve.fastCost_nn _)).trans R.dist_large
lemma dist_pos : 0 < R.Cdist := by linarith [R.dist_base]

lemma weak_distribution (s : R.Stopped) (l : R.light) (hi : ¬ R.G.isolated R.L e)
    (j : ℕ) : (R.G.path e).distBound (dyad j) R.Cdist
      ((R.G.path e).J ∩ (R.G.path e).shell j) := by
  intro b hb
  have hu := dyad_pos j
  let P := R.G.path e
  let B := (P.J ∩ P.shell j) ∩ {t | P.r t ≤ b}
  have hs : B ⊆ P.J := inter_subset_left.trans inter_subset_left
  have hr : ∀ t ∈ B, P.r t ≤ b := fun _ h => h.2
  have hq : ∀ t ∈ B, dyad j/2 < P.q t := fun _ h =>
    ((P.scale_in_shell h.1.1).mp h.1.2).1
  have raise {c : ℝ} (h : c ≤ R.Cdist) :
      ENNReal.ofReal (c*b/dyad j) ≤ ENNReal.ofReal (R.Cdist*b/dyad j) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hb.le) hu.le)
  by_cases hb' : dyad j/6 ≤ b
  · exact (R.long_radius e j hb').trans (raise (by linarith [R.dist_base]))
  have hbu := (lt_of_not_ge hb').le
  by_cases h : dyad j ≤ R.Umin
  · have he := P.shell_volume hs hu hb.le hr (by linarith) (R.small_scale s hi hu h)
    apply he.trans
    simpa only [one_mul] using raise (show 1 ≤ R.Cdist by linarith [R.dist_base])
  have hU := (lt_of_not_ge h).le
  by_cases hf : 1 ≤ R.N*dyad j^2*b
  · exact (R.good_pull s l hi hs hU hb hbu hr hq hf).trans (raise R.dist_large)
  apply (P.short_volume hs hu hb.le hr ?_ ?_).trans (raise R.dist_base)
  · intro t ht
    have he : R.N*dyad j^2*P.r t ≤ R.N*dyad j^2*b :=
      mul_le_mul_of_nonneg_left (hr t ht) (mul_nonneg R.nn.le (sq_nonneg _))
    exact he.trans (by linarith)
  · apply (R.weak_I s hi).trans
    apply le_trans _ hU
    exact le_mul_of_one_le_right (scale_pos R.P.size).le
      (Real.one_le_rpow R.one (by linarith [R.L.hlam_pos]))

theorem distfn (s : R.Stopped) (l : R.light) (hb : ¬ R.P.tiny e)
    (j : ℕ) : (R.G.path e).distBound (dyad j) R.Cdist
      ((R.G.path e).J ∩ (R.G.path e).shell j) := by
  by_cases hi : R.G.isolated R.L e
  · let a := R.incident s hi hb
    let X := R.P.passage a
    have he : X.pulse R.P.a = R.G.path e := R.P.pulse_eq a
    have hc : 600*X.C ≤ R.Cdist := le_add_of_nonneg_left
      (add_nonneg (Curve.fastCost_nn _) (by norm_num))
    rw [← he]
    exact fun b h => (X.distfn R.P.a j b h).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc h.le) (dyad_pos j).le))
  · exact R.weak_distribution s l hi j

/-- Both cases have the same d^(-1/3) tail. For nonisolated
edges use their total impulse for d ≤ 1 and empty support for d > 1. -/
theorem tail (s : R.Stopped) (hb : ¬ R.P.tiny e) {d : ℝ} (hd : 0 < d) :
    (∫ t in (R.G.path e).J ∩ {t | d ≤ |t-R.G.τ e|}, (R.G.path e).i t) ≤
      28800 * (R.N*d)^((-1:ℝ)/3) := by
  by_cases hi : R.G.isolated R.L e
  · let X := R.P.passage (R.incident s hi hb)
    exact (X.impulsetail hd).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  by_cases hd' : d ≤ 1
  · apply ((R.G.path e).i_sub inter_subset_left).trans
    apply (R.weak_I s hi).trans
    have hp := R.nn
    apply le_trans (b:=(R.N*d)^((-1:ℝ)/3))
    · exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_of_le_one_right hp.le hd') (by norm_num)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have he : (R.G.path e).J ∩ {t | d ≤ |t-R.G.τ e|} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,hh⟩
    have ha : R.G.τ e ∈ R.P.J := R.G.nearest _
    have hu : t ∈ R.P.J := ht
    have hT : R.P.s ≤ 1 := R.P.duration.trans A.D.B.hT_le_one
    exact hd' (le_trans hh (abs_le.mpr
      ⟨by linarith [hu.1,ha.2],by linarith [hu.2,ha.1]⟩))
  rw [he,setIntegral_empty]
  have := R.nn
  positivity

end
end NewtonI.Physical.Trial
