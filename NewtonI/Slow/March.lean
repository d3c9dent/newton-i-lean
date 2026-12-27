import NewtonI.Slow.Slope

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q M a b c K B d : ℝ}

open scoped Interval
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}

structure Cost (a b M B J : ℝ) where
  c : ℝ
  d : ℝ
  z : ℝ
  f : ℝ → ℝ
  order : a ≤ b
  short : b - a ≤ 1
  mass : 1 ≤ M
  moment : 1 ≤ B
  cont : ContinuousOn f (Icc a b)
  nn : ∀ u ∈ Icc a b, 0 ≤ f u
  bill : (∫ u in a..b, toll M B z c d u * f u) ≤ J

structure March (L : Cost a b M B J) (X V F : ℝ → ℝ) (E : ℝ) : Prop where
  seed : 0 ≤ E
  intF : IntervalIntegrable F volume a b
  intV : IntervalIntegrable V volume a b
  cont : ContinuousOn X (Icc a b)
  pos : ∀ t ∈ Icc a b, 0 ≤ X t
  nn : ∀ t ∈ Icc a b, 0 ≤ F t
  forcing : ∀ t ∈ Icc a b, F t ≤ L.f t*X t
  position : ∀ t ∈ Icc a b, X t ≤ E + ∫ v in a..t, V v
  velocity : ∀ t ∈ Icc a b, V t ≤ E + ∫ v in a..t, F v

namespace Cost
variable (L : Cost a b M B J)
def G := gain M B L.z L.c L.d
def W (u : ℝ) := toll M B L.z L.c L.d u * L.f u
def Y (X : ℝ → ℝ) (u : ℝ) := X u / L.G u

lemma g_one (u : ℝ) : 1 ≤ L.G u := gain_one L.mass L.moment .. 
lemma g_pos (u : ℝ) : 0 < L.G u := zero_lt_one.trans_le (L.g_one _)
lemma w_con : ContinuousOn L.W (Icc a b) := (toll_cont ..).continuousOn.mul L.cont
lemma w_nn (u : ℝ) (hu : u ∈ Icc a b) : 0 ≤ L.W u :=
  mul_nonneg (toll_nn L.mass L.moment ..) (L.nn u hu)
include L in
lemma pay : 0 ≤ J := (intervalIntegral.integral_nonneg L.order L.w_nn).trans L.bill
lemma restore (X : ℝ → ℝ) (t : ℝ) : X t = L.G t*L.Y X t :=
  (mul_div_cancel₀ _ (L.g_pos t).ne').symm

variable (p : March L X V F E)
include p
lemma y_con : ContinuousOn (L.Y X) (Icc a b) :=
  p.cont.div (gain_cont ..).continuousOn (fun _ _ => (L.g_pos _).ne')
lemma y_pos (ht : t ∈ Icc a b) : 0 ≤ L.Y X t := div_nonneg (p.pos _ ht) (L.g_pos t).le
lemma duhamel (ht : t ∈ Icc a b) : X t ≤ 2*E + ∫ u in a..t, (t-u)*F u := by
  have hi := Moment.restrict p.intF L.order ht
  have hc : IntervalIntegrable (fun s => ∫ u in a..s, F u) volume a t :=
    (Moment.primitive_cont ht.1 hi).intervalIntegrable_of_Icc ht.1
  apply (p.position t ht).trans
  refine (add_le_add le_rfl (intervalIntegral.integral_mono_on ht.1
    (Moment.restrict p.intV L.order ht)
    ((intervalIntegrable_const (c:=E)).add hc) (fun _ hu =>
      p.velocity _ (Icc_subset_Icc_right ht.2 hu)))).trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const hc,intervalIntegral.integral_const,
    smul_eq_mul,Moment.gap_integral ht.1 hi]
  linarith only [mul_le_mul_of_nonneg_right (show t-a ≤ 1 by linarith [ht.2,L.short]) p.seed]

lemma normal (ht : t ∈ Icc a b) :
    L.Y X t ≤ 2*E + ∫ u in a..t, L.W u * L.Y X u := by
  rw [Y,div_le_iff₀ (L.g_pos _),add_mul,← intervalIntegral.integral_mul_const]
  refine (L.duhamel p ht).trans (add_le_add (le_mul_of_one_le_right
    (mul_nonneg (by norm_num) p.seed) (L.g_one t)) ?_)
  refine intervalIntegral.integral_mono_on ht.1
    ((Moment.restrict p.intF L.order ht).continuousOn_mul (by fun_prop))
    ((Moment.restrict ((L.w_con.mul (L.y_con p)).intervalIntegrable_of_Icc L.order)
      L.order ht).mul_const _) ?_
  intro u hu
  have l := Icc_subset_Icc_right ht.2 hu
  apply (mul_le_mul_of_nonneg_left (p.forcing _ l) (sub_nonneg.mpr hu.2)).trans
  rw [L.restore X u]
  unfold W G
  linarith only [mul_le_mul_of_nonneg_right (gain_gap L.mass L.moment L.z L.c L.d hu.2)
    (mul_nonneg (L.nn _ l) (L.y_pos p l))]

lemma normalized (ht : t ∈ Icc a b) : L.Y X t ≤ 2*E*Real.exp J := by
  have i : IntervalIntegrable L.W volume a b := L.w_con.intervalIntegrable_of_Icc L.order
  have h := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.seed
  obtain ⟨r,hr⟩ := isCompact_Icc.bddAbove_image (L.y_con p)
  apply (integral_gronwall L.order h i L.w_nn
    (show ∃ D, 0 ≤ D ∧ ∀ t ∈ Icc a b, L.Y X t ≤ D from
      ⟨max r 0,le_max_right _ _,fun u hu => (hr ⟨u,hu,rfl⟩).trans (le_max_left _ _)⟩)
    ((L.w_con.mul (L.y_con p)).intervalIntegrable_of_Icc L.order) (fun _ => L.normal p) t ht).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((Moment.budget i L.w_nn ht).trans L.bill)) h
end Cost

end
end NewtonI.Slow

