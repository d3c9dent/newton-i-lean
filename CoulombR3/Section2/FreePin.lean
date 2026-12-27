import CoulombR3.Section2.BackgroundShear
import CoulombR3.Section2.RoughPinVolume
import CoulombR3.Section1.RadialIntegral
open MeasureTheory Set Filter
open scoped ENNReal
namespace CoulombR3.Section2.FreePin
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1000000
def q (N r u : ℝ) := min 1 (r + u + (Real.sqrt (N*r))⁻¹)
def b (a N r u : ℝ) := min a (r / q N r u)
def W (N r u : ℝ) := (1 + |Real.log (q N r u)|)^2 / (r^3 * q N r u)
def initial (a N r u : ℝ) := (b a N r u * r^2 * q N r u ^ 2)⁻¹
def phase (N c R : ℝ) := {p : R3 × R3 | c/N ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R}
def shear (p : RoughPin) : RoughPin := (p.1,p.2.1 + p.1 • p.2.2,p.2.2)
def base (N c R : ℝ) := (volume : Measure ℝ).prod
    (((volume : Measure R3).prod volume).restrict (phase N c R))
def pos (N c R l : ℝ) (J : Set ℝ) :=
  ((base N c R).restrict (Prod.fst ⁻¹' J)).withDensity fun p =>
    ENNReal.ofReal (l⁻¹ * (‖p.2.1‖^2)⁻¹ + W N ‖p.2.1‖ ‖p.2.2‖)
def neg (N c R a : ℝ) :=
  ((base N c R).withDensity fun p =>
    (Icc (-b a N ‖p.2.1‖ ‖p.2.2‖) 0).indicator
      (fun _ => ENNReal.ofReal (initial a N ‖p.2.1‖ ‖p.2.2‖)) p.1).map shear
def block (N c R a l A : ℝ) (J : Set ℝ) (first : Bool) :=
  ENNReal.ofReal ((A * Real.log N)⁻¹) • (pos N c R l J + if first then neg N c R a else 0)

theorem q_bounds {N r u R : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hR : 1 ≤ R) (hur : u ≤ R) :
    0 < q N r u ∧ q N r u ≤ 1 ∧ u ≤ R * q N r u := by
  unfold q
  have hx := inv_nonneg.mpr (Real.sqrt_nonneg (N*r))
  refine ⟨by positivity,min_le_left ..,?_⟩
  rcases le_total 1 (r+u+(Real.sqrt (N*r))⁻¹) with h|h
  · rwa [min_eq_left h,mul_one]
  rw [min_eq_right h]
  exact (show u ≤ r+u+(Real.sqrt (N*r))⁻¹ by linarith).trans
    (le_mul_of_one_le_left (by positivity) hR)

theorem log_cost {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    (1 + |Real.log x|)^2 ≤ 4 * x⁻¹ := by
  have hs := Real.sqrt_pos.mpr hx
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hx.le] at H
  rw [abs_of_nonpos (Real.log_nonpos hx.le h)]
  calc
    _ ≤ (2 * (Real.sqrt x)⁻¹)^2 := by
      have hn := Real.log_nonpos hx.le h
      gcongr <;> linarith
    _ = _ := by rw [mul_pow, inv_pow,Real.sq_sqrt hx.le]; ring


def ann (s R : ℝ) := {x : R3 | s ≤ ‖x‖ ∧ ‖x‖ ≤ R}
def ball (R : ℝ) := Metric.closedBall (0:R3) R
def V (R : ℝ) := ∫⁻ u in ball R, ENNReal.ofReal ((‖u‖^2)⁻¹)
def S (s R : ℝ) (k : ℕ) := ∫⁻ x in ann s R, ENNReal.ofReal ((‖x‖^k)⁻¹)
theorem V_fin (R : ℝ) : V R < ⊤ := by
  have h : IntegrableOn (fun u : R3 => (‖u‖^2)⁻¹) (Metric.ball 0 (R+1)) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=2)
    · norm_num [R3]
    · filter_upwards with u
      simp [Real.rpow_neg (norm_nonneg u)]
    · fun_prop
    · simp [R3]
  unfold V ball
  rw [← ofReal_integral_eq_lintegral_ofReal (h.mono_set (Metric.closedBall_subset_ball (by linarith : R < R+1))) (Eventually.of_forall fun x => by positivity)]
  exact ENNReal.ofReal_lt_top

theorem S_two {s R : ℝ} (hs : 0 < s) (h : s ≤ R) :
    S s R 2 ≤ ENNReal.ofReal (32 * unitBallVolumeR3 * R) := by
  have hi := integrableOn_inv_norm_sq_annulus (0:R3) (R:=R) hs
  have H := setIntegral_inv_norm_sq_le (0:R3) hs h
  simp only [zero_sub,norm_neg] at hi H
  unfold S ann
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal H

theorem S_three {s R : ℝ} (hs : 0 < s) (h : s ≤ R) :
    S s R 3 ≤ ENNReal.ofReal (8 * unitBallVolumeR3 * (2 + Real.log (R/s) / Real.log 2)) := by
  have hi := integrableOn_inv_norm_cube_annulus (0:R3) (R:=R) hs
  have H := setIntegral_inv_norm_cube_le_log (0:R3) hs h
  simp only [zero_sub,norm_neg] at hi H
  unfold S ann
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal H

theorem phase_eq (N c R : ℝ) :
    phase N c R = ann (c/N) R ×ˢ ball R := by
  ext p
  simp [phase,ann,ball,and_assoc]

theorem phase_bound {N c R : ℝ} (f : R3 × R3 → ℝ≥0∞)
    (hf : Measurable f) (k : ℕ) (D : ℝ≥0∞)
    (h : ∀ x ∈ ann (c/N) R, ∀ u ∈ ball R, u ≠ 0 →
      f (x,u) ≤ D * ENNReal.ofReal ((‖x‖^k)⁻¹) * ENNReal.ofReal ((‖u‖^2)⁻¹)) :
    (∫⁻ p in phase N c R, f p ∂(volume.prod volume)) ≤ D * S (c/N) R k * V R := by
  rw [phase_eq, ← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]
  unfold S V
  rw [← lintegral_const_mul D (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (ann (c/N) R) by unfold ann; measurability)] with x hx
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (ball R) from Metric.isClosed_closedBall.measurableSet),
    ae_restrict_of_ae (show ∀ᵐ u : R3 ∂volume, u ≠ 0 by simp [ae_iff])] with u hu hn
  exact h x hx u hu hn

theorem velocity_sq {N r u R : ℝ} (hr : 0 < r) (hu : 0 < u) (hR : 1 ≤ R) (hur : u ≤ R) :
    (q N r u ^ 2)⁻¹ ≤ R^2 * (u^2)⁻¹ := by
  obtain ⟨hq,_,h⟩ := q_bounds (N:=N) hr hu.le hR hur
  field_simp
  nlinarith [pow_le_pow_left₀ hu.le h 2]

theorem W_le {N r u R : ℝ} (hr : 0 < r) (hu : 0 < u) (hR : 1 ≤ R) (hur : u ≤ R) :
    W N r u ≤ (4 * R^2) * (r^3)⁻¹ * (u^2)⁻¹ := by
  obtain ⟨hq,h1,_⟩ := q_bounds (N:=N) hr hu.le hR hur
  calc
    _ ≤ (4 * (q N r u)⁻¹) / (r^3 * q N r u) :=
      div_le_div_of_nonneg_right (log_cost hq h1) (by positivity)
    _ = 4 * (r^3)⁻¹ * (q N r u ^ 2)⁻¹ := by field_simp
    _ ≤ 4 * (r^3)⁻¹ * (R^2 * (u^2)⁻¹) := by
      gcongr
      exact velocity_sq hr hu hR hur
    _ = _ := by ring


theorem neg_mass {N c R a : ℝ} (hN : 0 < N) (hc : 0 < c) (hR : 1 ≤ R) (ha : 0 < a) :
    neg N c R a univ ≤ ENNReal.ofReal (R^2) * S (c/N) R 2 * V R := by
  have hm : Measurable shear := by unfold shear; fun_prop
  rw [neg, Measure.map_apply hm MeasurableSet.univ, preimage_univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,base,lintegral_prod_symm _ (by
      apply Measurable.aemeasurable
      simp only [indicator,mem_Icc]
      unfold initial b q
      exact Measurable.ite (by measurability) (by fun_prop) (by fun_prop))]
  apply le_trans _ (phase_bound (N:=N) (c:=c) (R:=R)
    (fun p => ENNReal.ofReal ((‖p.1‖^2 * q N ‖p.1‖ ‖p.2‖ ^ 2)⁻¹))
    (by unfold q; fun_prop) 2 (ENNReal.ofReal (R^2)) ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (phase N c R) by unfold phase; measurability)] with p hp
    have hr := lt_of_lt_of_le (div_pos hc hN) hp.1
    have hq := (q_bounds (N:=N) hr (norm_nonneg p.2) hR hp.2.2).1
    have hb : 0 < b a N ‖p.1‖ ‖p.2‖ := lt_min ha (div_pos hr hq)
    simp only [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, zero_sub,neg_neg]
    rw [← ENNReal.ofReal_mul (by unfold initial; positivity)]
    apply le_of_eq
    congr 1
    unfold initial
    field_simp
  · intro x hx u hu hn
    have hr := lt_of_lt_of_le (div_pos hc hN) hx.1
    have hur : ‖u‖ ≤ R := by simpa [ball] using hu
    simp only
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_inv, mul_assoc, mul_left_comm]
    gcongr
    exact velocity_sq hr (norm_pos_iff.mpr hn) hR hur


theorem pos_mass {N c R l : ℝ} (hN : 0 < N) (hc : 0 < c) (hR : 1 ≤ R) (hl : 0 < l)
    (J : Set ℝ) (hj : volume J ≤ ENNReal.ofReal l) :
    pos N c R l J univ ≤ ENNReal.ofReal l *
      (ENNReal.ofReal (l⁻¹ * R^2) * S (c/N) R 2 * V R +
        ENNReal.ofReal (4 * R^2) * S (c/N) R 3 * V R) := by
  have eq : Prod.fst ⁻¹' J = J ×ˢ (univ : Set (R3 × R3)) := by ext; simp
  rw [pos,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,base,eq,
    ← Measure.restrict_prod_eq_prod_univ,lintegral_prod _ (by unfold W q; fun_prop)]
  dsimp only
  rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
  apply mul_le_mul' hj
  have split (p : R3 × R3) : ENNReal.ofReal (l⁻¹ * (‖p.1‖^2)⁻¹ + W N ‖p.1‖ ‖p.2‖) =
      ENNReal.ofReal (l⁻¹ * (‖p.1‖^2)⁻¹) + ENNReal.ofReal (W N ‖p.1‖ ‖p.2‖) :=
    ENNReal.ofReal_add (by positivity) (by unfold W q; positivity)
  simp_rw [split]
  rw [lintegral_add_left (by fun_prop)]
  apply add_le_add
  · apply phase_bound _ (by fun_prop)
    intro x hx u hu hn
    have hur : ‖u‖ ≤ R := by simpa [ball] using hu
    have hu' := norm_pos_iff.mpr hn
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = l⁻¹ * ‖u‖^2 * (‖x‖^2)⁻¹ * (‖u‖^2)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  · apply phase_bound _ (by unfold W q; fun_prop)
    intro x hx u hu hn
    have hur : ‖u‖ ≤ R := by simpa [ball] using hu
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (W_le ((div_pos hc hN).trans_le hx.1) (norm_pos_iff.mpr hn) hR hur)



def K (c R : ℝ) := 8 * unitBallVolumeR3 * (2 + (|Real.log (R/c)|+1)/Real.log 2)
def U (R : ℝ) := 32 * unitBallVolumeR3 * R
def cost (c R T : ℝ) := 2 * (2 * R^2 * U R + 4 * T * R^2 * K c R) * (V R).toReal

theorem K_nn (c R : ℝ) : 0 ≤ K c R := by
  have := unitBallVolumeR3_nonneg
  unfold K
  positivity

theorem cube {N c R : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hR : 1 ≤ R) (hs : c/N ≤ R) :
    S (c/N) R 3 ≤ ENNReal.ofReal (K c R * Real.log N) := by
  have hN : 0 < N := by linarith
  have hr : 0 < R := by linarith
  have hl := one_lt_log_of_three_le hn
  apply (S_three (div_pos hc hN) hs).trans
  apply ENNReal.ofReal_le_ofReal
  unfold K
  rw [mul_assoc (8 * unitBallVolumeR3),add_mul,div_mul_eq_mul_div,
    show R / (c/N) = R/c * N by field_simp,Real.log_mul (by positivity) hN.ne']
  have := unitBallVolumeR3_nonneg
  gcongr
  · linarith
  · nlinarith [le_abs_self (Real.log (R/c)),abs_nonneg (Real.log (R/c))]

theorem block_mass {N c R a T A : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hR : 1 ≤ R)
    (hs : c/N ≤ R) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A)
    (J : Set ℝ) (hj : volume J ≤ ENNReal.ofReal (blockLen T N)) (i : Bool) :
    block N c R a (blockLen T N) A J i univ ≤
      ENNReal.ofReal (cost c R T / (blockCount N * A)) := by
  have hN : 0 < N := by linarith
  have hr : 0 < R := by linarith
  have hl := one_lt_log_of_three_le hn
  have hL : 0 < Real.log N := by linarith
  have hm := blockCount_pos hn
  have hu : 0 ≤ U R := by have := unitBallVolumeR3_nonneg; unfold U; positivity
  have hk := K_nn c R
  have he := blockLen_pos ht hn
  have h2 : S (c/N) R 2 ≤ ENNReal.ofReal (U R) := S_two (div_pos hc hN) hs
  have h3 := cube hn hc hR hs
  have hv := (V_fin R).ne
  have hp := pos_mass hN hc hR he J hj
  have hb : (if i then neg N c R a else 0) univ ≤
      ENNReal.ofReal (R^2) * S (c/N) R 2 * V R := by
    split
    · exact neg_mass hN hc hR ha
    · simp
  rw [block, smul_apply, smul_eq_mul,add_apply]
  apply le_trans (mul_le_mul_right (add_le_add hp hb) _)
  apply le_trans (b := ENNReal.ofReal ((A * Real.log N)⁻¹) *
      (ENNReal.ofReal (blockLen T N) *
       (ENNReal.ofReal ((blockLen T N)⁻¹ * R^2) * ENNReal.ofReal (U R) * V R +
        ENNReal.ofReal (4 * R^2) * ENNReal.ofReal (K c R * Real.log N) * V R) +
       ENNReal.ofReal (R^2) * ENNReal.ofReal (U R) * V R))
  · gcongr
  rw [← ENNReal.ofReal_toReal hv]
  repeat' first | rw [← ENNReal.ofReal_mul (by positivity)] | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hm' : (blockCount N : ℝ) ≤ 2 * Real.log N := by
    unfold blockCount
    linarith [Nat.ceil_lt_add_one hL.le]
  have hlm : Real.log N ≤ (blockCount N : ℝ) := Nat.le_ceil _
  unfold cost blockLen
  field_simp
  linarith [mul_le_mul_of_nonneg_right hm' (mul_nonneg hu (V R).toReal_nonneg),
    show 0 ≤ Real.log N * T * K c R * (V R).toReal by positivity]


def law (N c R a T A s : ℝ) :=
  ∑ i ∈ Finset.range (blockCount N), block N c R a (blockLen T N) A (blockTrunc T N s (i+1)) (decide (i=0))

theorem trunc_vol {N T : ℝ} (_hn : 3 ≤ N) (_ht : 0 < T) (s : ℝ) (i : ℕ) :
    volume (blockTrunc T N s (i+1)) ≤ ENNReal.ofReal (blockLen T N) := by
  apply (measure_mono (inter_subset_left : blockTrunc T N s (i+1) ⊆ blockSet T N (i+1))).trans
  rw [blockSet,Real.volume_Icc,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem total_mass {N c R a T A : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hR : 1 ≤ R)
    (hs : c/N ≤ R) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A) (s : ℝ) :
    law N c R a T A s univ ≤ ENNReal.ofReal (cost c R T / A) := by
  rw [law, sum_apply]
  apply le_trans (Finset.sum_le_sum fun i _ =>
    block_mass hn hc hR hs ha ht hA _ (trunc_vol hn ht s i) _)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
  have hm := blockCount_pos hn
  exact ENNReal.ofReal_le_ofReal (by field_simp; exact le_rfl)


theorem restricted_mass {N c R a T A : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hR : 1 ≤ R)
    (hs : c/N ≤ R) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A) (s : ℝ) (E : Set RoughPin) :
    ((law N c R a T A s).restrict E) univ ≤ ENNReal.ofReal (cost c R T / A) :=
  (Measure.restrict_le_self _).trans (total_mass hn hc hR hs ha ht hA s)

end
end CoulombR3.Section2.FreePin


