import CoulombR3.Section2.RoughHardStability
import CoulombR3.Section2.Kernels
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The two actual forced trajectories at a hard pin. -/

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Integral form of the position and velocity equations on a time interval. -/
structure RoughLeg (J : Set ℝ) (field : ℝ → R3 → R3) (force : ℝ → R3) where
  x : ℝ → R3
  v : ℝ → R3
  continuous_x : ContinuousOn x J
  continuous_v : ContinuousOn v J
  field_integrable : ∀ a ∈ J, ∀ b ∈ J, IntervalIntegrable (fun t => field t (x t)) volume a b
  x_equation : ∀ a ∈ J, ∀ b ∈ J, x b - x a = ∫ t in a..b, v t
  v_equation : ∀ a ∈ J, ∀ b ∈ J, v b - v a = ∫ t in a..b, field t (x t) + force t

private theorem roughHard_compare_forward {a b τ H L K A : ℝ}
    {field : ℝ → R3 → R3} {force : ℝ → R3}
    (hab : a ≤ b) (hH : 0 ≤ H) (hL : 0 ≤ L) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (Z : RoughLeg (Icc a b) field force) (Y : RoughLeg (Icc a b) field 0)
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (g : ℝ → R3) (hg : ContinuousOn g (Icc a b))
    (hcorrect : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u))
    (hin : ∀ t ∈ Icc a b, |t - τ| ≤ H → ‖g t‖ ≤ K)
    (hout : ∀ t ∈ Icc a b, H < |t - τ| → ‖g t‖ ≤ K * H)
    (hstart : ‖Z.x a - Y.x a‖ + ‖Z.v a + g a - Y.v a‖ ≤ A) :
    ‖Z.x b - Y.x b‖ + ‖Z.v b + g b - Y.v b‖ ≤
      (A + K * H * (b - a + 2)) * Real.exp ((b - a) * (1 + L)) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine roughHard_leg_stability_integrable hab hL
    (by positivity : 0 ≤ A + K * H * (b - a + 2))
    Z.continuous_x Y.continuous_x (Z.continuous_v.add hg) Y.continuous_v hg.neg
    ((Z.field_integrable a ha b hb).sub (Y.field_integrable a ha b hb))
    (fun t ht => hLip t ht _ _) ?_ ?_ ?_ b hb
  · intro t ht
    have hsub := uIcc_subset_Icc ha ht
    have hi : IntervalIntegrable Z.v volume a t := (Z.continuous_v.mono hsub).intervalIntegrable
    have hj : IntervalIntegrable Y.v volume a t := (Y.continuous_v.mono hsub).intervalIntegrable
    change _ = ∫ u in a..t, (Z.v u + g u - Y.v u) + -g u
    rw [show (fun u => (Z.v u + g u - Y.v u) + -g u) = (fun u => Z.v u - Y.v u) by
      funext u; abel]
    rw [intervalIntegral.integral_sub hi hj, ← Z.x_equation a ha t ht, ← Y.x_equation a ha t ht]
    abel
  · intro t ht
    have hY : Y.v t - Y.v a = ∫ u in a..t, field u (Y.x u) := by
      simpa only [Pi.zero_apply, add_zero] using Y.v_equation a ha t ht
    change (Z.v t + g t - Y.v t) - (Z.v a + g a - Y.v a) = _
    rw [intervalIntegral.integral_sub (Z.field_integrable a ha t ht) (Y.field_integrable a ha t ht),
      ← hcorrect a ha t ht, ← hY]
    abel
  · intro t ht
    change ‖Z.x a - Y.x a‖ + ‖Z.v a + g a - Y.v a‖ + (∫ u in a..t, ‖-g u‖) ≤ _
    simp only [norm_neg]
    exact add_le_add hstart (roughHard_core_budget hab hH hK hg.norm hout hin t ht)

namespace RoughLeg

/-- Time reversal changes the sign of velocity and preserves the sign
of the acceleration. -/
def reverse {a b : ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}
    (Z : RoughLeg (Icc a b) field force) :
    RoughLeg (Icc a b) (fun t x => field (a + b - t) x) (fun t => force (a + b - t)) := by
  let refl (t : ℝ) := a + b - t
  have hr : MapsTo refl (Icc a b) (Icc a b) := fun t ht =>
    ⟨by dsimp [refl]; linarith [ht.2], by dsimp [refl]; linarith [ht.1]⟩
  have hc : Continuous refl := continuous_const.sub continuous_id
  refine ⟨Z.x ∘ refl, fun t => -Z.v (refl t), Z.continuous_x.comp hc.continuousOn hr,
    (Z.continuous_v.comp hc.continuousOn hr).neg, ?_, ?_, ?_⟩
  · intro u hu v hv
    have hi := (Z.field_integrable _ (hr hu) _ (hr hv)).comp_sub_left (a + b)
    convert hi using 1 <;> dsimp [refl] <;> ring
  · intro u hu v hv
    change Z.x (a + b - v) - Z.x (a + b - u) = ∫ t in u..v, -Z.v (a + b - t)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, ← intervalIntegral.integral_symm]
    exact Z.x_equation _ (hr hu) _ (hr hv)
  · intro u hu v hv
    change -Z.v (a + b - v) - -Z.v (a + b - u) = ∫ t in u..v,
      (fun s => field s (Z.x s) + force s) (a + b - t)
    rw [intervalIntegral.integral_comp_sub_left (fun s => field s (Z.x s) + force s), ← Z.v_equation _ (hr hv) _ (hr hu)]
    abel

end RoughLeg

private theorem roughHard_compare_backward {a b τ H L K A : ℝ}
    {field : ℝ → R3 → R3} {force : ℝ → R3}
    (hab : a ≤ b) (hH : 0 ≤ H) (hL : 0 ≤ L) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (Z : RoughLeg (Icc a b) field force) (Y : RoughLeg (Icc a b) field 0)
    (hLip : ∀ t ∈ Icc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (g : ℝ → R3) (hg : ContinuousOn g (Icc a b))
    (hcorrect : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u))
    (hin : ∀ t ∈ Icc a b, |t - τ| ≤ H → ‖g t‖ ≤ K)
    (hout : ∀ t ∈ Icc a b, H < |t - τ| → ‖g t‖ ≤ K * H)
    (hstart : ‖Z.x b - Y.x b‖ + ‖Z.v b + g b - Y.v b‖ ≤ A) :
    ‖Z.x a - Y.x a‖ + ‖Z.v a + g a - Y.v a‖ ≤
      (A + K * H * (b - a + 2)) * Real.exp ((b - a) * (1 + L)) := by
  let ρ (t : ℝ) := a + b - t
  have hr : MapsTo ρ (Icc a b) (Icc a b) := fun t ht =>
    ⟨by dsimp [ρ]; linarith [ht.2], by dsimp [ρ]; linarith [ht.1]⟩
  have hc : Continuous ρ := continuous_const.sub continuous_id
  have hdist (t : ℝ) : |t - (a + b - τ)| = |ρ t - τ| := by
    rw [show t - (a + b - τ) = -(ρ t - τ) by dsimp [ρ]; ring, abs_neg]
  have hh := roughHard_compare_forward (τ := a + b - τ) hab hH hL hK hA
    Z.reverse Y.reverse (fun t ht => hLip _ (hr ht)) (fun t => -g (ρ t))
    (hg.comp hc.continuousOn hr).neg ?_ ?_ ?_ ?_
  · change ‖Z.x (ρ b) - Y.x (ρ b)‖ + ‖-Z.v (ρ b) + -g (ρ b) - -Y.v (ρ b)‖ ≤ _ at hh
    rw [show ρ b = a by dsimp [ρ]; ring, show -Z.v a + -g a - -Y.v a =
      -(Z.v a + g a - Y.v a) by abel, norm_neg] at hh
    exact hh
  · intro u hu v hv
    change (-Z.v (ρ v) + -g (ρ v)) - (-Z.v (ρ u) + -g (ρ u)) =
      ∫ t in u..v, (fun s => field s (Z.x s)) (a + b - t)
    rw [intervalIntegral.integral_comp_sub_left (fun s => field s (Z.x s)), ← hcorrect _ (hr hv) _ (hr hu)]
    abel
  · intro t ht h
    rw [hdist] at h
    simpa only [norm_neg] using hin _ (hr ht) h
  · intro t ht h
    rw [hdist] at h
    simpa only [norm_neg] using hout _ (hr ht) h
  · change ‖Z.x (ρ a) - Y.x (ρ a)‖ + ‖-Z.v (ρ a) + -g (ρ a) - -Y.v (ρ a)‖ ≤ _
    rw [show ρ a = b by dsimp [ρ]; ring, show -Z.v b + -g b - -Y.v b =
      -(Z.v b + g b - Y.v b) by abel, norm_neg]
    exact hstart

/-- Restrict integral trajectories to a smaller time interval. -/
def RoughLeg.restrict {J J' : Set ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}
    (Z : RoughLeg J field force) (hJ : J' ⊆ J) : RoughLeg J' field force :=
  ⟨Z.x, Z.v, Z.continuous_x.mono hJ, Z.continuous_v.mono hJ,
    fun a ha b hb => Z.field_integrable a (hJ ha) b (hJ hb),
    fun a ha b hb => Z.x_equation a (hJ ha) b (hJ hb),
    fun a ha b hb => Z.v_equation a (hJ ha) b (hJ hb)⟩

set_option maxHeartbeats 2500000 in
private theorem roughHard_corrected_leg {a b j τ H L K A : ℝ}
    {field : ℝ → R3 → R3} {force : ℝ → R3}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (Z : RoughLeg (uIcc a b) field force) (Y : RoughLeg (uIcc a b) field 0)
    (hj : j ∈ uIcc a b) (hi : IntegrableOn force (uIcc a b))
    (hLip : ∀ t ∈ uIcc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (hin : ∀ t ∈ uIcc a b, |t - τ| ≤ H → ‖∫ u in t..j, force u‖ ≤ K)
    (hout : ∀ t ∈ uIcc a b, H < |t - τ| → ‖∫ u in t..j, force u‖ ≤ K * H)
    (hstart : ‖Z.x a - Y.x a‖ + ‖Z.v a + (∫ u in a..j, force u) - Y.v a‖ ≤ A) :
    ‖Z.x b - Y.x b‖ + ‖Z.v b + (∫ u in b..j, force u) - Y.v b‖ ≤
      (A + K * H * (|b - a| + 2)) * Real.exp (|b - a| * (1 + L)) := by
  let g (t : ℝ) := ∫ u in t..j, force u
  have hg : ContinuousOn g (uIcc a b) := by
    have hconst : ContinuousOn (fun _ : ℝ => ∫ u in a..j, force u) (uIcc a b) :=
      continuousOn_const
    refine (hconst.sub (intervalIntegral.continuousOn_primitive_interval hi)).congr ?_
    intro t ht
    exact (intervalIntegral.integral_interval_sub_left
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hj)).intervalIntegrable
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc ht)).intervalIntegrable).symm
  have hi' (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      IntervalIntegrable force volume x y :=
    (hi.mono_set (uIcc_subset_uIcc hx hy)).intervalIntegrable
  have hcorrect : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u) := by
    intro s hs t ht
    have hvel := Z.v_equation s hs t ht
    rw [intervalIntegral.integral_add (Z.field_integrable s hs t ht) (hi' s t hs ht)] at hvel
    have he := intervalIntegral.integral_add_adjacent_intervals (hi' s t hs ht) (hi' t j ht hj)
    calc
      _ = (Z.v t - Z.v s) + ((∫ u in t..j, force u) - ∫ u in s..j, force u) := by
        dsimp [g]
        abel
      _ = _ := by rw [hvel, ← he]; abel
  rcases le_total a b with hab | hba
  · have hsub : Icc a b ⊆ uIcc a b := (uIcc_of_le hab).symm ▸ subset_rfl
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact roughHard_compare_forward hab hH hL hK hA (Z.restrict hsub) (Y.restrict hsub)
      (fun t ht => hLip t (hsub ht)) g (hg.mono hsub)
      (fun s hs t ht => hcorrect s (hsub hs) t (hsub ht))
      (fun t ht => hin t (hsub ht)) (fun t ht => hout t (hsub ht)) hstart
  · have hsub : Icc b a ⊆ uIcc a b := (uIcc_of_ge hba).symm ▸ subset_rfl
    rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact roughHard_compare_backward hba hH hL hK hA (Z.restrict hsub) (Y.restrict hsub)
      (fun t ht => hLip t (hsub ht)) g (hg.mono hsub)
      (fun s hs t ht => hcorrect s (hsub hs) t (hsub ht))
      (fun t ht => hin t (hsub ht)) (fun t ht => hout t (hsub ht)) hstart

set_option maxHeartbeats 1400000 in
private theorem roughHard_impulse_bound {a b j t τ H K : ℝ} {force : ℝ → R3}
    (hi : IntegrableOn force (Icc a b)) (hj : j ∈ Icc a b) (ht : t ∈ Icc a b)
    (hK : ∫ u in Icc a b, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc a b | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (hside : j = τ + H ∧ τ ≤ t ∨ j = τ - H ∧ t ≤ τ) :
    ‖∫ u in t..j, force u‖ ≤ K ∧
      (H ≤ |t - τ| → ‖∫ u in t..j, force u‖ ≤ K * H) := by
  have hsub := (uIoc_subset_uIcc (a := t) (b := j)).trans (uIcc_subset_Icc ht hj)
  have hnorm : ‖∫ u in t..j, force u‖ ≤ ∫ u in uIoc t j, ‖force u‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hnormi : IntegrableOn (fun u => ‖force u‖) (Icc a b) := hi.norm
  have hnn (S : Set ℝ) := ae_of_all (volume.restrict S) fun u => norm_nonneg (force u)
  refine ⟨hnorm.trans ((setIntegral_mono_set hnormi (hnn _) (Filter.Eventually.of_forall hsub)).trans hK), ?_⟩
  intro hfar
  have hsub' : uIoc t j ⊆ {u ∈ Icc a b | H ≤ |u - τ|} := by
    intro u hu
    refine ⟨hsub hu, ?_⟩
    rcases hside with ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hτ)] at hfar
      have hh : τ + H ≤ t := by linarith
      have hu' := (uIoc_of_ge hh ▸ hu).1
      exact le_trans (by linarith) (le_abs_self (u - τ))
    · rw [abs_of_nonpos (sub_nonpos.mpr hτ), neg_sub] at hfar
      have hh : t ≤ τ - H := by linarith
      have hu' := (uIoc_of_le hh ▸ hu).2
      exact le_trans (by linarith) (neg_le_abs (u - τ))
  have hi_tail : IntegrableOn (fun u => ‖force u‖)
      {u ∈ Icc a b | H ≤ |u - τ|} := hnormi.mono_set (fun _ hx => hx.1)
  exact hnorm.trans ((setIntegral_mono_set hi_tail (hnn _)
    (Filter.Eventually.of_forall hsub')).trans htail)

set_option maxHeartbeats 1800000 in
/-- Equation `eq:outvelocity`. Transport the parent's entry phase
by the smooth equation and launch at the pin with the effective kick.
The two forced trajectories are compared on the same side of the pin. -/
theorem roughHard_outvelocity {A B t₀ b τ j H η L K : ℝ}
    {field : ℝ → R3 → R3} {force : ℝ → R3}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ht₀ : t₀ ∈ Icc A B) (hb : b ∈ Icc A B) (hτ : τ ∈ Icc A B)
    (hside : (j = τ + H ∧ j ≤ t₀ ∧ j ≤ b) ∨ (j = τ - H ∧ t₀ ≤ j ∧ b ≤ j))
    (hi : IntegrableOn force (Icc A B)) (hI : ∫ u in Icc A B, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc A B | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (hLip : ∀ t ∈ Icc A B, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (P : RoughLeg (Icc A B) field (fun t => -force t))
    (Z : RoughLeg (Icc A B) field force)
    (U V : RoughLeg (Icc A B) field 0)
    (u : R3) (hxentry : U.x t₀ = P.x t₀) (hventry : U.v t₀ = P.v t₀)
    (hxjump : ‖Z.x τ - P.x τ‖ ≤ η) (hvjump : Z.v τ - P.v τ = u)
    (hxlaunch : V.x τ = U.x τ)
    (hvlaunch : V.v τ = U.v τ + (u + (2 : ℝ) • ∫ t in τ..j, force t)) :
    let D := B - A
    let G := Real.exp (D * (1 + L))
    ‖Z.x b - V.x b‖ + ‖Z.v b - V.v b‖ ≤
      ((K * H + K * H * (D + 2)) * G + η + K * H * (D + 2)) * G + K * H := by
  dsimp only
  let D := B - A
  let G := Real.exp (D * (1 + L))
  let C := K * H * (D + 2)
  let err := (K * H + C) * G
  have hD : 0 ≤ D := sub_nonneg.mpr (ht₀.1.trans ht₀.2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hErr : 0 ≤ err := by dsimp [err, G]; positivity
  have hPa : uIcc t₀ τ ⊆ Icc A B := uIcc_subset_Icc ht₀ hτ
  have hZb : uIcc τ b ⊆ Icc A B := uIcc_subset_Icc hτ hb
  have hPj : j ∈ uIcc t₀ τ := by
    rcases hside with ⟨rfl, h₁, _⟩ | ⟨rfl, h₁, _⟩
    · rw [uIcc_of_ge (show τ ≤ t₀ by linarith)]
      exact ⟨by linarith, h₁⟩
    · rw [uIcc_of_le (show t₀ ≤ τ by linarith)]
      exact ⟨h₁, by linarith⟩
  have hZj : j ∈ uIcc τ b := by
    rcases hside with ⟨rfl, _, h₂⟩ | ⟨rfl, _, h₂⟩
    · rw [uIcc_of_le (show τ ≤ b by linarith)]
      exact ⟨by linarith, h₂⟩
    · rw [uIcc_of_ge (show b ≤ τ by linarith)]
      exact ⟨h₂, by linarith⟩
  have hjs : j ∈ Icc A B := hPa hPj
  have hpt (t : ℝ) (ht : t ∈ uIcc t₀ τ) :
      ‖∫ u in t..j, force u‖ ≤ K ∧ (H ≤ |t - τ| → ‖∫ u in t..j, force u‖ ≤ K * H) := by
    apply roughHard_impulse_bound hi hjs (hPa ht) hI htail
    rcases hside with ⟨hj, h₁, _⟩ | ⟨hj, h₁, _⟩
    · rw [uIcc_of_ge (show τ ≤ t₀ by linarith)] at ht
      exact Or.inl ⟨hj, ht.1⟩
    · rw [uIcc_of_le (show t₀ ≤ τ by linarith)] at ht
      exact Or.inr ⟨hj, ht.2⟩
  have hzt (t : ℝ) (ht : t ∈ uIcc τ b) :
      ‖∫ u in t..j, force u‖ ≤ K ∧ (H ≤ |t - τ| → ‖∫ u in t..j, force u‖ ≤ K * H) := by
    apply roughHard_impulse_bound hi hjs (hZb ht) hI htail
    rcases hside with ⟨hj, _, h₂⟩ | ⟨hj, _, h₂⟩
    · rw [uIcc_of_le (show τ ≤ b by linarith)] at ht
      exact Or.inl ⟨hj, ht.1⟩
    · rw [uIcc_of_ge (show b ≤ τ by linarith)] at ht
      exact Or.inr ⟨hj, ht.2⟩
  have hdist₀ : H ≤ |t₀ - τ| := by
    rcases hside with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩
    · exact (by linarith : H ≤ t₀ - τ).trans (le_abs_self _)
    · exact (by linarith : H ≤ -(t₀ - τ)).trans (neg_le_abs _)
  have hdistb : H ≤ |b - τ| := by
    rcases hside with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
    · exact (by linarith : H ≤ b - τ).trans (le_abs_self _)
    · exact (by linarith : H ≤ -(b - τ)).trans (neg_le_abs _)
  have hEnl (x y : ℝ) (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) :
      K * H * (|y - x| + 2) ≤ C ∧ Real.exp (|y - x| * (1 + L)) ≤ G := by
    have hh : |y - x| ≤ D := abs_le.mpr ⟨by dsimp [D]; linarith [hx.2, hy.1],
      by dsimp [D]; linarith [hx.1, hy.2]⟩
    exact ⟨mul_le_mul_of_nonneg_left (add_le_add_left hh 2) (by positivity),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh (by positivity))⟩
  have hPaHyp := roughHard_corrected_leg (τ := τ) hH hL hK (mul_nonneg hK hH)
    (P.restrict hPa) (U.restrict hPa) hPj (hi.neg.mono_set hPa)
    (fun t ht => hLip t (hPa ht))
    (fun t ht _ => by simpa only [intervalIntegral.integral_neg, norm_neg] using (hpt t ht).1)
    (fun t ht h => by simpa only [intervalIntegral.integral_neg, norm_neg] using (hpt t ht).2 h.le)
    (by
      change ‖P.x t₀ - U.x t₀‖ + ‖P.v t₀ + (∫ u in t₀..j, -force u) - U.v t₀‖ ≤ _
      rw [hxentry, hventry, sub_self, norm_zero, zero_add, add_sub_cancel_left,
        intervalIntegral.integral_neg, norm_neg]
      exact (hpt t₀ left_mem_uIcc).2 hdist₀)
  let I := ∫ u in τ..j, force u
  have hPaErr : ‖P.x τ - U.x τ‖ + ‖P.v τ - I - U.v τ‖ ≤ err := by
    obtain ⟨hc, hg⟩ := hEnl t₀ τ ht₀ hτ
    have hh := mul_le_mul (add_le_add_right hc _) hg (Real.exp_nonneg _) (by positivity : 0 ≤ K * H + C)
    exact (by
      simpa only [RoughLeg.restrict, intervalIntegral.integral_neg, ← sub_eq_add_neg, I]
        using hPaHyp : ‖P.x τ - U.x τ‖ + ‖P.v τ - I - U.v τ‖ ≤ _).trans hh
  have hVsplice : Z.v τ + I - V.v τ = P.v τ - I - U.v τ := by
    rw [hvlaunch, ← hvjump, two_smul]
    dsimp [I]
    abel
  have hZstart : ‖Z.x τ - V.x τ‖ + ‖Z.v τ + I - V.v τ‖ ≤ err + η := by
    rw [hxlaunch, hVsplice]
    have hh : ‖Z.x τ - U.x τ‖ ≤ ‖Z.x τ - P.x τ‖ + ‖P.x τ - U.x τ‖ := norm_sub_le_norm_sub_add_norm_sub ..
    linarith only [hh, hxjump, hPaErr]
  have hZcmp := roughHard_corrected_leg (τ := τ) hH hL hK (add_nonneg hErr hη)
    (Z.restrict hZb) (V.restrict hZb) hZj (hi.mono_set hZb)
    (fun t ht => hLip t (hZb ht)) (fun t ht _ => (hzt t ht).1)
    (fun t ht h => (hzt t ht).2 h.le) hZstart
  obtain ⟨hc, hg⟩ := hEnl τ b hτ hb
  have hZerr := hZcmp.trans (mul_le_mul (add_le_add_right hc _) hg (Real.exp_nonneg _)
    (by positivity : 0 ≤ err + η + C))
  have hlast := (hzt b right_mem_uIcc).2 hdistb
  have hvel : ‖Z.v b - V.v b‖ ≤ ‖Z.v b + (∫ t in b..j, force t) - V.v b‖ +
      ‖∫ t in b..j, force t‖ := by
    convert norm_sub_le (Z.v b + (∫ t in b..j, force t) - V.v b) (∫ t in b..j, force t) using 2
    abel
  change ‖Z.x b - V.x b‖ + ‖Z.v b - V.v b‖ ≤ (err + η + C) * G + K * H
  change ‖Z.x b - V.x b‖ + ‖Z.v b + (∫ t in b..j, force t) - V.v b‖ ≤
    (err + η + C) * G at hZerr
  linarith only [hZerr, hlast, hvel]

/-- The extended background characteristics give actual smooth legs
with the prescribed phase at their starting time. -/
noncomputable def RoughLeg.background (B : ExtendedBackground) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (-B.Tbar) B.T) (z : PhasePoint) :
    RoughLeg (Icc (-B.Tbar) B.T) B.EExt 0 := by
  let X (t : ℝ) := (B.Ψ t₀ t z).1
  let V (t : ℝ) := (B.Ψ t₀ t z).2
  have hV : ContinuousOn V (Icc (-B.Tbar) B.T) := B.hΨ_cont_vel t₀ ht₀ z
  have hi (a : ℝ) (ha : a ∈ Icc (-B.Tbar) B.T) (b : ℝ) (hb : b ∈ Icc (-B.Tbar) B.T) :
      IntervalIntegrable (fun s => B.EExt s (X s)) volume a b :=
    ((B.intervalIntegrable_EExt ht₀ ha z).symm.trans (B.intervalIntegrable_EExt ht₀ hb z))
  refine ⟨X, V, B.hΨ_cont_pos t₀ ht₀ z, hV, hi, ?_, ?_⟩
  · intro a ha b hb
    have h1 : X a - z.1 = ∫ s in t₀..a, V s := B.hΨ_ode_pos t₀ ht₀ a ha z
    have h2 : X b - z.1 = ∫ s in t₀..b, V s := B.hΨ_ode_pos t₀ ht₀ b hb z
    have hI := intervalIntegral.integral_interval_sub_left
      ((hV.mono (uIcc_subset_Icc ht₀ hb)).intervalIntegrable (μ := volume))
      ((hV.mono (uIcc_subset_Icc ht₀ ha)).intervalIntegrable (μ := volume))
    rw [← hI, ← h1, ← h2]
    abel
  · intro a ha b hb
    have h1 : V a - z.2 = ∫ s in t₀..a, B.EExt s (X s) := B.hΨ_ode_vel t₀ ht₀ a ha z
    have h2 : V b - z.2 = ∫ s in t₀..b, B.EExt s (X s) := B.hΨ_ode_vel t₀ ht₀ b hb z
    have hh := intervalIntegral.integral_interval_sub_left (hi t₀ ht₀ b hb) (hi t₀ ht₀ a ha)
    change V b - V a = ∫ s in a..b, B.EExt s (X s) + (0 : R3)
    simp only [add_zero]
    rw [← hh, ← h1, ← h2]
    abel

set_option maxHeartbeats 1000000 in
/-- The launch in `eq:outvelocity` evaluated by the background flow
itself, using the actual incoming and outgoing forced positions. -/
theorem roughHard_outvelocity_background (B : ExtendedBackground)
    {t₀ b τ j H η K : ℝ} {force : ℝ → R3}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (ht₀ : t₀ ∈ Icc (-B.Tbar) B.T) (hb : b ∈ Icc (-B.Tbar) B.T) (hτ : τ ∈ Icc (-B.Tbar) B.T)
    (hside : (j = τ + H ∧ j ≤ t₀ ∧ j ≤ b) ∨ (j = τ - H ∧ t₀ ≤ j ∧ b ≤ j))
    (hi : IntegrableOn force (Icc (-B.Tbar) B.T))
    (hI : ∫ u in Icc (-B.Tbar) B.T, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc (-B.Tbar) B.T | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (P : RoughLeg (Icc (-B.Tbar) B.T) B.EExt (fun t => -force t))
    (Z : RoughLeg (Icc (-B.Tbar) B.T) B.EExt force)
    (u : R3) (hxjump : ‖Z.x τ - P.x τ‖ ≤ η) (hvjump : Z.v τ - P.v τ = u) :
    let incoming := B.Ψ t₀ τ (P.x t₀, P.v t₀)
    let kick := u + (2 : ℝ) • ∫ t in τ..j, force t
    let outgoing := B.Ψ τ b (incoming.1, incoming.2 + kick)
    let D := B.T + B.Tbar
    let G := Real.exp (D * (1 + B.L0))
    ‖Z.x b - outgoing.1‖ + ‖Z.v b - outgoing.2‖ ≤
      ((K * H + K * H * (D + 2)) * G + η + K * H * (D + 2)) * G + K * H := by
  dsimp only
  let U := RoughLeg.background B ht₀ (P.x t₀, P.v t₀)
  let kick := u + (2 : ℝ) • ∫ t in τ..j, force t
  let V := RoughLeg.background B hτ (U.x τ, U.v τ + kick)
  have hlip (t : ℝ) (ht : t ∈ Icc (-B.Tbar) B.T) (x y : R3) :
      ‖B.EExt t x - B.EExt t y‖ ≤ B.L0 * ‖x - y‖ := by
    unfold ExtendedBackground.EExt
    split_ifs with h
    · rw [sub_self, norm_zero]; positivity [B.hL0]
    · exact B.hE_lip t ⟨le_of_not_gt h, ht.2⟩ x y
  have hxentry : U.x t₀ = P.x t₀ := by
    change (B.Ψ t₀ t₀ (P.x t₀, P.v t₀)).1 = _
    rw [B.hΨ_self]
  have hventry : U.v t₀ = P.v t₀ := by
    change (B.Ψ t₀ t₀ (P.x t₀, P.v t₀)).2 = _
    rw [B.hΨ_self]
  have hxlaunch : V.x τ = U.x τ := by
    change (B.Ψ τ τ (U.x τ, U.v τ + kick)).1 = _
    rw [B.hΨ_self]
  have hvlaunch : V.v τ = U.v τ + kick := by
    change (B.Ψ τ τ (U.x τ, U.v τ + kick)).2 = _
    rw [B.hΨ_self]
  simpa only [sub_neg_eq_add, V, U, RoughLeg.background, kick] using roughHard_outvelocity hH hη B.hL0 hK ht₀ hb hτ hside
    hi hI htail hlip P Z U V u hxentry hventry hxjump hvjump hxlaunch hvlaunch

end CoulombR3.Section2
