import NewtonI.Net.Secant

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup intervalB leafW
  le_leafW leafW_le norm_x_sub_le_leafW norm_u_sub_le_leafW
  leafW_continuousOn norm_uDeriv_sub_le uDeriv_intervalIntegrable_I v_intervalIntegrable_I
  leaf_stability
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

set_option maxHeartbeats 4000000 in
/-- **Stability on a leaf.**  Two test groups with the same field, index set, classes and
particle number, whose `B`-values on `[α, β]` are controlled by `Ca/a²`, and whose left-endpoint
records agree to `ab` in position and `b` in corrected velocity, remain within `C a b` in
position and `C b` in velocity throughout `[α, β]`, where `C` is `leafStabilityConst`. -/
theorem leaf_stability {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k)
    (hN : TG₁.N = TG₂.N) (hcls : TG₁.cls = TG₂.cls)
    (E : ℝ → R3 → R3) (hE₁ : ∀ i t, TG₁.F i t = E t (TG₁.x i t))
    (hE₂ : ∀ i t, TG₂.F i t = E t (TG₂.x i t))
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ TG₁.L₀ * ‖x - y‖)
    {a Ca b α β : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hCa : 0 ≤ Ca) (hb : 0 ≤ b)
    (hαβ : α ≤ β) (hlenI : β - α ≤ a)
    (hI₁ : Icc α β ⊆ TG₁.J) (hI₂ : Icc α β ⊆ TG₂.J)
    (hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca)
    (hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca)
    (hg₁ : ∀ i, ∀ t ∈ Icc α β, ‖TG₁.g i t‖ ≤ b)
    (hg₂ : ∀ i, ∀ t ∈ Icc α β, ‖TG₂.g i t‖ ≤ b)
    (hrecx : ∀ i, ‖TG₁.x i α - TG₂.x i α‖ ≤ a * b)
    (hrecu : ∀ i, ‖TG₁.u i α - TG₂.u i α‖ ≤ b) :
    (∀ i, ∀ t ∈ Icc α β, ‖TG₁.x i t - TG₂.x i t‖ ≤
        leafStabilityConst k Ca TG₁.L₀ * a * b) ∧
      (∀ i, ∀ t ∈ Icc α β, ‖TG₁.v i t - TG₂.v i t‖ ≤
        leafStabilityConst k Ca TG₁.L₀ * b) := by
  let W : ℝ → ℝ := fun t => leafW hk TG₁ TG₂ a t
  let C0 : ℝ := 8 * (k : ℝ) * Ca + TG₁.L₀
  let C1 : ℝ := C0 + 1
  have hC0nn : 0 ≤ C0 := by
    unfold C0
    have h1 : 0 ≤ 8 * (k : ℝ) * Ca := by positivity
    have h2 := TG₁.hL₀
    linarith
  have hC1pos : 0 < C1 := by
    unfold C1
    linarith
  have hWcont : ContinuousOn W (Icc α β) :=
    leafW_continuousOn hk TG₁ TG₂ a hI₁ hI₂
  have hαJ₁ : α ∈ TG₁.J := hI₁ ⟨le_rfl, hαβ⟩
  have hαJ₂ : α ∈ TG₂.J := hI₂ ⟨le_rfl, hαβ⟩
  have hW_integral_ineq : ∀ t ∈ Icc α β,
      W t ≤ 4 * b + (C1 / a) * ∫ s in α..t, W s := by
    intro t ht
    have hαt : α ≤ t := ht.1
    have htβ : t ≤ β := ht.2
    have hIt₁ : Icc α t ⊆ TG₁.J := (Icc_subset_Icc le_rfl htβ).trans hI₁
    have hIt₂ : Icc α t ⊆ TG₂.J := (Icc_subset_Icc le_rfl htβ).trans hI₂
    have hWint : IntervalIntegrable W volume α t := by
      have hcont : ContinuousOn W (Icc α t) := hWcont.mono (Icc_subset_Icc le_rfl htβ)
      exact hcont.intervalIntegrable_of_Icc hαt
    let Jint : ℝ := ∫ s in α..t, W s
    have hαJ₁t : α ∈ TG₁.J := hαJ₁
    have hαJ₂t : α ∈ TG₂.J := hαJ₂
    have htJ₁ : t ∈ TG₁.J := hI₁ ht
    have htJ₂ : t ∈ TG₂.J := hI₂ ht
    have hu_all : ∀ i, ‖TG₁.u i t - TG₂.u i t‖ ≤ b + (C0 / a) * Jint := by
      intro i
      have hu1 := TG₁.hu_int i α hαJ₁t t htJ₁
      have hu2 := TG₂.hu_int i α hαJ₂t t htJ₂
      have hu1' : TG₁.u i t - TG₁.u i α = ∫ s in α..t, TG₁.uDeriv i s := by
        simpa only [GroupSystem.uDeriv, GroupSystem.partners] using hu1
      have hu2' : TG₂.u i t - TG₂.u i α = ∫ s in α..t, TG₂.uDeriv i s := by
        simpa only [GroupSystem.uDeriv, GroupSystem.partners] using hu2
      have hint_u1 : IntervalIntegrable (TG₁.uDeriv i) volume α t :=
        uDeriv_intervalIntegrable_I TG₁ hαt hIt₁ i
      have hint_u2 : IntervalIntegrable (TG₂.uDeriv i) volume α t :=
        uDeriv_intervalIntegrable_I TG₂ hαt hIt₂ i
      have hdiff_int : (TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α) =
          ∫ s in α..t, (TG₁.uDeriv i s - TG₂.uDeriv i s) := by
        calc (TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α)
            = (TG₁.u i t - TG₁.u i α) - (TG₂.u i t - TG₂.u i α) := by abel
          _ = (∫ s in α..t, TG₁.uDeriv i s) - ∫ s in α..t, TG₂.uDeriv i s := by
              rw [hu1', hu2']
          _ = ∫ s in α..t, (TG₁.uDeriv i s - TG₂.uDeriv i s) :=
              (intervalIntegral.integral_sub hint_u1 hint_u2).symm
      have hpoint : ∀ s ∈ Icc α t,
          ‖TG₁.uDeriv i s - TG₂.uDeriv i s‖ ≤ (C0 / a) * W s := by
        intro s hs
        have hsI : s ∈ Icc α β := ⟨hs.1, le_trans hs.2 htβ⟩
        have h := norm_uDeriv_sub_le hk TG₁ TG₂ (congrArg Real.sqrt hN) hcls E hE₁ hE₂ hE_lip
          ha ha1 hCa hI₁ hI₂ hB₁ hB₂ hsI i
        have h1 : (8 * (k : ℝ) * Ca + TG₁.L₀) = C0 := by rfl
        have h2 : leafW hk TG₁ TG₂ a s = W s := rfl
        rw [h1, h2] at h
        have h3 : C0 * W s / a = (C0 / a) * W s := by ring
        rwa [h3] at h
      have hint_norm : IntervalIntegrable
          (fun s => ‖TG₁.uDeriv i s - TG₂.uDeriv i s‖) volume α t :=
        (hint_u1.sub hint_u2).norm
      have hInt_le : ∫ s in α..t, ‖TG₁.uDeriv i s - TG₂.uDeriv i s‖ ≤
          ∫ s in α..t, (C0 / a) * W s :=
        intervalIntegral.integral_mono_on hαt hint_norm (hWint.const_mul (C0 / a)) hpoint
      have hconst_int : ∫ s in α..t, (C0 / a) * W s = (C0 / a) * Jint := by
        rw [intervalIntegral.integral_const_mul]
      have hInt_norm := intervalIntegral.norm_integral_le_integral_norm hαt
        (f := fun s => TG₁.uDeriv i s - TG₂.uDeriv i s) (μ := volume)
      have hdecomp : TG₁.u i t - TG₂.u i t =
          ((TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α)) +
            (TG₁.u i α - TG₂.u i α) := by abel
      calc ‖TG₁.u i t - TG₂.u i t‖
          = ‖((TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α)) +
              (TG₁.u i α - TG₂.u i α)‖ := congrArg norm hdecomp
        _ ≤ ‖(TG₁.u i t - TG₂.u i t) - (TG₁.u i α - TG₂.u i α)‖ +
              ‖TG₁.u i α - TG₂.u i α‖ := norm_add_le _ _
        _ = ‖∫ s in α..t, (TG₁.uDeriv i s - TG₂.uDeriv i s)‖ +
              ‖TG₁.u i α - TG₂.u i α‖ := by rw [hdiff_int]
        _ ≤ (∫ s in α..t, ‖TG₁.uDeriv i s - TG₂.uDeriv i s‖) +
              ‖TG₁.u i α - TG₂.u i α‖ := add_le_add_left hInt_norm _
        _ ≤ (∫ s in α..t, (C0 / a) * W s) + ‖TG₁.u i α - TG₂.u i α‖ :=
              add_le_add_left hInt_le _
        _ = (C0 / a) * Jint + ‖TG₁.u i α - TG₂.u i α‖ := by rw [hconst_int]
        _ ≤ (C0 / a) * Jint + b := by
              have hrec := hrecu i
              linarith
        _ = b + (C0 / a) * Jint := by ring
    have hx_all : ∀ i, ‖TG₁.x i t - TG₂.x i t‖ / a ≤ 3 * b + Jint / a := by
      intro i
      have hx1 := TG₁.hx_int i α hαJ₁t t htJ₁
      have hx2 := TG₂.hx_int i α hαJ₂t t htJ₂
      have hint_v1 : IntervalIntegrable (TG₁.v i) volume α t :=
        v_intervalIntegrable_I TG₁ hαt hIt₁ i
      have hint_v2 : IntervalIntegrable (TG₂.v i) volume α t :=
        v_intervalIntegrable_I TG₂ hαt hIt₂ i
      have hdiff_int : (TG₁.x i t - TG₂.x i t) - (TG₁.x i α - TG₂.x i α) =
          ∫ s in α..t, (TG₁.v i s - TG₂.v i s) := by
        calc (TG₁.x i t - TG₂.x i t) - (TG₁.x i α - TG₂.x i α)
            = (TG₁.x i t - TG₁.x i α) - (TG₂.x i t - TG₂.x i α) := by abel
          _ = (∫ s in α..t, TG₁.v i s) - ∫ s in α..t, TG₂.v i s := by
              rw [hx1, hx2]
          _ = ∫ s in α..t, (TG₁.v i s - TG₂.v i s) :=
              (intervalIntegral.integral_sub hint_v1 hint_v2).symm
      have hpoint : ∀ s ∈ Icc α t,
          ‖TG₁.v i s - TG₂.v i s‖ ≤ W s + 2 * b := by
        intro s hs
        have hsI : s ∈ Icc α β := ⟨hs.1, le_trans hs.2 htβ⟩
        have hv1 := TG₁.hv_eq i s (hI₁ hsI)
        have hv2 := TG₂.hv_eq i s (hI₂ hsI)
        have hvEq : TG₁.v i s - TG₂.v i s =
            (TG₁.u i s - TG₂.u i s) + (TG₁.g i s - TG₂.g i s) := by
          rw [hv1, hv2]
          abel
        have hu := norm_u_sub_le_leafW hk TG₁ TG₂ ha s i
        have hg : ‖TG₁.g i s - TG₂.g i s‖ ≤ 2 * b := by
          have h1 := hg₁ i s hsI
          have h2 := hg₂ i s hsI
          calc ‖TG₁.g i s - TG₂.g i s‖ ≤ ‖TG₁.g i s‖ + ‖TG₂.g i s‖ := norm_sub_le _ _
            _ ≤ b + b := add_le_add h1 h2
            _ = 2 * b := by ring
        have hu' : ‖TG₁.u i s - TG₂.u i s‖ ≤ W s := by
          have hWdef : leafW hk TG₁ TG₂ a s = W s := rfl
          rwa [hWdef] at hu
        calc ‖TG₁.v i s - TG₂.v i s‖
            = ‖(TG₁.u i s - TG₂.u i s) + (TG₁.g i s - TG₂.g i s)‖ := by rw [hvEq]
          _ ≤ ‖TG₁.u i s - TG₂.u i s‖ + ‖TG₁.g i s - TG₂.g i s‖ := norm_add_le _ _
          _ ≤ W s + 2 * b := add_le_add hu' hg
      have hint_vdiff : IntervalIntegrable (fun s => TG₁.v i s - TG₂.v i s) volume α t :=
        hint_v1.sub hint_v2
      have hint_normv : IntervalIntegrable
          (fun s => ‖TG₁.v i s - TG₂.v i s‖) volume α t := hint_vdiff.norm
      have hint_W2b : IntervalIntegrable (fun s => W s + 2 * b) volume α t :=
        hWint.add intervalIntegrable_const
      have hInt_le : ∫ s in α..t, ‖TG₁.v i s - TG₂.v i s‖ ≤
          ∫ s in α..t, (W s + 2 * b) :=
        intervalIntegral.integral_mono_on hαt hint_normv hint_W2b hpoint
      have hIntW2b : ∫ s in α..t, (W s + 2 * b) = Jint + 2 * b * (t - α) := by
        rw [intervalIntegral.integral_add hWint intervalIntegrable_const,
          intervalIntegral.integral_const]
        ring
      have hInt_norm := intervalIntegral.norm_integral_le_integral_norm hαt
        (f := fun s => TG₁.v i s - TG₂.v i s) (μ := volume)
      have hdecomp : TG₁.x i t - TG₂.x i t =
          ((TG₁.x i t - TG₂.x i t) - (TG₁.x i α - TG₂.x i α)) +
            (TG₁.x i α - TG₂.x i α) := by abel
      have hxbound : ‖TG₁.x i t - TG₂.x i t‖ ≤
          a * b + Jint + 2 * b * (t - α) := by
        have htri : ‖TG₁.x i t - TG₂.x i t‖ ≤
            ‖(TG₁.x i t - TG₂.x i t) - (TG₁.x i α - TG₂.x i α)‖ +
              ‖TG₁.x i α - TG₂.x i α‖ := by
          conv_lhs => rw [hdecomp]
          exact norm_add_le _ _
        calc ‖TG₁.x i t - TG₂.x i t‖
            ≤ ‖∫ s in α..t, (TG₁.v i s - TG₂.v i s)‖ +
                ‖TG₁.x i α - TG₂.x i α‖ := by
              simpa [hdiff_int] using htri
          _ ≤ (∫ s in α..t, ‖TG₁.v i s - TG₂.v i s‖) +
                ‖TG₁.x i α - TG₂.x i α‖ := add_le_add_left hInt_norm _
          _ ≤ (∫ s in α..t, (W s + 2 * b)) + ‖TG₁.x i α - TG₂.x i α‖ :=
                add_le_add_left hInt_le _
          _ = Jint + 2 * b * (t - α) + ‖TG₁.x i α - TG₂.x i α‖ := by rw [hIntW2b]
          _ ≤ Jint + 2 * b * (t - α) + a * b := by
                have hrec := hrecx i
                linarith
          _ = a * b + Jint + 2 * b * (t - α) := by ring
      have hta : t - α ≤ a := by linarith [hlenI, htβ]
      have h2b : 2 * b * (t - α) ≤ 2 * b * a :=
        mul_le_mul_of_nonneg_left hta (by positivity)
      have hxbound' : ‖TG₁.x i t - TG₂.x i t‖ ≤ a * b + Jint + 2 * b * a := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hxbound' ha.le
      have heq : (a * b + Jint + 2 * b * a) / a = 3 * b + Jint / a := by
        field_simp [ne_of_gt ha]
        ring
      rwa [heq] at hdiv
    have hWle : W t ≤ 4 * b + (C1 / a) * Jint := by
      change leafW hk TG₁ TG₂ a t ≤ 4 * b + (C1 / a) * Jint
      apply leafW_le hk TG₁ TG₂ a t (4 * b + (C1 / a) * Jint)
      intro i
      have hx := hx_all i
      have hu := hu_all i
      have hsum : ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖ ≤
          (3 * b + Jint / a) + (b + (C0 / a) * Jint) := add_le_add hx hu
      have heq : (3 * b + Jint / a) + (b + (C0 / a) * Jint) =
          4 * b + (C1 / a) * Jint := by
        unfold C1
        field_simp [ne_of_gt ha]
        ring
      linarith
    rwa [show Jint = ∫ s in α..t, W s from rfl] at hWle
  have hW_bound : ∀ t ∈ Icc α β, W t ≤ 4 * b * Real.exp C1 := by
    intro t ht
    have hαt : α ≤ t := ht.1
    have hWint : IntervalIntegrable W volume α t := by
      have hcont : ContinuousOn W (Icc α t) :=
        hWcont.mono (Icc_subset_Icc le_rfl ht.2)
      exact hcont.intervalIntegrable_of_Icc hαt
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc α t, W s ≤ M := by
      have hcont : ContinuousOn W (Icc α t) :=
        hWcont.mono (Icc_subset_Icc le_rfl ht.2)
      have hbddImage : BddAbove (W '' Icc α t) := isCompact_Icc.bddAbove_image hcont
      refine ⟨max (sSup (W '' Icc α t)) 0, le_max_right _ _, ?_⟩
      intro s hs
      have hmem : W s ∈ W '' Icc α t := ⟨s, hs, rfl⟩
      exact (le_csSup hbddImage hmem).trans (le_max_left _ _)
    have hgron : ∀ s ∈ Icc α t, W s ≤ 4 * b + ∫ u in α..s, (C1 / a) * W u := by
      intro s hs
      have hsI : s ∈ Icc α β := ⟨hs.1, le_trans hs.2 ht.2⟩
      have h := hW_integral_ineq s hsI
      have hconst : (C1 / a) * ∫ u in α..s, W u = ∫ u in α..s, (C1 / a) * W u := by
        rw [intervalIntegral.integral_const_mul]
      rwa [hconst] at h
    have hw_nn : ∀ s ∈ Icc α t, 0 ≤ (C1 / a) := fun _ _ =>
      div_nonneg hC1pos.le ha.le
    have hWphi_int : IntervalIntegrable (fun s => (C1 / a) * W s) volume α t :=
      hWint.const_mul (C1 / a)
    have hA_nn : 0 ≤ 4 * b := by linarith
    have hgronwall := integral_gronwall (a := α) (b := t) hαt hA_nn
      (w := fun _ : ℝ => C1 / a) (φ := W) intervalIntegrable_const hw_nn hbdd hWphi_int hgron
    have htmem : t ∈ Icc α t := ⟨hαt, le_rfl⟩
    have hWt := hgronwall t htmem
    have hexp_le : Real.exp (∫ s in α..t, (C1 / a)) ≤ Real.exp C1 := by
      apply Real.exp_le_exp.mpr
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have hta : t - α ≤ a := by linarith [hlenI, ht.2]
      have hC1a_nn : 0 ≤ C1 / a := div_nonneg hC1pos.le ha.le
      calc (C1 / a) * (t - α) ≤ (C1 / a) * a := mul_le_mul_of_nonneg_left hta hC1a_nn
        _ = C1 := by field_simp [ne_of_gt ha]
    have hWt' : W t ≤ 4 * b * Real.exp C1 := by
      calc W t ≤ 4 * b * Real.exp (∫ s in α..t, (C1 / a)) := hWt
        _ ≤ 4 * b * Real.exp C1 := by
            exact mul_le_mul_of_nonneg_left hexp_le (by linarith)
    exact hWt'
  constructor
  · intro i t ht
    have hW := hW_bound t ht
    have hx := norm_x_sub_le_leafW hk TG₁ TG₂ ha t i
    have hxW : ‖TG₁.x i t - TG₂.x i t‖ ≤ a * W t := by simpa [W] using hx
    have hCge : 4 * Real.exp C1 ≤ leafStabilityConst k Ca TG₁.L₀ := by
      unfold leafStabilityConst
      have he : 8 * (k : ℝ) * Ca + TG₁.L₀ + 1 = C1 := by
        unfold C1 C0
        ring
      rw [← he]
      linarith [Real.exp_pos C1]
    calc ‖TG₁.x i t - TG₂.x i t‖
        ≤ a * W t := hxW
      _ ≤ a * (4 * b * Real.exp C1) := mul_le_mul_of_nonneg_left hW ha.le
      _ = (4 * Real.exp C1) * a * b := by ring
      _ ≤ leafStabilityConst k Ca TG₁.L₀ * a * b := by
          have h1 : 4 * Real.exp C1 * a ≤ leafStabilityConst k Ca TG₁.L₀ * a :=
            mul_le_mul_of_nonneg_right hCge ha.le
          exact mul_le_mul_of_nonneg_right h1 hb
  · intro i t ht
    have hW := hW_bound t ht
    have hu := norm_u_sub_le_leafW hk TG₁ TG₂ ha t i
    have huW : ‖TG₁.u i t - TG₂.u i t‖ ≤ W t := by simpa [W] using hu
    have hv1 := TG₁.hv_eq i t (hI₁ ht)
    have hv2 := TG₂.hv_eq i t (hI₂ ht)
    have hvEq : TG₁.v i t - TG₂.v i t =
        (TG₁.u i t - TG₂.u i t) + (TG₁.g i t - TG₂.g i t) := by
      rw [hv1, hv2]
      abel
    have hg : ‖TG₁.g i t - TG₂.g i t‖ ≤ 2 * b := by
      have h1 := hg₁ i t ht
      have h2 := hg₂ i t ht
      calc ‖TG₁.g i t - TG₂.g i t‖ ≤ ‖TG₁.g i t‖ + ‖TG₂.g i t‖ := norm_sub_le _ _
        _ ≤ b + b := add_le_add h1 h2
        _ = 2 * b := by ring
    have hCstab_eq : 4 * Real.exp C1 + 2 = leafStabilityConst k Ca TG₁.L₀ := by
      unfold leafStabilityConst
      have he : 8 * (k : ℝ) * Ca + TG₁.L₀ + 1 = C1 := by
        unfold C1 C0
        ring
      rw [← he]
    calc ‖TG₁.v i t - TG₂.v i t‖
        = ‖(TG₁.u i t - TG₂.u i t) + (TG₁.g i t - TG₂.g i t)‖ := by rw [hvEq]
      _ ≤ ‖TG₁.u i t - TG₂.u i t‖ + ‖TG₁.g i t - TG₂.g i t‖ := norm_add_le _ _
      _ ≤ W t + 2 * b := add_le_add huW hg
      _ ≤ 4 * b * Real.exp C1 + 2 * b := by linarith
      _ = (4 * Real.exp C1 + 2) * b := by ring
      _ = leafStabilityConst k Ca TG₁.L₀ * b := by rw [hCstab_eq]

end
end NewtonI.Net
