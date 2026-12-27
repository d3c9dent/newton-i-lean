import NewtonI.Net.Density

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup pairDensity intervalB
  le_intervalB inv_r_le_cuberoot_of_intervalB_bound secantKernel_le_of_intervalB_bound leafW
  le_leafW leafW_le leafW_nonneg norm_x_sub_le_leafW
  norm_u_sub_le_leafW leafW_continuousOn norm_uDeriv_sub_le uDeriv_intervalIntegrable_I
  v_intervalIntegrable_I
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

lemma inv_r_le_cuberoot_of_intervalB_bound {k : ℕ} (TG : TestGroup k)
    {a Ca α β : ℝ} (ha : 0 < a) (hCa : 0 ≤ Ca)
    (hI : Icc α β ⊆ TG.J)
    (hB : a ^ 2 * intervalB TG.toGroupSystem α β ≤ Ca)
    {t : ℝ} (ht : t ∈ Icc α β) {i j : Fin k} (hsim : TG.sim i j) :
    (TG.r i j t)⁻¹ ≤ (TG.Z * Ca / a ^ 2) ^ ((1 : ℝ) / 3) := by
  have hle := le_intervalB TG.toGroupSystem hI ht
  have hterm_le_pair : (TG.Z * TG.r i j t ^ 3)⁻¹ ≤ pairDensity TG.toGroupSystem t := by
    unfold pairDensity
    have hinner : (TG.Z * TG.r i j t ^ 3)⁻¹ ≤
        ∑ j' ∈ TG.partners i, (TG.Z * TG.r i j' t ^ 3)⁻¹ := by
      refine Finset.single_le_sum (f := fun j' => (TG.Z * TG.r i j' t ^ 3)⁻¹) ?_
        ((TG.mem_partners).mpr hsim)
      intro j' hj'
      have hsim' := (TG.mem_partners).mp hj'
      exact inv_nonneg.mpr (mul_pos TG.hZ
        (pow_pos (TG.hsep i j' hsim'.1 hsim'.2 t (hI ht)) 3)).le
    have houter : (∑ j' ∈ TG.partners i, (TG.Z * TG.r i j' t ^ 3)⁻¹) ≤
        ∑ i' : Fin k, ∑ j' ∈ TG.partners i', (TG.Z * TG.r i' j' t ^ 3)⁻¹ := by
      refine Finset.single_le_sum (f := fun i' =>
        ∑ j' ∈ TG.partners i', (TG.Z * TG.r i' j' t ^ 3)⁻¹) ?_ (Finset.mem_univ i)
      intro i' _
      refine Finset.sum_nonneg fun j' hj' => ?_
      have hsim' := (TG.mem_partners).mp hj'
      exact inv_nonneg.mpr (mul_pos TG.hZ
        (pow_pos (TG.hsep i' j' hsim'.1 hsim'.2 t (hI ht)) 3)).le
    exact hinner.trans houter
  have hB_div : intervalB TG.toGroupSystem α β ≤ Ca / a ^ 2 := by
    rw [le_div_iff₀ (pow_pos ha 2)]
    nlinarith [hB]
  have hpair_le : (TG.Z * TG.r i j t ^ 3)⁻¹ ≤ Ca / a ^ 2 := by
    have hL0 := TG.hL₀
    have hle2 : pairDensity TG.toGroupSystem t ≤ intervalB TG.toGroupSystem α β := by linarith
    exact hterm_le_pair.trans (hle2.trans hB_div)
  have hC : 0 ≤ TG.Z * Ca / a ^ 2 :=
    div_nonneg (mul_nonneg TG.hZ.le hCa) (sq_nonneg a)
  apply inv_le_cuberoot_of_cube_le hC
  have hmul := mul_le_mul_of_nonneg_left hpair_le TG.hZ.le
  have hleft : TG.Z * (TG.Z * TG.r i j t ^ 3)⁻¹ = (TG.r i j t)⁻¹ ^ 3 := by
    have hr := TG.hsep i j hsim.1 hsim.2 t (hI ht)
    field_simp [ne_of_gt TG.hZ, ne_of_gt hr]
  have hright : TG.Z * (Ca / a ^ 2) = TG.Z * Ca / a ^ 2 := by ring
  rwa [hleft, hright] at hmul

lemma secantKernel_le_of_intervalB_bound {k : ℕ} (TG₁ TG₂ : TestGroup k)
    (hN : TG₁.Z = TG₂.Z) {a Ca α β : ℝ} (ha : 0 < a) (hCa : 0 ≤ Ca)
    (hI₁ : Icc α β ⊆ TG₁.J) (hI₂ : Icc α β ⊆ TG₂.J)
    (hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca)
    (hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca)
    {t : ℝ} (ht : t ∈ Icc α β) {i j : Fin k}
    (hsim₁ : TG₁.sim i j) (hsim₂ : TG₂.sim i j) :
    secantKernel 2 TG₁.Z (TG₁.r i j t) (TG₂.r i j t) ≤ 4 * Ca / a ^ 2 := by
  let M : ℝ := (TG₁.Z * Ca / a ^ 2) ^ ((1 : ℝ) / 3)
  have hC : 0 ≤ TG₁.Z * Ca / a ^ 2 :=
    div_nonneg (mul_nonneg TG₁.hZ.le hCa) (sq_nonneg a)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg hC _
  have hx : (TG₁.r i j t)⁻¹ ≤ M :=
    inv_r_le_cuberoot_of_intervalB_bound TG₁ ha hCa hI₁ hB₁ ht hsim₁
  have hy₂ : (TG₂.r i j t)⁻¹ ≤ (TG₂.Z * Ca / a ^ 2) ^ ((1 : ℝ) / 3) :=
    inv_r_le_cuberoot_of_intervalB_bound TG₂ ha hCa hI₂ hB₂ ht hsim₂
  have hy : (TG₂.r i j t)⁻¹ ≤ M := by
    rwa [← hN] at hy₂
  have hr₁ : 0 < TG₁.r i j t := TG₁.hsep i j hsim₁.1 hsim₁.2 t (hI₁ ht)
  have hr₂ : 0 < TG₂.r i j t := TG₂.hsep i j hsim₂.1 hsim₂.2 t (hI₂ ht)
  have hsec := secantKernel_le_of_inv_le (N := TG₁.Z) (M := M)
    TG₁.hZ hr₁ hr₂ hx hy hM_nn
  have hM3 : M ^ 3 = TG₁.Z * Ca / a ^ 2 := rpow_third_cube hC
  rw [hM3] at hsec
  have hsimp : 4 * (TG₁.Z * Ca / a ^ 2) / TG₁.Z = 4 * Ca / a ^ 2 := by
    field_simp [ne_of_gt TG₁.hZ]
  rwa [hsimp] at hsec

/-- The weighted `C¹` distance used on a leaf:
`W(t) = max_i (|x_i(t)-x̃_i(t)|/a + |u_i(t)-ũ_i(t)|)`. -/
noncomputable def leafW {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) (a t : ℝ) : ℝ :=
  Finset.univ.sup' (⟨⟨0, hk⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k)).Nonempty)
    (fun i => ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖)

lemma le_leafW {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) (a t : ℝ) (i : Fin k) :
    ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖ ≤
      leafW hk TG₁ TG₂ a t := by
  unfold leafW
  exact Finset.le_sup' (s := Finset.univ)
    (f := fun i : Fin k => ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖)
    (Finset.mem_univ i)

lemma leafW_le {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) (a t C : ℝ)
    (h : ∀ i : Fin k,
      ‖TG₁.x i t - TG₂.x i t‖ / a + ‖TG₁.u i t - TG₂.u i t‖ ≤ C) :
    leafW hk TG₁ TG₂ a t ≤ C := by
  unfold leafW
  exact Finset.sup'_le _ _ fun i _ => h i

lemma leafW_nonneg {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) {a : ℝ} (ha : 0 < a)
    (t : ℝ) : 0 ≤ leafW hk TG₁ TG₂ a t := by
  have h := le_leafW hk TG₁ TG₂ a t ⟨0, hk⟩
  have h0 : 0 ≤ ‖TG₁.x (⟨0, hk⟩ : Fin k) t - TG₂.x (⟨0, hk⟩ : Fin k) t‖ / a +
      ‖TG₁.u (⟨0, hk⟩ : Fin k) t - TG₂.u (⟨0, hk⟩ : Fin k) t‖ := by
    exact add_nonneg (div_nonneg (norm_nonneg _) ha.le) (norm_nonneg _)
  linarith

lemma norm_x_sub_le_leafW {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (i : Fin k) :
    ‖TG₁.x i t - TG₂.x i t‖ ≤ a * leafW hk TG₁ TG₂ a t := by
  have h := le_leafW hk TG₁ TG₂ a t i
  have hxdiv : ‖TG₁.x i t - TG₂.x i t‖ / a ≤ leafW hk TG₁ TG₂ a t := by
    have hnn : 0 ≤ ‖TG₁.u i t - TG₂.u i t‖ := norm_nonneg _
    linarith
  have h' := (div_le_iff₀ ha).mp hxdiv
  rwa [mul_comm] at h'

lemma norm_u_sub_le_leafW {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (i : Fin k) :
    ‖TG₁.u i t - TG₂.u i t‖ ≤ leafW hk TG₁ TG₂ a t := by
  have h := le_leafW hk TG₁ TG₂ a t i
  have hnn : 0 ≤ ‖TG₁.x i t - TG₂.x i t‖ / a := div_nonneg (norm_nonneg _) ha.le
  linarith

lemma leafW_continuousOn {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k) (a : ℝ)
    {α β : ℝ} (hI₁ : Icc α β ⊆ TG₁.J) (hI₂ : Icc α β ⊆ TG₂.J) :
    ContinuousOn (leafW hk TG₁ TG₂ a) (Icc α β) := by
  unfold leafW
  refine ContinuousOn.finset_sup'_apply (s := Finset.univ)
    (hne := ⟨⟨0, hk⟩, Finset.mem_univ _⟩) ?_
  intro i _
  have hx : ContinuousOn (fun t => TG₁.x i t - TG₂.x i t) (Icc α β) :=
    ((TG₁.hx_cont i).mono hI₁).sub ((TG₂.hx_cont i).mono hI₂)
  have hu : ContinuousOn (fun t => TG₁.u i t - TG₂.u i t) (Icc α β) :=
    ((TG₁.hu_cont i).mono hI₁).sub ((TG₂.hu_cont i).mono hI₂)
  exact (hx.norm.div_const a).add hu.norm

lemma norm_uDeriv_sub_le {k : ℕ} (hk : 0 < k) (TG₁ TG₂ : TestGroup k)
    (hN : TG₁.Z = TG₂.Z) (hcls : TG₁.cls = TG₂.cls)
    (E : ℝ → R3 → R3) (hE₁ : ∀ i t, TG₁.F i t = E t (TG₁.x i t))
    (hE₂ : ∀ i t, TG₂.F i t = E t (TG₂.x i t))
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ TG₁.L₀ * ‖x - y‖)
    {a Ca α β : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hCa : 0 ≤ Ca)
    (hI₁ : Icc α β ⊆ TG₁.J) (hI₂ : Icc α β ⊆ TG₂.J)
    (hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca)
    (hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca)
    {t : ℝ} (ht : t ∈ Icc α β) (i : Fin k) :
    ‖TG₁.uDeriv i t - TG₂.uDeriv i t‖ ≤
      (8 * (k : ℝ) * Ca + TG₁.L₀) * leafW hk TG₁ TG₂ a t / a := by
  let W : ℝ := leafW hk TG₁ TG₂ a t
  change ‖TG₁.uDeriv i t - TG₂.uDeriv i t‖ ≤
    (8 * (k : ℝ) * Ca + TG₁.L₀) * W / a
  have hWnn : 0 ≤ W := leafW_nonneg hk TG₁ TG₂ ha t
  have hdiff : TG₁.uDeriv i t - TG₂.uDeriv i t =
      ∑ j ∈ TG₁.partners i,
        (-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t)) +
        (E t (TG₁.x i t) - E t (TG₂.x i t)) := by
    have hp2 : TG₂.partners i = TG₁.partners i := by
      ext j
      rw [GroupSystem.mem_partners, GroupSystem.mem_partners]
      simp [GroupSystem.sim, hcls]
    simp only [GroupSystem.uDeriv]
    unfold GroupSystem.Z at *
    rw [← hN, hp2]
    simp only [hE₁, hE₂, TG₁.hB_zero i t, TG₂.hB_zero i t, add_zero]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub]
    abel
  have hterm : ∀ j ∈ TG₁.partners i,
      ‖(-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
        coulombK (TG₂.x i t - TG₂.x j t))‖ ≤ 8 * Ca * W / a := by
    intro j hj
    have hsim₁ : TG₁.sim i j := (TG₁.mem_partners).mp hj
    have hsim₂ : TG₂.sim i j := by
      rcases hsim₁ with ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      simpa [hcls] using h1
    have hsec := secantKernel_le_of_intervalB_bound TG₁ TG₂ hN ha hCa hI₁ hI₂
      hB₁ hB₂ ht hsim₁ hsim₂
    have hy1 : TG₁.x i t - TG₁.x j t ≠ 0 := by
      intro h0
      have hpos := TG₁.hsep i j hsim₁.1 hsim₁.2 t (hI₁ ht)
      rw [h0, norm_zero] at hpos
      linarith
    have hy2 : TG₂.x i t - TG₂.x j t ≠ 0 := by
      intro h0
      have hpos := TG₂.hsep i j hsim₂.1 hsim₂.2 t (hI₂ ht)
      rw [h0, norm_zero] at hpos
      linarith
    have hn := norm_coulombK_sub_le TG₁.hZ hy1 hy2
    have hdist : ‖(TG₁.x i t - TG₁.x j t) - (TG₂.x i t - TG₂.x j t)‖ ≤ 2 * a * W := by
      have hxi : ‖TG₁.x i t - TG₂.x i t‖ ≤ a * W :=
        norm_x_sub_le_leafW hk TG₁ TG₂ ha t i
      have hxj : ‖TG₁.x j t - TG₂.x j t‖ ≤ a * W :=
        norm_x_sub_le_leafW hk TG₁ TG₂ ha t j
      have hEq : (TG₁.x i t - TG₁.x j t) - (TG₂.x i t - TG₂.x j t) =
          (TG₁.x i t - TG₂.x i t) - (TG₁.x j t - TG₂.x j t) := by abel
      rw [hEq]
      calc ‖(TG₁.x i t - TG₂.x i t) - (TG₁.x j t - TG₂.x j t)‖
          ≤ ‖TG₁.x i t - TG₂.x i t‖ + ‖TG₁.x j t - TG₂.x j t‖ := norm_sub_le _ _
        _ ≤ a * W + a * W := add_le_add hxi hxj
        _ = 2 * a * W := by ring
    calc ‖(-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖
        ≤ secantKernel 2 TG₁.Z (TG₁.r i j t) (TG₂.r i j t) *
            ‖(TG₁.x i t - TG₁.x j t) - (TG₂.x i t - TG₂.x j t)‖ := by
          simpa [GroupSystem.r, neg_smul] using hn
      _ ≤ (4 * Ca / a ^ 2) * (2 * a * W) := by
          refine mul_le_mul hsec hdist (norm_nonneg _) ?_
          exact div_nonneg (mul_nonneg (by norm_num) hCa) (by positivity)
      _ = 8 * Ca * W / a := by
          field_simp [ne_of_gt ha]
          ring
  have hsum_bound : ‖∑ j ∈ TG₁.partners i,
        (-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖ ≤ 8 * (k : ℝ) * Ca * W / a := by
    have h1 : ‖∑ j ∈ TG₁.partners i,
        (-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖ ≤
        ∑ j ∈ TG₁.partners i, ‖(-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖ := norm_sum_le _ _
    have h2 : (∑ j ∈ TG₁.partners i, ‖(-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖) ≤
        ∑ _j ∈ TG₁.partners i, (8 * Ca * W / a) :=
      Finset.sum_le_sum hterm
    have h3 : (∑ _j ∈ TG₁.partners i, (8 * Ca * W / a)) =
        ((TG₁.partners i).card : ℝ) * (8 * Ca * W / a) := by simp
    have hcard : ((TG₁.partners i).card : ℝ) ≤ (k : ℝ) := by
      have h1' : (TG₁.partners i).card ≤ k := by
        calc (TG₁.partners i).card ≤ (Finset.univ : Finset (Fin k)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = k := by simp
      exact_mod_cast h1'
    have hconst_nn : 0 ≤ 8 * Ca * W / a := by positivity
    calc ‖∑ j ∈ TG₁.partners i,
          (-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
            coulombK (TG₂.x i t - TG₂.x j t))‖
        ≤ ∑ j ∈ TG₁.partners i, ‖(-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
            coulombK (TG₂.x i t - TG₂.x j t))‖ := h1
      _ ≤ ∑ _j ∈ TG₁.partners i, (8 * Ca * W / a) := h2
      _ = ((TG₁.partners i).card : ℝ) * (8 * Ca * W / a) := h3
      _ ≤ (k : ℝ) * (8 * Ca * W / a) :=
          mul_le_mul_of_nonneg_right hcard hconst_nn
      _ = 8 * (k : ℝ) * Ca * W / a := by ring
  have hE_bound : ‖E t (TG₁.x i t) - E t (TG₂.x i t)‖ ≤ TG₁.L₀ * W / a := by
    have hle := hE_lip t (TG₁.x i t) (TG₂.x i t)
    have hx := norm_x_sub_le_leafW hk TG₁ TG₂ ha t i
    have hL0 := TG₁.hL₀
    have haW : a * W ≤ W / a := by
      rw [le_div_iff₀ ha]
      have haa : a * a ≤ 1 := by nlinarith [ha1, ha.le]
      nlinarith [mul_le_mul_of_nonneg_right haa hWnn]
    calc ‖E t (TG₁.x i t) - E t (TG₂.x i t)‖
        ≤ TG₁.L₀ * ‖TG₁.x i t - TG₂.x i t‖ := hle
      _ ≤ TG₁.L₀ * (a * W) := mul_le_mul_of_nonneg_left hx hL0
      _ ≤ TG₁.L₀ * (W / a) := mul_le_mul_of_nonneg_left haW hL0
      _ = TG₁.L₀ * W / a := by ring
  rw [hdiff]
  calc ‖(∑ j ∈ TG₁.partners i,
        (-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))) +
        (E t (TG₁.x i t) - E t (TG₂.x i t))‖
      ≤ ‖∑ j ∈ TG₁.partners i,
        (-TG₁.Z⁻¹) • (coulombK (TG₁.x i t - TG₁.x j t) -
          coulombK (TG₂.x i t - TG₂.x j t))‖ +
        ‖E t (TG₁.x i t) - E t (TG₂.x i t)‖ := norm_add_le _ _
    _ ≤ 8 * (k : ℝ) * Ca * W / a + TG₁.L₀ * W / a := add_le_add hsum_bound hE_bound
    _ = (8 * (k : ℝ) * Ca + TG₁.L₀) * W / a := by ring

lemma uDeriv_intervalIntegrable_I {k : ℕ} (TG : TestGroup k) {α β : ℝ}
    (hαβ : α ≤ β) (hI : Icc α β ⊆ TG.J) (i : Fin k) :
    IntervalIntegrable (TG.uDeriv i) volume α β := by
  have h := TG.uDeriv_intervalIntegrable i
  have hI' : Icc α β ⊆ Icc TG.t₀ TG.t₁ := by simpa [GroupSystem.J] using hI
  refine h.mono_set ?_
  rw [uIcc_of_le hαβ, uIcc_of_le TG.ht]
  exact hI'

lemma v_intervalIntegrable_I {k : ℕ} (TG : TestGroup k) {α β : ℝ}
    (hαβ : α ≤ β) (hI : Icc α β ⊆ TG.J) (i : Fin k) :
    IntervalIntegrable (TG.v i) volume α β := by
  have hcont : ContinuousOn (TG.v i) (Icc α β) := (TG.hv_cont i).mono hI
  exact hcont.intervalIntegrable_of_Icc hαβ

end
end NewtonI.Net
