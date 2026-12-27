import NewtonI.Net.System

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup pairDensity pairDensity_continuousOn
  intervalB bddAbove_pairDensity_image le_intervalB intervalB_le
  intervalB_mono intervalB_nonneg pairDensity_le_of_each_le exists_pair_of_intervalB_bad
  badDyadicInterval goodDyadicInterval dyadInterval_subset_J badDyadicInterval_exists_pair
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

/-! ### The interval quantity `B(I)` from \eqref{eq:steps} -/

/-- Ordered-pair version of the singular density
`∑_{i~j} 1/(N r_{ij}(t)³)`.  Each unordered interacting pair is counted twice, which only
affects absolute constants. -/
noncomputable def pairDensity {k : ℕ} (S : GroupSystem k) (t : ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ S.partners i, (S.Z * S.r i j t ^ 3)⁻¹

lemma pairDensity_continuousOn {k : ℕ} (S : GroupSystem k) :
    ContinuousOn (pairDensity S) S.J := by
  unfold pairDensity
  refine continuousOn_finset_sum_real Finset.univ fun i _ => ?_
  refine continuousOn_finset_sum_real (S.partners i) fun j hj => ?_
  have hsim : S.sim i j := (S.mem_partners).mp hj
  have hr : ContinuousOn (fun t => S.r i j t ^ 3) S.J :=
    (((S.hx_cont i).sub (S.hx_cont j)).norm).pow 3
  have hne : ∀ t ∈ S.J, S.Z * S.r i j t ^ 3 ≠ 0 := by
    intro t ht
    exact ne_of_gt (mul_pos S.hZ (pow_pos (S.hsep i j hsim.1 hsim.2 t ht) 3))
  exact (continuousOn_const.mul hr).inv₀ hne

/-- The quantity `B(I) = 1 + L₀ + sup_{t ∈ I} ∑_{i~j} (N r_{ij}(t)³)⁻¹` of \eqref{eq:steps},
for the interval with endpoints `a ≤ b`. -/
noncomputable def intervalB {k : ℕ} (S : GroupSystem k) (a b : ℝ) : ℝ :=
  1 + S.L₀ + sSup ((fun t => pairDensity S t) '' Icc a b)

lemma bddAbove_pairDensity_image {k : ℕ} (S : GroupSystem k) {a b : ℝ}
    (hsub : Icc a b ⊆ S.J) :
    BddAbove ((fun t => pairDensity S t) '' Icc a b) :=
  isCompact_Icc.bddAbove_image ((pairDensity_continuousOn S).mono hsub)

lemma le_intervalB {k : ℕ} (S : GroupSystem k) {a b t : ℝ}
    (hsub : Icc a b ⊆ S.J) (ht : t ∈ Icc a b) :
    1 + S.L₀ + pairDensity S t ≤ intervalB S a b := by
  have hmem : pairDensity S t ∈ (fun t => pairDensity S t) '' Icc a b := ⟨t, ht, rfl⟩
  have hle : pairDensity S t ≤ sSup ((fun t => pairDensity S t) '' Icc a b) :=
    le_csSup (bddAbove_pairDensity_image S hsub) hmem
  unfold intervalB
  linarith

lemma intervalB_le {k : ℕ} (S : GroupSystem k) {a b M : ℝ} (hab : a ≤ b)
    (_hsub : Icc a b ⊆ S.J) (hM : ∀ t ∈ Icc a b, pairDensity S t ≤ M) :
    intervalB S a b ≤ 1 + S.L₀ + M := by
  have hne : ((fun t => pairDensity S t) '' Icc a b).Nonempty :=
    ⟨pairDensity S a, a, ⟨le_rfl, hab⟩, rfl⟩
  have hcs : sSup ((fun t => pairDensity S t) '' Icc a b) ≤ M := by
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hM t ht
  unfold intervalB
  linarith

lemma intervalB_mono {k : ℕ} (S : GroupSystem k) {a b c d : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc c d) (hJ : Icc c d ⊆ S.J) :
    intervalB S a b ≤ intervalB S c d := by
  have hne : ((fun t => pairDensity S t) '' Icc a b).Nonempty :=
    ⟨pairDensity S a, a, ⟨le_rfl, hab⟩, rfl⟩
  have hsup : sSup ((fun t => pairDensity S t) '' Icc a b) ≤
      sSup ((fun t => pairDensity S t) '' Icc c d) :=
    csSup_le_csSup (bddAbove_pairDensity_image S hJ) hne (Set.image_mono hsub)
  unfold intervalB
  linarith

lemma intervalB_nonneg {k : ℕ} (S : GroupSystem k) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ S.J) :
    0 ≤ intervalB S a b := by
  have hle := le_intervalB S hsub (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
  have hpair : 0 ≤ pairDensity S a := by
    unfold pairDensity
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
    have hs := (S.mem_partners).mp hj
    have hpos : 0 < S.Z * S.r i j a ^ 3 :=
      mul_pos S.hZ (pow_pos (S.hsep i j hs.1 hs.2 a (hsub ⟨le_rfl, hab⟩)) 3)
    exact inv_nonneg.mpr hpos.le
  linarith [hle, S.hL₀, hpair]

lemma pairDensity_le_of_each_le {k : ℕ} (S : GroupSystem k) {t c : ℝ} (hc : 0 ≤ c)
    (hterm : ∀ i j, S.sim i j → (S.Z * S.r i j t ^ 3)⁻¹ ≤ c) :
    pairDensity S t ≤ (k : ℝ) ^ 2 * c := by
  unfold pairDensity
  calc ∑ i : Fin k, ∑ j ∈ S.partners i, (S.Z * S.r i j t ^ 3)⁻¹
      ≤ ∑ i : Fin k, ∑ j ∈ S.partners i, c := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact hterm i j ((S.mem_partners).mp hj)
    _ = (∑ i : Fin k, ((S.partners i).card : ℝ)) * c := by
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_mul]
    _ ≤ (k : ℝ) ^ 2 * c := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        have hcard : ∀ i : Fin k, ((S.partners i).card : ℝ) ≤ (k : ℝ) := by
          intro i
          have h1 : (S.partners i).card ≤ k := by
            calc (S.partners i).card ≤ (Finset.univ : Finset (Fin k)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = k := by simp
          exact_mod_cast h1
        calc ∑ i : Fin k, ((S.partners i).card : ℝ) ≤ ∑ _i : Fin k, (k : ℝ) :=
              Finset.sum_le_sum fun i _ => hcard i
          _ = (k : ℝ) * (k : ℝ) := by simp
          _ = (k : ℝ) ^ 2 := by ring

lemma exists_pair_of_intervalB_bad {k : ℕ} (S : GroupSystem k) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ S.J)
    (hbase : (b - a) ^ 2 * (1 + S.L₀) ≤ 1 / 2)
    (hbad : 1 < (b - a) ^ 2 * intervalB S a b) :
    ∃ (i j : Fin k) (t : ℝ), S.sim i j ∧ t ∈ Icc a b ∧
      S.r i j t < (2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.Z) ^ ((1 : ℝ) / 3) := by
  set X : Set ℝ := (fun t => pairDensity S t) '' Icc a b
  have hbad' : 1 < (b - a) ^ 2 * (1 + S.L₀ + sSup X) := by
    simpa [intervalB, X] using hbad
  have hne : b - a ≠ 0 := by
    intro h0
    rw [h0] at hbad'
    norm_num at hbad'
  have hsq : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero hne
  have hmul : (1 : ℝ) / 2 < (b - a) ^ 2 * sSup X := by
    nlinarith [hbad', hbase]
  have hsup_gt : 1 / (2 * (b - a) ^ 2) < sSup X := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (b - a) ^ 2)]
    nlinarith [hmul]
  have hneX : X.Nonempty := ⟨pairDensity S a, a, ⟨le_rfl, hab⟩, rfl⟩
  have hbddX : BddAbove X := bddAbove_pairDensity_image S hsub
  obtain ⟨y, hyX, hylt⟩ := (lt_csSup_iff hbddX hneX).mp hsup_gt
  rcases hyX with ⟨t, ht, rfl⟩
  have hPgt : 1 / (2 * (b - a) ^ 2) < pairDensity S t := hylt
  have hPpos : 0 < pairDensity S t := lt_trans (by positivity) hPgt
  have hk_ne : k ≠ 0 := by
    intro hk0
    subst hk0
    simp [pairDensity] at hPpos
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk_ne
  let c : ℝ := 1 / (2 * (k : ℝ) ^ 2 * (b - a) ^ 2)
  have hcpos : 0 < c := by positivity
  have hfacexists : ∃ (i j : Fin k) (t : ℝ), S.sim i j ∧ t ∈ Icc a b ∧
      c < (S.Z * S.r i j t ^ 3)⁻¹ := by
    by_contra hno
    push Not at hno
    have hle : pairDensity S t ≤ (k : ℝ) ^ 2 * c :=
      pairDensity_le_of_each_le S (by positivity) fun i j hij => hno i j t hij ht
    have hc_eq : (k : ℝ) ^ 2 * c = 1 / (2 * (b - a) ^ 2) := by
      simp only [c]
      field_simp [hkR, ne_of_gt hsq]
    have : pairDensity S t ≤ 1 / (2 * (b - a) ^ 2) := by
      calc pairDensity S t ≤ (k : ℝ) ^ 2 * c := hle
        _ = 1 / (2 * (b - a) ^ 2) := hc_eq
    linarith
  obtain ⟨i, j, t, hsim, ht, hterm⟩ := hfacexists
  have hrpos : 0 < S.r i j t := S.hsep i j hsim.1 hsim.2 t (hsub ht)
  have hApos : 0 < S.Z * S.r i j t ^ 3 :=
    mul_pos S.hZ (pow_pos hrpos 3)
  have hA_lt : S.Z * S.r i j t ^ 3 < c⁻¹ :=
    (lt_inv_comm₀ hcpos hApos).mp hterm
  have hc_inv : c⁻¹ = 2 * (k : ℝ) ^ 2 * (b - a) ^ 2 := by
    simp only [c]
    field_simp [hkR, ne_of_gt hsq]
  refine ⟨i, j, t, hsim, ht, ?_⟩
  by_contra hge
  push Not at hge
  have hc_nonneg : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2 * (b - a) ^ 2 := by positivity
  have hp_nonneg : 0 ≤ (2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.Z) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (div_nonneg hc_nonneg S.hZ.le) _
  have hr3_ge : ((2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.Z) ^ ((1 : ℝ) / 3)) ^ 3 ≤
      S.r i j t ^ 3 := pow_le_pow_left₀ hp_nonneg hge 3
  have hp3 : ((2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.Z) ^ ((1 : ℝ) / 3)) ^ 3 =
      2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.Z := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hc_nonneg S.hZ.le)]
    norm_num
  have hNp3 : S.Z * ((2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.Z) ^ ((1 : ℝ) / 3)) ^ 3 =
      2 * (k : ℝ) ^ 2 * (b - a) ^ 2 := by
    rw [hp3]
    field_simp [ne_of_gt S.hZ]
  have hNle : S.Z * ((2 * (k : ℝ) ^ 2 * (b - a) ^ 2 / S.Z) ^ ((1 : ℝ) / 3)) ^ 3 ≤
      S.Z * S.r i j t ^ 3 :=
    mul_le_mul_of_nonneg_left hr3_ge S.hZ.le
  rw [hNp3] at hNle
  rw [hc_inv] at hA_lt
  linarith

/-- The interval `[dyadicLeft, dyadicRight]` is bad at level `m` index `j` if its `B`-value
fails the second leaf condition \eqref{eq:steps} with threshold `1`. -/
noncomputable def badDyadicInterval {k : ℕ} (TG : TestGroup k) (m j : ℕ) : Prop :=
  (1 : ℝ) < (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
    intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j)

/-- A dyadic interval is good (a possible leaf) if it satisfies both conditions of
\eqref{eq:steps}: length at most `δ` and `|I|² B(I) ≤ 1`. -/
noncomputable def goodDyadicInterval {k : ℕ} (TG : TestGroup k) (δ : ℝ) (m j : ℕ) : Prop :=
  (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ≤ δ ∧
    (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤ 1

lemma dyadInterval_subset_J {k : ℕ} (TG : TestGroup k) (hs : 0 < TG.t₁) {m j : ℕ}
    (hj : j < 2 ^ m) : dyadInterval TG.t₁ m j ⊆ TG.J := by
  rw [dyadInterval_eq_Icc_dyadic]
  intro t ht
  have ht0 : 0 ≤ t := le_trans (by
    unfold dyadicLeft
    exact div_nonneg (mul_nonneg hs.le (Nat.cast_nonneg j)) (by positivity)) ht.1
  have ht1 : t ≤ TG.t₁ := le_trans ht.2 (dyadicRight_le_of_lt hs.le hj)
  change t ∈ Icc TG.t₀ TG.t₁
  rw [TG.ht₀]
  exact ⟨ht0, ht1⟩

lemma badDyadicInterval_exists_pair {k : ℕ} (TG : TestGroup k) {m j : ℕ}
    (hs : 0 < TG.t₁) (hj : j < 2 ^ m)
    (hbase : (TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2)
    (hbad : badDyadicInterval TG m j) :
    ∃ (i j' : Fin k) (t : ℝ), TG.sim i j' ∧
      t ∈ dyadInterval TG.t₁ m j ∧
      TG.r i j' t < (2 * (k : ℝ) ^ 2 * (TG.t₁ / (2 : ℝ) ^ m) ^ 2 / TG.Z) ^ ((1 : ℝ) / 3) := by
  have hle : dyadicLeft TG.t₁ m j ≤ dyadicRight TG.t₁ m j :=
    dyadicLeft_le_right hs.le m j
  have hsub : Icc (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ⊆ TG.J := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by
      unfold dyadicLeft
      exact div_nonneg (mul_nonneg hs.le (Nat.cast_nonneg j)) (by positivity)) ht.1
    have ht1 : t ≤ TG.t₁ := le_trans ht.2 (dyadicRight_le_of_lt hs.le hj)
    change t ∈ Icc TG.t₀ TG.t₁
    rw [TG.ht₀]
    exact ⟨ht0, ht1⟩
  have hbase' : (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 * (1 + TG.L₀) ≤ 1 / 2 := by
    rw [dyadic_length]; exact hbase
  have hbad' : 1 < (dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j) ^ 2 *
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) := hbad
  obtain ⟨i, j', t, hsim, ht, hr⟩ :=
    exists_pair_of_intervalB_bad TG.toGroupSystem hle hsub hbase' hbad'
  refine ⟨i, j', t, hsim, ?_, ?_⟩
  · rw [dyadInterval_eq_Icc_dyadic]
    exact ht
  · have hℓ : dyadicRight TG.t₁ m j - dyadicLeft TG.t₁ m j = TG.t₁ / (2 : ℝ) ^ m :=
      dyadic_length TG.t₁ m j
    simpa [hℓ] using hr

end
end NewtonI.Net
