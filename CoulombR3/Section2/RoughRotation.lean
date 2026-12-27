import CoulombR3.Section2.RoughPinVolume
import CoulombR3.Section1.Net
import Mathlib.MeasureTheory.Group.Measure

/-! Quadratic spherical-cap cost for the rotated hard kick. -/

open Set MeasureTheory Metric
open scoped ENNReal BigOperators Function

namespace CoulombR3.Section2
open CoulombR3.Section1

private noncomputable def capPackingPoint (R r : ℝ) {m : ℕ} (i : Fin m × Fin m) : R3 :=
  WithLp.toLp 2 ![8 * r * (i.1 : ℝ), 8 * r * (i.2 : ℝ),
    Real.sqrt (R ^ 2 - (8 * r * (i.1 : ℝ)) ^ 2 - (8 * r * (i.2 : ℝ)) ^ 2)]

private theorem capPackingPoint_norm {R r : ℝ} {m : ℕ} (hR : 0 < R) (hr : 0 < r)
    (hm : (m : ℝ) ≤ R / (16 * r)) (i : Fin m × Fin m) : ‖capPackingPoint R r i‖ = R := by
  have hi (a : Fin m) : 8 * r * (a : ℝ) ≤ R / 2 := by
    have h : (a : ℝ) ≤ m := by exact_mod_cast a.isLt.le
    have hm' := (le_div_iff₀ (show 0 < 16 * r by positivity)).1 (h.trans hm)
    linarith only [hm']
  have hb (a : Fin m) : (8 * r * (a : ℝ)) ^ 2 ≤ (R / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hi a) 2
  have hsq : ‖capPackingPoint R r i‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [capPackingPoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Real.norm_eq_abs, sq_abs]
    change (8 * r * (i.1 : ℝ)) ^ 2 + (8 * r * (i.2 : ℝ)) ^ 2 +
      Real.sqrt (R ^ 2 - (8 * r * (i.1 : ℝ)) ^ 2 - (8 * r * (i.2 : ℝ)) ^ 2) ^ 2 = R ^ 2
    rw [Real.sq_sqrt (by nlinarith only [hb i.1, hb i.2, sq_nonneg R])]
    ring
  nlinarith only [hsq, norm_nonneg (capPackingPoint R r i), hR]

private theorem capPackingPoint_sep {R r : ℝ} {m : ℕ} (hr : 0 < r)
    {i j : Fin m × Fin m} (hij : i ≠ j) :
    4 * r < dist (capPackingPoint R r i) (capPackingPoint R r j) := by
  have hcoord (l : Fin 3) := abs_coord_le_norm (capPackingPoint R r i - capPackingPoint R r j) l
  have hseparate {a b : Fin m} (hab : a ≠ b) :
      8 * r ≤ |8 * r * (a : ℝ) - 8 * r * (b : ℝ)| := by
    have h : 1 ≤ |(a : ℝ) - (b : ℝ)| := by
      rcases lt_or_gt_of_ne hab with h | h
      · have hh : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a.val + 1 ≤ b.val from h)
        rw [abs_of_nonpos (by linarith only [hh])]
        linarith only [hh]
      · have hh : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show b.val + 1 ≤ a.val from h)
        rw [abs_of_nonneg (by linarith only [hh])]
        linarith only [hh]
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ 8 * r by positivity)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * r by positivity)
  have hdist : 8 * r ≤ dist (capPackingPoint R r i) (capPackingPoint R r j) := by
    rw [dist_eq_norm]
    by_cases h : i.1 = j.1
    · have h' : i.2 ≠ j.2 := fun he => hij (Prod.ext h he)
      exact (hseparate h').trans (by
        simpa [EuclideanSpace.proj, capPackingPoint] using hcoord 1)
    · exact (hseparate h).trans (by
        simpa [EuclideanSpace.proj, capPackingPoint] using hcoord 0)
  linarith only [hdist, hr]

set_option maxHeartbeats 1600000 in
/-- Quadratic cap mass for a finite law supported on a sphere whose
equal-radius balls have equal mass at all centres on the sphere. The
proof packs separated caps, so no formula for surface area is needed. -/
theorem roughSphere_ball_real {μ : Measure R3} [IsFiniteMeasure μ] {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r)
    (hs : μ (sphere (0 : R3) R)ᶜ = 0)
    (hhom : ∀ x y : R3, ‖x‖ = R → ‖y‖ = R →
      μ.real (closedBall x (2 * r)) = μ.real (closedBall y (2 * r)))
    (c : R3) :
    μ.real (closedBall c r) ≤ 1024 * (r / R) ^ 2 * μ.real univ := by
  by_cases hsmall : r ≤ R / 32
  · let m := ⌊R / (16 * r)⌋₊
    have hx : 0 ≤ R / (16 * r) := by positivity
    have hm : (m : ℝ) ≤ R / (16 * r) := Nat.floor_le hx
    have hlarge : 2 ≤ R / (16 * r) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hlow : R / (32 * r) ≤ (m : ℝ) := by
      have h := Nat.lt_floor_add_one (R / (16 * r))
      have he : R / (16 * r) = 2 * (R / (32 * r)) := by ring
      change R / (16 * r) < (m : ℝ) + 1 at h
      rw [he] at h hlarge
      linarith only [h, hlarge]
    have hmpos : 0 < (m : ℝ) := (by positivity : 0 < R / (32 * r)).trans_le hlow
    let A := closedBall c r ∩ sphere (0 : R3) R
    have hA : μ.real (closedBall c r) = μ.real A := by
      change (μ (closedBall c r)).toReal = (μ (closedBall c r ∩ sphere (0 : R3) R)).toReal
      rw [measure_inter_conull]
      exact hs
    rw [hA]
    by_cases hne : A.Nonempty
    · obtain ⟨a, ha, haR⟩ := hne
      have haR' : ‖a‖ = R := by simpa [mem_sphere, dist_zero_right] using haR
      have hsub : A ⊆ closedBall a (2 * r) := by
        intro x hx
        have hx' := mem_closedBall.mp hx.1
        have ha' := mem_closedBall.mp ha
        apply mem_closedBall.mpr
        linarith only [dist_triangle x c a, hx', dist_comm c a ▸ ha']
      let B (i : Fin m × Fin m) := closedBall (capPackingPoint R r i) (2 * r)
      have hd : Pairwise (Disjoint on B) := by
        intro i j hij
        apply closedBall_disjoint_closedBall
        have h := capPackingPoint_sep (R := R) hr hij
        linarith only [h]
      have hmass := measureReal_iUnion_fintype (μ := μ) hd
        (fun _ => isClosed_closedBall.measurableSet)
      have heq (i : Fin m × Fin m) : μ.real (B i) = μ.real (closedBall a (2 * r)) :=
        hhom _ _ (capPackingPoint_norm hR hr hm i) haR'
      rw [show (∑ i, μ.real (B i)) = (m : ℝ) ^ 2 * μ.real (closedBall a (2 * r)) by
        simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, pow_two]] at hmass
      have hb := hmass.symm.le.trans (measureReal_mono (subset_univ _))
      have hcoef : 0 ≤ μ.real (closedBall a (2 * r)) := measureReal_nonneg
      have h₁ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow 2) hcoef).trans hb
      have h₂ : μ.real (closedBall a (2 * r)) ≤ μ.real univ / (R / (32 * r)) ^ 2 :=
        (le_div_iff₀ (by positivity)).2 (by linarith only [h₁])
      exact (measureReal_mono hsub).trans (h₂.trans_eq (by field_simp; ring))
    · rw [not_nonempty_iff_eq_empty.mp hne, measureReal_empty]
      positivity [measureReal_nonneg (μ := μ) (s := univ)]
  · have hnr : R < 32 * r := by linarith only [lt_of_not_ge hsmall]
    have h' : (1 / 32 : ℝ) ≤ r / R := (le_div_iff₀ hR).2 (by linarith only [hnr])
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 32) h' 2
    refine (measureReal_mono (subset_univ _)).trans (le_mul_of_one_le_left measureReal_nonneg ?_)
    nlinarith only [hh]

/-- Equality of ball masses at centres on a sphere follows from
measure-preserving rotations carrying any one centre to any other. -/
theorem roughSphere_ball_homogeneous {μ : Measure R3} {R : ℝ}
    (htrans : ∀ x y : R3, ‖x‖ = R → ‖y‖ = R →
      ∃ g : R3 → R3, Isometry g ∧ MeasurePreserving g μ μ ∧ g x = y)
    {x y : R3} (hx : ‖x‖ = R) (hy : ‖y‖ = R) (r : ℝ) :
    μ.real (closedBall x r) = μ.real (closedBall y r) := by
  obtain ⟨g, hg, hμ, hxy⟩ := htrans x y hx hy
  have he : g ⁻¹' closedBall y r = closedBall x r := by
    ext u
    simp only [mem_preimage, mem_closedBall, ← hxy, hg.dist_eq]
  change (μ (closedBall x r)).toReal = (μ (closedBall y r)).toReal
  rw [← he, ← Measure.map_apply hμ.measurable isClosed_closedBall.measurableSet, hμ.map_eq]

/-- Integrate a pointwise rotation estimate using invariance of the
original pin measure. -/
theorem roughRotation_average {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    (rot : Measure G) [IsProbabilityMeasure rot] (ν : Measure X) [IsFiniteMeasure ν]
    (act : G × X → X) (hact : Measurable act)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g, x)) ν ν)
    {E : Set X} (hE : MeasurableSet E) {cost : ℝ≥0∞}
    (hfiber : ∀ x, rot {g | act (g, x) ∈ E} ≤ cost) :
    ν E ≤ cost * ν univ := by
  have hm : MeasurableSet (act ⁻¹' E) := hact hE
  have he : rot.prod ν (act ⁻¹' E) = ν E := by
    rw [Measure.prod_apply hm]
    have hg (g : G) : ν ((fun x => (g,x)) ⁻¹' (act ⁻¹' E)) = ν E := by
      change ν ((fun x => act (g,x)) ⁻¹' E) = ν E
      rw [← Measure.map_apply (hinv g).measurable hE, (hinv g).map_eq]
    simp_rw [hg, lintegral_const, measure_univ, mul_one]
  rw [← he, Measure.prod_apply_symm hm, ← lintegral_const]
  exact lintegral_mono hfiber

set_option maxHeartbeats 1000000 in
/-- The spherical velocity law for a hard kick satisfies the velocity-ball
hypothesis in the later-encounter estimate. -/
theorem roughSphere_ball {μ : Measure R3} [IsFiniteMeasure μ] {R : ℝ}
    (hR : 0 < R) (hs : μ (sphere (0 : R3) R)ᶜ = 0)
    (htrans : ∀ x y : R3, ‖x‖ = R → ‖y‖ = R →
      ∃ g : R3 → R3, Isometry g ∧ MeasurePreserving g μ μ ∧ g x = y)
    (c : R3) {r : ℝ} (hr : 0 ≤ r) :
    μ (closedBall c r) ≤ ENNReal.ofReal ((1024 * μ.real univ / R ^ 2) * r ^ 2) := by
  have hball (r' : ℝ) (hr' : 0 < r') :=
    roughSphere_ball_real hR hr' hs (fun x y hx hy => roughSphere_ball_homogeneous htrans hx hy _) c
  have hfin : μ (closedBall c r) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  change μ.real (closedBall c r) ≤ _
  rcases hr.eq_or_lt with hz | hp
  · have hz' : r = 0 := hz.symm
    subst r
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    by_contra! hpos
    have hμ := hpos.trans_le (measureReal_mono (μ := μ) (subset_univ _))
    let a := Real.sqrt (μ.real (closedBall c 0) / (2048 * μ.real univ))
    have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
    have har : 0 < R * a := mul_pos hR ha
    have haEq : a ^ 2 = μ.real (closedBall c 0) / (2048 * μ.real univ) :=
      Real.sq_sqrt (by positivity)
    have hss : closedBall c 0 ⊆ closedBall c (R * a) :=
      closedBall_subset_closedBall har.le
    have hb := (measureReal_mono (μ := μ) hss).trans (hball _ har)
    have he : R * a / R = a := by field_simp
    rw [he, haEq] at hb
    have hEq : 1024 * (μ.real (closedBall c 0) / (2048 * μ.real univ)) * μ.real univ =
        μ.real (closedBall c 0) / 2 := by field_simp; norm_num
    rw [hEq] at hb
    linarith only [hb, hpos]
  · exact (hball _ hp).trans_eq (by ring)

theorem roughHard_rotated_hit {μ : Measure R3} [IsFiniteMeasure μ] {R : ℝ}
    (hR : 0 < R) (hs : μ (sphere (0 : R3) R)ᶜ = 0)
    (htrans : ∀ x y : R3, ‖x‖ = R → ‖y‖ = R →
      ∃ g : R3 → R3, Isometry g ∧ MeasurePreserving g μ μ ∧ g x = y)
    {I : Set ℝ} {X : R3 → ℝ → R3} {Z : ℝ → R3} {a D p c_exp V : ℝ}
    (hp : 0 < p) (hpD : p ≤ D) (hc : 0 < c_exp) (hV : 0 ≤ V)
    (hexp : ∀ u₁ u₂ : R3, ∀ t ∈ I, c_exp * |t - a| * ‖u₁ - u₂‖ ≤ ‖X u₁ t - X u₂ t‖)
    (hX : ∀ u : R3, ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖X u t₁ - X u t₂‖ ≤ V * |t₁ - t₂|)
    (hZ : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖Z t₁ - Z t₂‖ ≤ V * |t₁ - t₂|) :
    μ {u | ∃ t ∈ I, D ≤ |t - a| ∧ ‖X u t - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * (1024 * μ.real univ / R ^ 2) * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) :=
  later_encounter_measure_le (by positivity [measureReal_nonneg (μ := μ) (s := univ)])
    (fun v _ hr => roughSphere_ball hR hs htrans v hr) hp hpD hc hV hexp hX hZ

/-- The pushforward of a normalized left-invariant group law along an
isometric orbit has constant cap masses. -/
theorem roughRotation_orbit {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (A : G → R3 → R3)
    (hmul : ∀ g h u, A (g * h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    (u : R3) (hu : Measurable (fun g => A g u)) :
    let μ := Measure.map (fun g => A g u) rot
    μ (sphere (0 : R3) ‖u‖)ᶜ = 0 ∧
      ∀ x y : R3, ‖x‖ = ‖u‖ → ‖y‖ = ‖u‖ →
        ∃ g : R3 → R3, Isometry g ∧ MeasurePreserving g μ μ ∧ g x = y := by
  intro μ
  constructor
  · change Measure.map (fun g => A g u) rot _ = _
    rw [Measure.map_apply hu isClosed_sphere.measurableSet.compl]
    have hn (g : G) : ‖A g u‖ = ‖u‖ := by
      have he := (hiso g).dist_eq u 0
      rwa [hzero, dist_zero_right, dist_zero_right] at he
    have hpre : (fun g => A g u) ⁻¹' (sphere (0 : R3) ‖u‖)ᶜ = ∅ := by
      ext g
      simp [mem_sphere, dist_zero_right, hn g]
    rw [hpre, measure_empty]
  · intro x y hx hy
    obtain ⟨g, hg⟩ := htrans x y (hx.trans hy.symm)
    refine ⟨A g, hiso g, ⟨(hiso g).continuous.measurable, ?_⟩, hg⟩
    have hleft := measurePreserving_mul_left rot g
    change Measure.map (A g) (Measure.map (fun h => A h u) rot) = _
    rw [Measure.map_map (hiso g).continuous.measurable hu]
    rw [show A g ∘ (fun h => A h u) = (fun h => A h u) ∘ (fun h => g * h) from
      funext (fun h => (hmul g h u).symm)]
    rw [← Measure.map_map hu hleft.measurable, hleft.map_eq]

set_option maxHeartbeats 1800000 in
/-- Average the hard-pin hit over its original pin law. The hit inclusion
uses the smooth launch with the effective kick and can enlarge the
tolerance to absorb the trajectory approximation. -/
theorem roughHard_pin_hit {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace X]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure X) [IsFiniteMeasure ν]
    (A : G → R3 → R3) (act : G × X → X) (hact : Measurable act)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g, x)) ν ν)
    (hmul : ∀ g h u, A (g * h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    (kick : X → R3) (hOrb : ∀ x, Measurable (fun g => A g (kick x)))
    {τ₀ R₀ D p c_exp V : ℝ} (hR₀ : 0 < R₀)
    (hp : 0 < p) (hpD : p ≤ D) (hc : 0 < c_exp) (hV : 0 ≤ V)
    {E : Set X} (hE : MeasurableSet E)
    (good : Set X) (hR : ∀ x ∈ good, R₀ ≤ ‖kick x‖)
    {I : Set ℝ} {path : R3 → ℝ → R3} {target : ℝ → R3}
    (hexp : ∀ u v : R3, ∀ t ∈ I, c_exp * |t - τ₀| * ‖u - v‖ ≤ ‖path u t - path v t‖)
    (hpath : ∀ u : R3, ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖path u t₁ - path u t₂‖ ≤ V * |t₁ - t₂|)
    (htarget : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖target t₁ - target t₂‖ ≤ V * |t₁ - t₂|)
    (hMeas : MeasurableSet {u | ∃ t ∈ I, D ≤ |t - τ₀| ∧ ‖path u t - target t‖ ≤ p})
    (hhit : ∀ g x, act (g, x) ∈ E → x ∈ good ∧
      ∃ t ∈ I, D ≤ |t - τ₀| ∧ ‖path (A g (kick x)) t - target t‖ ≤ p) :
    ν E ≤ ENNReal.ofReal (8 * (1024 / R₀ ^ 2) * ((2 + 2 * V) / c_exp) ^ 2 * (p / D)) *
      ν univ := by
  apply roughRotation_average rot ν act hact hinv hE
  intro x
  by_cases hx : x ∈ good
  · let μ := Measure.map (fun g => A g (kick x)) rot
    letI : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply (hOrb x) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    obtain ⟨hs, hball⟩ := roughRotation_orbit rot A hmul hiso hzero htrans (kick x) (hOrb x)
    have hpre :
        rot {g | act (g, x) ∈ E} ≤
          μ {u | ∃ t ∈ I, D ≤ |t - τ₀| ∧ ‖path u t - target t‖ ≤ p} := by
      change _ ≤ Measure.map (fun g => A g (kick x)) rot _
      rw [Measure.map_apply (hOrb x) hMeas]
      exact measure_mono (fun g hg => (hhit g x hg).2)
    refine (hpre.trans (roughHard_rotated_hit (hR₀.trans_le (hR x hx)) hs hball
      hp hpD hc hV hexp hpath htarget)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
    have hRR : R₀ ^ 2 ≤ ‖kick x‖ ^ 2 := pow_le_pow_left₀ hR₀.le (hR x hx) 2
    have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1024 by norm_num) (sq_pos_of_pos hR₀) hRR
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (sq_nonneg _))
      (div_nonneg hp.le (hp.le.trans hpD))
  · have hnone : {g | act (g, x) ∈ E} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun g hg => hx (hhit g x hg).1)
    rw [hnone, measure_empty]
    exact bot_le

end CoulombR3.Section2
