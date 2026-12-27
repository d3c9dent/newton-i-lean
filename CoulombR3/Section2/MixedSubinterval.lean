import CoulombR3.Section2.ClassicalBeforeTerminal
open MeasureTheory Set Filter
namespace CoulombR3.Section2.Repeat
open CoulombR3.Section1
noncomputable section
variable {N K s u c C : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}

theorem width_log (hn : 1 ≤ N) {p Q Θ : ℝ} (hp : 0 < p) (hq : 0 < Q)
    (hq1 : Q ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : pulseTheta N p Q ≤ Θ) :
    Real.log (1 + Q*s/p) ≤ Real.log (1+Θ) + Real.log N := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  unfold pulseTheta at ht
  have h := (div_le_iff₀ (by positivity)).mp ht
  have hθ : 0 < Θ := lt_of_lt_of_le (by positivity) ht
  have h1 : Q*s/p ≤ Θ*N := by
    rw [div_le_iff₀ hp]
    calc
      Q*s ≤ 1 := (mul_le_of_le_one_right hq.le hs1).trans hq1
      _ ≤ Θ*(N*p*Q^2) := h
      _ = Θ*N*p*Q^2 := by ring
      _ ≤ Θ*N*p := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq.le hq1)
  rw [← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (by positivity) (by linarith)

def onSet (K N : ℝ) (r q : ℝ → ℝ) (J : Set ℝ) (z : ℝ) :=
  ∫ t in J, |t-z| * secantKernel K N (r t) (q t)

variable (hN : 0 < N) (hK : 0 ≤ K) (hs : 0 ≤ s) (hu : 0 ≤ u)
  (hr : Regular s r) (hq : Regular u q) (hj : MeasurableSet J) (hsub : J ⊆ Icc 0 (min s u))
include hN hK hr hq hj hsub

theorem common_prefix :
    (∀ z, onSet K N r q J z ≤ moment K N (min s u) r q z) ∧
    (⨅ z, onSet K N r q J z) ≤ cost K N (min s u) r q := by
  have a : Icc 0 (min s u) ⊆ Icc 0 s := Icc_subset_Icc le_rfl (min_le_left s u)
  have b : Icc 0 (min s u) ⊆ Icc 0 u := Icc_subset_Icc le_rfl (min_le_right s u)
  have R : Regular (min s u) r := ⟨hr.cont.mono a,fun t ht => hr.pos t (a ht)⟩
  have U : Regular (min s u) q := ⟨hq.cont.mono b,fun t ht => hq.pos t (b ht)⟩
  have h (z : ℝ) : onSet K N r q J z ≤ moment K N (min s u) r q z := by
    have hi := ((continuousOn_id.sub (continuousOn_const (c := z))).abs.mul
      (continuous hN R U K)).integrableOn_compact isCompact_Icc (μ := volume)
    refine setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall ?_)) hsub.eventuallySubset
    intro t ht
    simp only [secantKernel]
    positivity [R.pos t ht,U.pos t ht]
  refine ⟨h,le_ciInf fun z => (ciInf_le ?_ z).trans (h z)⟩
  refine ⟨0,?_⟩
  rintro _ ⟨w,rfl⟩
  apply setIntegral_nonneg hj
  intro t ht
  unfold secantKernel
  positivity [R.pos t (hsub ht),U.pos t (hsub ht)]

omit hK hr hq hj hsub in
theorem impulse_restrict (R : Regular s r) (h : u ≤ s) :
    impulse N u r ≤ impulse N s r := by
  have hc : ContinuousOn (fun t => (N*r t^2)⁻¹) (Icc 0 s) :=
    (continuousOn_const.mul (R.cont.pow 2)).inv₀ fun t ht =>
      (mul_pos hN (pow_pos (R.pos t ht) 2)).ne'
  exact setIntegral_mono_set (hc.integrableOn_compact isCompact_Icc)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall
      (fun t ht => by positivity [R.pos t ht]))) (Icc_subset_Icc_right h).eventuallySubset

omit hN hK hr hq hj hsub in
def Peak.restrict (F : Peak N s c C r) (hn : 0 < N) (R : Regular s r) (h : u ≤ s) :
    Peak N u c C r :=
  { F with radial := fun t ht => F.radial t (Icc_subset_Icc_right h ht)
           bound := (impulse_restrict hn R h).trans F.bound }

include hs hu
theorem both_on (hc : 0 < c) (hC : 1 ≤ C) (F : Peak N s c C r) (G : Peak N u c C q) :
    (⨅ z, onSet K N r q J z) ≤ 2*(K/c)*C^(2:ℝ)*(min F.θ G.θ)^(1/4:ℝ) := by
  have a : Icc 0 (min s u) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_left s u)
  have b : Icc 0 (min s u) ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right s u)
  exact (common_prefix hN hK hr hq hj hsub).2.trans
    (both hN hK (le_min hs hu) ⟨hr.cont.mono a,fun t ht => hr.pos t (a ht)⟩
      ⟨hq.cont.mono b,fun t ht => hq.pos t (b ht)⟩ hc hC
      (F.restrict hN hr (min_le_left s u)) (G.restrict hN hq (min_le_right s u)))

theorem one_on {p Q τ : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hc : 0 < c)
    (lo : ∀ t ∈ Icc 0 s, c * (p + Q * |t-τ|) ≤ r t) :
    onSet K N r q J τ ≤ K / c * (Real.sqrt (impulse N s r * impulse N u q) + impulse N u q) / Q := by
  have a : Icc 0 (min s u) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_left s u)
  have b : Icc 0 (min s u) ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right s u)
  have R : Regular (min s u) r := ⟨hr.cont.mono a,fun t ht => hr.pos t (a ht)⟩
  have U : Regular (min s u) q := ⟨hq.cont.mono b,fun t ht => hq.pos t (b ht)⟩
  refine ((common_prefix hN hK hr hq hj hsub).1 τ).trans
    ((one hN hK R U (le_min hs hu) hp hQ hc (fun t ht => lo t (a ht))).trans ?_)
  have hx := impulse_restrict hN hr (min_le_left s u)
  have hy := impulse_restrict hN hq (min_le_right s u)
  have := impulse_nn hN U
  have hn := impulse_nn hN hr
  gcongr
end
end CoulombR3.Section2.Repeat
