import CoulombR3.Section2.PicardRestart
import CoulombR3.Section2.PicardClassical
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
open scoped ContDiff

theorem overlap {T U : ℝ} (P : ClassicalDensity T) (Q : ClassicalDensity U)
    (h0 : P.f 0 = Q.f 0) : ∀ t ∈ Icc 0 (min T U), P.f t = Q.f t :=
  classical_unique (P.shorten (min_le_left T U)) (Q.shorten (min_le_right T U)) h0

theorem from_initial {p : PhasePoint → ℝ} (hp : HasCompactSupport p)
    (hc : ContDiff ℝ ∞ p) (hn : ∀ z, 0 ≤ p z) (hp0 : IsProbabilityMeasure (phaseDensity p)) :
    ∃ R L T, 0 < T ∧ T ≤ 1 ∧ ∃ f : ℝ → PhasePoint → ℝ,
      Mild p R L T f ∧ f 0 = p ∧ (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z) ∧
      (PhaseRegular T f → ∃ P : ClassicalDensity T, P.f = f ∧ P.f 0 = p ∧
        ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : PositiveData s s, B.f = f ∧ B.E = selfField f) := by
  obtain ⟨R,L,T,hT,ht,_,_,f,H,h0,_,hpos,_⟩ := local_picard hp (hc.of_le (by simp)) hn hp0
  refine ⟨R,L,T,hT,ht,f,H,h0,hpos,fun hr => ?_⟩
  obtain ⟨P,he⟩ := H.classical hT hn hp0 hr
  exact ⟨P,he,by rw [he,h0],H.window hT hn hp0 hr⟩

/-- Uniform time of characteristic restart over all prefixes with the same
initial datum, support bound and integrated field gradient bound. -/
theorem uniform_restart {p : PhasePoint → ℝ} (hp : HasCompactSupport p)
    (hc : ContDiff ℝ 1 p) (S A U : ℝ) :
    ∃ R L δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (P : ClassicalDensity T), 0 ≤ T → T ≤ U →
      P.f 0 = p → (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) →
      (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A →
      Seed (P.f T) R L ∧ ∃ g, Mild (P.f T) R L δ g ∧ g 0 = P.f T ∧
        ∀ v, Mild (P.f T) R L δ v → ∀ t ∈ Icc 0 δ, g t = v t := by
  obtain ⟨R₀,L₀,a⟩ := seed_of_smooth hp hc
  let R := 4 * max 1 S
  let L := max L₀ (L₀*Real.exp (U+A))
  let δ := (1/2)/K R L
  have hk := kp R L
  have hδ : 0 < δ := by unfold δ; positivity
  have he : K R L*δ ≤ 1/2 := by unfold δ; rw [mul_div_cancel₀ _ hk.ne']
  refine ⟨R,L,δ,hδ,?_⟩
  intro T P ht hu h0 hs hi
  have l := a.l
  have B : Mild (P.f 0) P.c₀ P.cf T P.f := by
    simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using
      shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
  have ht' : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  have seed : Seed (P.f T) R L := by
    refine ⟨by unfold R; linarith [le_max_left (1:ℝ) S],l.trans (le_max_left ..),
      P.jet.slice ht',?_,?_,?_⟩
    · intro z
      rw [B.fixed T ht' z,update,congrFun h0 (B.toBox.back T z)]
      exact (a.bd _).trans (le_max_left ..)
    · intro z hz
      unfold R
      linarith [hs z hz, le_max_right (1:ℝ) S]
    · intro z w
      refine (gradient_control P ht (C := L₀/2) (by linarith)
        (by rw [h0]; exact a.lip) z w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hh := Real.exp_le_exp.mpr (add_le_add hu hi)
      unfold L
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ L₀ by linarith),
        le_max_right L₀ (L₀*Real.exp (U+A))]
  obtain ⟨g,h,eq,_⟩ := seed.limit_exists he
  have H : Mild (P.f T) R L δ g := ⟨h,eq⟩
  exact ⟨seed,g,H,H.initial hδ.le,fun _ k => Mild.unique seed he H k⟩
end Picard
end
end CoulombR3.Section2.Background
