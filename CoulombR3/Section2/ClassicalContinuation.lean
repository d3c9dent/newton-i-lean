import CoulombR3.Section2.ScaledExtend
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Scaled
open Jet
variable {C M D : ℝ}

open Box
variable {T : ℝ} {p : PhasePoint → ℝ}

theorem propagate_endpoint (P : ClassicalDensity T) (ht : 0 ≤ T)
    (h : Good M (P.f 0)) : ∃ B, Good B (P.f T) := by
  let R := 4 * P.c₀
  let L := max 1 (2 * P.cf)
  have hr : P.c₀ ≤ R := by unfold R; linarith [P.hc₀]
  have hl : P.cf ≤ L := by unfold L; linarith [P.hcf,le_max_right (1:ℝ) (2*P.cf)]
  have a (s : ℝ) (hs : s ∈ Icc 0 T) : Seed (P.f s) R L := by
    refine ⟨by unfold R; linarith [P.hc₀],le_max_left ..,P.jet.slice hs,
      fun z => (P.jet.bd s hs z).trans hl,fun z hz => (P.jet.supp s hs z hz).trans
        (by unfold R; linarith),?_⟩
    intro z w
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (P.phaseDeriv s hs y).hasFDerivWithinAt)
      (fun y _ => (P.derivBound s hs y).trans (by unfold L; linarith [le_max_right (1:ℝ) (2*P.cf)]))
      convex_univ (mem_univ w) (mem_univ z)
  let δ := radius R L
  have hp : 0 < δ := positive R L
  have step (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n*δ → ∃ B, Good B (P.f t) := by
    induction n with
    | zero =>
      intro t ht' k
      rw [le_antisymm (by simpa using k : t ≤ 0) ht'.1]
      exact ⟨M,h⟩
    | succ n ih =>
      intro t ht' k
      rw [Nat.cast_succ] at k
      by_cases he : t ≤ n*δ
      · exact ih _ ht' he
      let s := (n:ℝ)*δ
      have hs : s ∈ Icc 0 T := ⟨by unfold s; positivity,(le_of_not_ge he).trans ht'.2⟩
      obtain ⟨B,b⟩ := ih s hs le_rfl
      have hle : t-s ≤ δ := by unfold s; linarith
      have hh := propagate (a s hs) b (sub_nonneg.mpr (le_of_not_ge he)) hle
        (shifted P hs.1 (by linarith [ht'.2]) hr hl)
      simpa [shift,s] using hh
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact step n T ⟨ht,le_rfl⟩ ((div_lt_iff₀ hp).mp hn).le

theorem uniform_classical_restart (hp : HasCompactSupport p) (hc : ContDiff ℝ ∞ p)
    (S A U : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (P : ClassicalDensity T), 0 ≤ T → T ≤ U →
      P.f 0 = p → (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) →
      (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A →
      ∃ Q : ClassicalDensity (T+δ), ∀ t ∈ Icc 0 T, Q.f t = P.f t := by
  obtain ⟨R,L,_,_,hr⟩ := uniform_restart hp (hc.of_le (by simp)) S A U
  refine ⟨radius R L,positive R L,?_⟩
  intro T P ht hu h0 hs hi
  obtain ⟨a,_⟩ := hr P ht hu h0 hs hi
  obtain ⟨M,hM⟩ := Jet.initial hp hc
  obtain ⟨B,hB⟩ := propagate_endpoint P ht (M := M) (by rwa [h0])
  have hd := positive R L
  obtain ⟨g,H,C,hC⟩ := construct a hB hd.le le_rfl
  obtain ⟨c1,c2⟩ := joints hC H.cont hd.le
  unfold Good at hC
  exact glue P ht hd H ⟨fun t he z => ((hC t he).df z).differentiableAt,c1,
    fun t he z => ((hC t he).dd z).differentiableAt,c2⟩

/-- Every classical prefix of the same initial datum agrees with the
extension, by uniqueness on the overlap. The bounds need only hold along
a cofinal sequence of prefixes. -/
theorem continuation (hp : HasCompactSupport p) (hc : ContDiff ℝ ∞ p) {U S A : ℝ}
    (prefixes : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ T < U ∧ U-ε < T ∧
      ∃ P : ClassicalDensity T, P.f 0 = p ∧
        (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) ∧ (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A) :
    ∃ V : ℝ, U < V ∧ ∃ Q : ClassicalDensity V, Q.f 0 = p ∧
      ∀ {T : ℝ} (P : ClassicalDensity T), T ≤ U → P.f 0 = p →
        ∀ t ∈ Icc 0 T, Q.f t = P.f t := by
  obtain ⟨δ,hd,h⟩ := uniform_classical_restart hp hc S A U
  obtain ⟨T,ht,hu,hnear,P,h0,hs,hi⟩ := prefixes δ hd
  obtain ⟨Q,hQ⟩ := h P ht hu.le h0 hs hi
  have e := (hQ 0 ⟨le_rfl,ht⟩).trans h0
  refine ⟨T+δ,by linarith,Q,e,?_⟩
  intro t F htu hF r hr
  exact overlap Q F (e.trans hF.symm) r ⟨hr.1,le_min (by linarith [hr.2]) hr.2⟩
end Scaled
end
end CoulombR3.Section2.Background.Picard
