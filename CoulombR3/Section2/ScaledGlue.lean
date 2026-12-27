import CoulombR3.Section2.ScaledRestart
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
variable {R L T S : ℝ} {g : ℝ → PhasePoint → ℝ} (P : ClassicalDensity T)

def splice (T : ℝ) (f g : ℝ → PhasePoint → ℝ) (r : ℝ) :=
  if r ≤ T then f r else g (r-T)

theorem left {r : ℝ} (h : r ≤ T) : splice T P.f g r = P.f r := if_pos h
theorem right (e : g 0 = P.f T) {r : ℝ} (h : T ≤ r) : splice T P.f g r = g (r-T) := by
  rcases h.eq_or_lt with rfl|hh
  · simp [splice,e]
  exact if_neg (not_le.mpr hh)

theorem splice_cont {A : (PhasePoint → ℝ) → PhasePoint → X}
    (e : g 0 = P.f T)
    (u : ContinuousOn (fun q : ℝ × PhasePoint => A (P.f q.1) q.2) (Icc 0 T ×ˢ univ))
    (v : ContinuousOn (fun q : ℝ × PhasePoint => A (g q.1) q.2) (Icc 0 S ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × PhasePoint => A (splice T P.f g q.1) q.2) (Icc 0 (T+S) ×ˢ univ) := by
  let B := fun q : ℝ × PhasePoint => A (splice T P.f g q.1) q.2
  have hl : ContinuousOn B (Icc 0 T ×ˢ univ) := u.congr fun q h => by
    unfold B; rw [left P h.1.2]
  have hr : ContinuousOn B (Icc T (T+S) ×ˢ univ) := by
    have h : MapsTo (fun q : ℝ × PhasePoint => (q.1-T,q.2)) (Icc T (T+S) ×ˢ univ) (Icc 0 S ×ˢ univ) :=
      fun q hq => ⟨⟨sub_nonneg.mpr hq.1.1,by linarith [hq.1.2]⟩,trivial⟩
    exact (v.comp (by fun_prop) h).congr fun q hq => by
      unfold B; rw [right P e hq.1.1]; rfl
  apply (hl.union_of_isClosed hr (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)).mono
  intro q hq
  rcases le_total q.1 T with h|h
  · exact Or.inl ⟨⟨hq.1.1,h⟩,trivial⟩
  exact Or.inr ⟨⟨h,hq.1.2⟩,trivial⟩

theorem preg : PhaseRegular T P.f := by
  have eq (t) (h : t ∈ Icc 0 T) : fderiv ℝ (P.f t) = P.phaseD t :=
    funext fun x => (P.phaseDeriv t h x).fderiv
  refine ⟨fun t h x => (P.phaseDeriv t h x).differentiableAt,
    P.phaseC.congr (fun q h => (P.phaseDeriv _ h.1 _).fderiv),?_,P.phaseC2.congr ?_⟩
  · intro t h x; rw [eq _ h]; exact (P.phaseDeriv2 _ h x).differentiableAt
  · intro q h; simp only [eq _ h.1]; exact (P.phaseDeriv2 _ h.1 _).fderiv

theorem phase_splice (e : g 0 = P.f T) (a : PhaseRegular S g) :
    PhaseRegular (T+S) (splice T P.f g) := by
  have h := preg P
  refine ⟨?_,splice_cont P (A := fun f => fderiv ℝ f) e h.cont a.cont,?_,
    splice_cont P (A := fun f => fderiv ℝ (fderiv ℝ f)) e h.cont2 a.cont2⟩
  · intro t ht
    rcases le_total t T with k|k
    · rw [left P k]; exact h.diff _ ⟨ht.1,k⟩
    rw [right P e k]; exact a.diff _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩
  · intro t ht
    rcases le_total t T with k|k
    · rw [left P k]; exact h.diff2 _ ⟨ht.1,k⟩
    rw [right P e k]; exact a.diff2 _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩

theorem box_splice (e : g 0 = P.f T) (a : Box R L S g) :
    Box (max P.c₀ R) (max P.cf L) (T+S) (splice T P.f g) := by
  have b : Box P.c₀ P.cf T P.f := by
    have H : Mild (P.f 0) P.c₀ P.cf T P.f := by
      simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using
        shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
    exact H.toBox
  refine ⟨⟨P.hcf.le.trans (le_max_left ..),splice_cont P (A := id) e P.fc a.cont,?_,?_⟩,?_⟩
  · intro t ht z
    rcases le_total t T with k|k
    · rw [left P k]; exact (b.bd _ ⟨ht.1,k⟩ z).trans (le_max_left ..)
    rw [right P e k]; exact (a.bd _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ z).trans (le_max_right ..)
  · intro t ht z
    rcases le_total t T with k|k
    · rw [left P k]; exact fun hz => (b.supp _ ⟨ht.1,k⟩ z hz).trans (le_max_left ..)
    rw [right P e k]; exact fun hz => (a.supp _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ z hz).trans (le_max_right ..)
  · intro t ht x y
    rcases le_total t T with k|k
    · rw [left P k]
      exact (b.lip _ ⟨ht.1,k⟩ x y).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    rw [right P e k]
    exact (a.lip _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
end Scaled
end
end CoulombR3.Section2.Background.Picard
