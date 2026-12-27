import CoulombR3.Section2.ScaledField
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
variable {p : PhasePoint → ℝ} {R L T : ℝ}

theorem iterates_good (a : Seed p R L) (hk : K R L*T ≤ 1/2) (hp : Reg D M p)
    (hl : L ≤ C) (hm : M ≤ C) (hc : cost 2 M ≤ C)
    (hw : cost 2 (vC C R)*T ≤ 1) (n : ℕ) :
    ∀ t ∈ Icc 0 T, Reg D C (iter a hk n t) := by
  induction n with
  | zero => exact fun _ _ => Bound.mono hp hm
  | succ n ih =>
    intro t ht
    let h : Box R L T (iter a hk n) := (a.seq hk n).property
    have hg := Scaled.flow_good h ht hk hw (fun r hr => Scaled.velocity h hl ih hr) 0
      ⟨le_rfl,ht.1.trans ht.2⟩
    have eq : iter a hk (n+1) t = p ∘ (fun x => (h.flow ht).atPhase x 0) := by
      funext x
      change p (h.back t x) = _
      rw [h.back_eq ht]; rfl
    rw [eq]
    exact reg ((Scaled.compose hg hp).mono hc)


theorem normalize (a : Seed p R L) (h : Good M p) : ∃ D, Reg D L p := by
  unfold Good at h
  let d := max 1 M
  have hd : 1 ≤ d := le_max_left ..
  have hl := a.l
  have hm : M ≤ L*d := (le_max_right _ _).trans (le_mul_of_one_le_left
    (zero_le_one.trans hd) hl)
  refine ⟨d,hd,hl,h.df,h.dd,?_,fun x => (h.bb x).trans hm,?_⟩
  · intro x
    exact norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
      (show LipschitzWith ⟨L,zero_le_one.trans hl⟩ p from
        LipschitzWith.of_dist_le_mul fun y z => by
          rw [dist_eq_norm,dist_eq_norm]
          exact (a.lip y z).trans (mul_le_mul_of_nonneg_right (show L/2 ≤ L by linarith) (norm_nonneg _)))
  exact fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right
    (hm.trans (mul_le_mul_of_nonneg_left (by nlinarith) (zero_le_one.trans hl))) (norm_nonneg _))

def radius (R L : ℝ) :=
  min ((1/2)/K R L) (1/(|cost 2 (vC (max L (cost 2 L)) R)|+1))

theorem positive (R L : ℝ) : 0 < radius R L := by
  have h := kp R L
  unfold radius
  positivity

theorem short {s : ℝ} (h : s ≤ radius R L) : K R L*s ≤ 1/2 := by
  rw [mul_comm]
  exact (le_div_iff₀ (kp R L)).mp (h.trans (min_le_left ..))

theorem construct (a : Seed p R L) (h : Good M p) (ht : 0 ≤ T) (he : T ≤ radius R L) :
    ∃ f, Mild p R L T f ∧ ∃ B, ∀ t ∈ Icc 0 T, Good B (f t) := by
  obtain ⟨D,hD⟩ := normalize a h
  let A := max L (cost 2 L)
  let W := cost 2 (vC A R)
  have hk := short he
  have hw : W*T ≤ 1 := by
    have h' : T*(|W|+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right ..))
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self W) ht]
  have H := Scaled.iterates_good a hk hD (C := A) (le_max_left ..) (le_max_left ..) (le_max_right ..) hw
  obtain ⟨f,b,e,r⟩ := a.limit_exists hk
  refine ⟨f,⟨b,e⟩,A*D^2,fun t hu => ?_⟩
  apply Jet.closed (u := fun n => iter a hk n t) (fun n => Bound.full (H n t hu))
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact r n t hu x) (vanishes L)

theorem propagate {g : ℝ → PhasePoint → ℝ} (a : Seed p R L) (h : Good M p)
    (ht : 0 ≤ T) (he : T ≤ radius R L) (hg : Mild p R L T g) : ∃ B, Good B (g T) := by
  obtain ⟨f,H,B,k⟩ := construct a h ht he
  rw [← Mild.unique a (short he) H hg T ⟨ht,le_rfl⟩]
  exact ⟨B,k T ⟨ht,le_rfl⟩⟩
end Scaled
end
end CoulombR3.Section2.Background.Picard
