import CoulombR3.Section2.PicardForce
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T s : ℝ} {f g : ℝ → PhasePoint → ℝ}

theorem small_curve {w F : ℝ → PhasePoint} {A B : ℝ}
    (hs : s ∈ Icc 0 T) (hk : K R L * T ≤ 1/2)
    (hc : ContinuousOn w (Icc 0 T)) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ A + ‖∫ u in s..t, F u‖)
    (hl : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ K R L * ‖w t‖ + B) :
    ∀ t ∈ Icc 0 T, ‖w t‖ ≤ 2*(A+B*T) := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ hc.norm
  have hp := kp R L
  have hi : ‖∫ v in s..u, F v‖ ≤ (K R L * ‖w u‖ + B)*T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K R L * ‖w u‖ + B) ?_).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hu.1,hs.2],by linarith [hs.1,hu.2]⟩) (by positivity))
    intro v hv
    have hv' := uIcc_subset_Icc hs hu (uIoc_subset_uIcc hv)
    exact (hl v hv').trans (add_le_add_left (mul_le_mul_of_nonneg_left (hmax hv') hp.le) _)
  intro t ht
  exact (show ‖w t‖ ≤ ‖w u‖ from hmax ht).trans (by
    nlinarith only [he u hu,hi,mul_le_mul_of_nonneg_right hk (norm_nonneg (w u))])

namespace Box
variable (h : Box R L T f)
include h
theorem compare (k : Box R L T g) (hs : s ∈ Icc 0 T) (hk : K R L * T ≤ 1/2)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ t ∈ Icc 0 T, ∀ z, ‖f t z - g t z‖ ≤ b)
    (x y : PhasePoint) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(h.flow hs).atPhase x t - (k.flow hs).atPhase y t‖ ≤ 2*(‖x-y‖+mass R*b*T) := by
  let u := (h.flow hs).atPhase x
  let v := (k.flow hs).atPhase y
  have hu : ContinuousOn u (Icc 0 T) := (h.flow hs).continuousOn x
  have hv : ContinuousOn v (Icc 0 T) := (k.flow hs).continuousOn y
  refine small_curve (F := fun r => vector f r (u r) - vector g r (v r)) hs hk
    (hu.sub hv) (norm_nonneg (x-y)) (mul_nonneg (mp R).le hb) ?_ ?_ t ht
  · intro r hr
    have sub := uIcc_subset_Icc hs hr
    rw [intervalIntegral.integral_sub ((h.vi u hu).mono_set sub).intervalIntegrable
      ((k.vi v hv).mono_set sub).intervalIntegrable]
    change ‖(h.flow hs).atPhase x r - (k.flow hs).atPhase y r‖ ≤ _
    rw [(h.flow hs).equation x r hr,(k.flow hs).equation y r hr,add_sub_add_comm]
    exact norm_add_le .. 
  · intro r hr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (vector f r (v r)) _).trans
      (add_le_add (h.vlip r hr _ _) ?_)
    exact max_le (by simp [vector]; exact mul_nonneg (mp R).le hb)
      (force_diff h k hr hb (he r hr) (v r).1)

theorem grow (hs : s ∈ Icc 0 T) (hk : K R L * T ≤ 1/2)
    (x : PhasePoint) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(h.flow hs).atPhase x t‖ ≤ 2*(‖x‖+mass R*L*T) := by
  let u := (h.flow hs).atPhase x
  refine small_curve (F := fun r => vector f r (u r)) hs hk ((h.flow hs).continuousOn x)
    (norm_nonneg x) (mul_nonneg (mp R).le h.pos) ?_ ?_ t ht
  · intro r hr
    rw [(h.flow hs).equation x r hr]
    exact norm_add_le ..
  · intro r hr
    exact max_le ((show ‖(u r).2‖ ≤ ‖u r‖ from le_max_right ..).trans
      ((le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)).trans
        (le_add_of_nonneg_right (mul_nonneg (mp R).le h.pos))))
      ((h.field hr _).trans (le_add_of_nonneg_left (mul_nonneg (kp R L).le (norm_nonneg _))))
def back (s : ℝ) (z : PhasePoint) :=
  if hs : s ∈ Icc 0 T then (h.flow hs).atPhase z 0 else z

theorem back_eq (hs : s ∈ Icc 0 T) (z : PhasePoint) :
    h.back s z = (h.flow hs).atPhase z 0 := dif_pos hs

theorem back_cont (hk : K R L * T ≤ 1/2) :
    ContinuousOn (uncurry h.back) (Icc 0 T ×ˢ univ) := by
  intro p hp
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hp.1.1.trans hp.1.2⟩
  let u := (h.flow hp.1).atPhase p.2
  have hc : ContinuousOn u (Icc 0 T) := (h.flow hp.1).continuousOn _
  have c : ContinuousOn (fun q : ℝ × PhasePoint => 2*‖q.2-u q.1‖) (Icc 0 T ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_snd.sub (hc.comp (continuousOn_fst (s := Icc 0 T ×ˢ (univ : Set PhasePoint))) (fun _ he => he.1))).norm
  have e : 2*‖p.2-u p.1‖ = 0 := by simp [u,(h.flow hp.1).initial hp.1]
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hd,hd'⟩ := Metric.continuousWithinAt_iff.mp (c p hp) ε hε
  refine ⟨δ,hd,?_⟩
  intro q hq hdist
  have hh := hd' hq hdist
  rw [e,dist_zero_right,Real.norm_of_nonneg (by positivity)] at hh
  have hr : (h.flow hq.1).atPhase (u q.1) 0 = u 0 :=
    (h.flow hp.1).restart (h.flow hq.1) hp.1 hq.1 (kp R L).le h.vi h.vlip p.2 h0
  have hb := h.compare h hq.1 hk (le_refl (0:ℝ)) (by intros; simp) q.2 (u q.1) 0 h0
  rw [hr,mul_zero,zero_mul,add_zero] at hb
  rw [dist_eq_norm]
  change ‖h.back q.1 q.2 - h.back p.1 p.2‖ < ε
  rw [h.back_eq hp.1,h.back_eq hq.1]
  exact lt_of_le_of_lt hb hh
end Box
end Picard
end
end CoulombR3.Section2.Background
