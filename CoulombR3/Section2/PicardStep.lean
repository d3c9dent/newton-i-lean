import CoulombR3.Section2.PicardFlow
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T : ℝ} {f g : ℝ → PhasePoint → ℝ} {p : PhasePoint → ℝ}
structure Seed (p : PhasePoint → ℝ) (R L : ℝ) : Prop where
  r : 4 ≤ R
  l : 1 ≤ L
  cont : Continuous p
  bd : ∀ z, ‖p z‖ ≤ L
  supp : ∀ z, p z ≠ 0 → ‖z‖ ≤ R/4
  lip : ∀ z w, ‖p z - p w‖ ≤ L/2 * ‖z-w‖

theorem compact_bound {E : Type} [NormedAddCommGroup E] {u : PhasePoint → E}
    (h : HasCompactSupport u) (c : Continuous u) : ∃ C : ℝ, ∀ z, ‖u z‖ ≤ C := by
  obtain ⟨C,hc⟩ := (show IsCompact (tsupport u) from h).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 0,fun z => ?_⟩
  by_cases hz : u z = 0
  · rw [hz,norm_zero]; exact le_max_right ..
  exact (hc _ (subset_closure (show z ∈ support u from hz))).trans (le_max_left ..)

theorem seed_of_smooth (hs : HasCompactSupport p) (hc : ContDiff ℝ 1 p) :
    ∃ R L, Seed p R L := by
  obtain ⟨A,hA⟩ := (show IsCompact (tsupport p) from hs).exists_bound_of_continuousOn
    (continuousOn_id (s := tsupport p))
  obtain ⟨B,hB⟩ := compact_bound hs hc.continuous
  obtain ⟨D,hD⟩ := compact_bound (hs.fderiv ℝ) (hc.continuous_fderiv (by decide))
  refine ⟨4*(max A 1),max 1 (max B (2*D)),⟨by linarith [le_max_right A 1],le_max_left ..,
    hc.continuous,fun z => (hB z).trans (le_max_of_le_right (le_max_left ..)),?_,?_⟩⟩
  · intro z hz
    have hh : ‖z‖ ≤ A := hA z (subset_closure (show z ∈ support p from hz))
    linarith [le_max_left A 1]
  · intro z w
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (hc.differentiable (by decide) y).hasFDerivAt.hasFDerivWithinAt)
      (fun y _ => (hD y).trans (by linarith [le_max_right B (2*D),le_max_right (1:ℝ) (max B (2*D))]))
      convex_univ (mem_univ w) (mem_univ z)

def update (p : PhasePoint → ℝ) (h : Box R L T f) (t : ℝ) (z : PhasePoint) := p (h.back t z)

namespace Seed
variable (a : Seed p R L)
include a
theorem init (T : ℝ) : Box R L T (fun _ => p) := by
  have hl := a.l
  refine ⟨⟨by linarith,(a.cont.comp continuous_snd).continuousOn,fun _ _ => a.bd,
    fun t ht z hz => (a.supp z hz).trans (by linarith [a.r])⟩,?_⟩
  exact fun _ _ x y => (a.lip x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem step (hk : K R L*T ≤ 1/2) (h : Box R L T f) : Box R L T (update p h) := by
  refine ⟨⟨h.pos,a.cont.comp_continuousOn (h.back_cont hk),fun _ _ _ => a.bd _,?_⟩,?_⟩
  · intro t ht z hz
    have ht0 := ht.1.trans ht.2
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht0⟩
    have hb := a.supp (h.back t z) hz
    rw [h.back_eq ht] at hb
    have hg := h.grow h0 hk ((h.flow ht).atPhase z 0) t ht
    rw [(h.flow ht).restart (h.flow h0) ht h0 (kp R L).le h.vi h.vlip z ht,
      (h.flow ht).initial ht] at hg
    have hh : 2*mass R*L*T ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (le_max_right ..) ht0).trans hk
    linarith [a.r]
  · intro t ht z w
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
    have hh := h.compare h ht hk (le_refl (0:ℝ)) (by intros; simp) z w 0 h0
    simp only [mul_zero,zero_mul,add_zero] at hh
    unfold update
    rw [h.back_eq ht,h.back_eq ht]
    exact (a.lip _ _).trans ((mul_le_mul_of_nonneg_left hh (half_pos (zero_lt_one.trans_le a.l)).le).trans_eq (by ring))

theorem contract (hk : K R L*T ≤ 1/2) (h : Box R L T f) (k : Box R L T g)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ t ∈ Icc 0 T, ∀ z, ‖f t z - g t z‖ ≤ b)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ‖update p h t z - update p k t z‖ ≤ b/2 := by
  have ht0 := ht.1.trans ht.2
  have hh := h.compare k ht hk hb he z z 0 ⟨le_rfl,ht0⟩
  rw [sub_self,norm_zero,zero_add] at hh
  unfold update
  rw [h.back_eq ht,k.back_eq ht]
  refine (a.lip _ _).trans ((mul_le_mul_of_nonneg_left hh (div_nonneg h.pos (by norm_num))).trans ?_)
  have hi : 2*mass R*L*T ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) ht0).trans hk
  nlinarith only [mul_le_mul_of_nonneg_right hi hb,hb]
end Seed
end Picard
end
end CoulombR3.Section2.Background
