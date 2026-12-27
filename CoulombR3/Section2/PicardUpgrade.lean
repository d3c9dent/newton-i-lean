import CoulombR3.Section2.PicardInterpolation
import CoulombR3.Section2.PicardLifespan
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {p : PhasePoint → ℝ} {R L T : ℝ} (a : Seed p R L) (hk : K R L*T ≤ 1/2)

def iter (n : ℕ) := (a.seq hk n).val
def D1 (n : ℕ) (t : ℝ) := fderiv ℝ (iter a hk n t)
def D2 (n : ℕ) (t : ℝ) := fderiv ℝ (D1 a hk n t)

theorem first_bound (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : PhasePoint) :
    ‖D1 a hk n t x‖ ≤ L := by
  have h := (a.seq hk n).property
  exact norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
    (show LipschitzWith ⟨L,h.pos⟩ (iter a hk n t) from
      LipschitzWith.of_dist_le_mul fun y z => by
        rw [dist_eq_norm,dist_eq_norm]; exact h.lip t ht y z)

theorem upgrade_iterates {f : ℝ → PhasePoint → ℝ}
    (rate : ∀ n t, t ∈ Icc 0 T → ∀ z, ‖iter a hk n t z - f t z‖ ≤ err L n)
    (reg : ∀ n, PhaseRegular T (iter a hk n))
    {A : ℝ} (ha : 0 ≤ A)
    (lip : ∀ n t, t ∈ Icc 0 T → ∀ x y, ‖D2 a hk n t x - D2 a hk n t y‖ ≤ A*‖x-y‖) :
    PhaseRegular T f := by
  have hl := zero_le_one.trans a.l
  have h1 (n t) (ht : t ∈ Icc 0 T) (x) :
      HasFDerivAt (iter a hk n t) (D1 a hk n t x) x := ((reg n).diff t ht x).hasFDerivAt
  have h2 (n t) (ht : t ∈ Icc 0 T) (x) :
      HasFDerivAt (D1 a hk n t) (D2 a hk n t x) x := ((reg n).diff2 t ht x).hasFDerivAt
  have hu : TendstoUniformlyOn (fun n => uncurry (iter a hk n)) (uncurry f) atTop (Icc 0 T ×ˢ univ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [(vanishes L).eventually (gt_mem_nhds he)] with n hn
    intro q hq
    rw [dist_comm,dist_eq_norm]
    exact (rate n _ hq.1 _).trans_lt hn
  have hL (n t) (ht : t ∈ Icc 0 T) (x y) :
      ‖D1 a hk n t x - D1 a hk n t y‖ ≤ (A*1 + 2*L/1)*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (h2 n t ht z).hasFDerivWithinAt)
      (fun z _ => interpolate ha hl one_pos (h2 n t ht) (first_bound a hk n t ht) (lip n t ht) z)
      convex_univ (mem_univ y) (mem_univ x)
  obtain ⟨d,ud,cd,hd⟩ := upgrade (by positivity : 0 ≤ A*1 + 2*L/1) hu h1
    (fun n => (reg n).cont) hL
  obtain ⟨dd,_,cdd,hdd⟩ := upgrade ha ud h2 (fun n => (reg n).cont2) lip
  have eq (t) (ht : t ∈ Icc 0 T) : fderiv ℝ (f t) = d t := funext fun x => (hd t ht x).fderiv
  refine ⟨fun t ht x => (hd t ht x).differentiableAt,cd.congr ?_,?_,cdd.congr ?_⟩
  · intro q hq
    exact (hd _ hq.1 _).fderiv
  · intro t ht x
    rw [eq t ht]
    exact (hdd t ht x).differentiableAt
  · intro q hq
    simp only [eq _ hq.1]
    exact (hdd _ hq.1 _).fderiv

theorem classic_of_iterates (ht : 0 < T) (hn : ∀ z, 0 ≤ p z)
    (hp : IsProbabilityMeasure (phaseDensity p))
    (reg : ∀ n, PhaseRegular T (iter a hk n))
    {A : ℝ} (ha : 0 ≤ A)
    (lip : ∀ n t, t ∈ Icc 0 T → ∀ x y, ‖D2 a hk n t x - D2 a hk n t y‖ ≤ A*‖x-y‖) :
    ∃ P : ClassicalDensity T, P.f 0 = p ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : PositiveData s s, B.f = P.f ∧ B.E = selfField P.f := by
  obtain ⟨f,h,he,hr⟩ := a.limit_exists hk
  have H : Mild p R L T f := ⟨h,he⟩
  obtain ⟨P,hP⟩ := H.classical ht hn hp (upgrade_iterates a hk hr reg ha lip)
  exact ⟨P,by rw [hP,H.initial ht.le],P.has_background ht⟩
end Picard
end
end CoulombR3.Section2.Background
