import NewtonI.Local.Margin

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Local
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Weights
open scoped Classical

namespace Edges
variable {ι : Type*} (G : Edges ι) (P : LocalTestParams) {e f : ι}

lemma support_mass (e : ι) :
    (G.μ e).real (Icc (-(G.path e).a) (G.path e).T) = G.w e := by
  let X := G.path e
  let D := (G.extra e).ω
  have hd := X.dd
  have ht := X.time
  have hi : Icc (-X.d) 0 ⊆ Icc (-X.a) X.T :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) ht.le
  have hp : Ioc 0 X.s ⊆ Icc (-X.a) X.T := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc (neg_nonpos.mpr X.back.le) X.duration)
  change D.μ.real (Icc (-X.a) X.T) = D.mass
  rw [D.apply measurableSet_Icc X.dd,inter_eq_right.mpr hi,inter_eq_right.mpr hp,
    Real.volume_real_Icc,zero_sub,neg_neg,max_eq_left hd.le,div_mul_cancel₀ _ hd.ne',
    D.total X.origin hd,Density.pos,intervalIntegral.integral_of_le X.origin]

def left (e : ι) := max (-(G.path e).a) (G.τ e-G.H P/4)
def right (e : ι) := min (G.path e).T (G.τ e+G.H P/4)
def window (e : ι) := Icc (G.left P e) (G.right P e)
lemma H_pos : 0 < G.H P := Real.rpow_pos_of_pos G.nn _
lemma window_mem (e : ι) : G.τ e ∈ G.window P e := by
  have ht := G.nearest e
  have h := G.H_pos P
  exact ⟨max_le (by linarith [(G.path e).back,ht.1]) (by linarith),
    le_min (ht.2.trans (G.path e).duration) (by linarith)⟩

lemma window_cover (e : ι) :
    G.w e ≤ (G.μ e).real (G.window P e) + G.outer e (G.H P/10) := by
  let := (G.extra e).ω.finite
  rw [← G.support_mass e]
  unfold outer
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro t ht
  by_cases hd : G.H P/10 < |t-G.τ e|
  · exact Or.inr hd
  have hv := abs_le.mp (le_of_not_gt hd)
  exact Or.inl ⟨max_le ht.1 (by linarith [hv.1,G.H_pos P]),
    le_min ht.2 (by linarith [hv.2,G.H_pos P])⟩

theorem angular_window {K : ℝ} (S : G.Sizes P K) (t : G.Tests P) (he : G.angle P e)
    (hq : G.N^(-(1/3:ℝ)+P.nu) ≤ G.Q e) :
    G.h e ≤ G.N^(-3*P.nu+P.chi) ∧
    G.testLevel P e < (G.μ e).real (G.window P e) ∧
    G.totalD e (G.window P e) ≤ G.N^(-10*P.chi) := by
  have hd := (Real.rpow_le_rpow_of_exponent_le G.N_one.le
    (show -3*P.chi ≤ -P.chi by linarith [P.chi_pos])).trans he.2
  have hc : G.testLevel P e < (G.μ e).real (G.window P e) := by
    linarith [G.tail_strict P S he.1 hq hd,G.margin P S he,G.window_cover P e]
  refine ⟨(G.angular P S t).2.2 _ he.2 hq,hc,t.interval _ _ _ (le_max_left ..)
    ((G.window_mem P e).1.trans (G.window_mem P e).2) (min_le_left ..) ?_ hq hc⟩
  unfold left right
  linarith [G.H_pos P,le_max_right (-(G.path e).a) (G.τ e-G.H P/4),
    min_le_right (G.path e).T (G.τ e+G.H P/4)]

end Edges

end
end NewtonI.Local
