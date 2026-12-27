import CoulombR3.Section3.VolumeRate
import CoulombR3.Section2.HardJoined
import CoulombR3.Section2.RoughEdges
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


namespace Kick
open Rotation
variable {N T ρ s t a : ℝ} {K J : KeplerSolution} {p z : RoughPin}


def err (K J : KeplerSolution) (s : ℝ) := ‖K.z s-J.z s‖ + ‖K.v s-J.v s‖
def acc (K : KeplerSolution) (s : ℝ) := (2/K.N) • coulombK (K.z s)
lemma acc_c (k : K.T = T) : ContinuousOn (acc K) (Icc 0 T) := by
  subst T; exact ContinuousOn.smul (M:=ℝ) continuousOn_const K.coulombK_z_cont

lemma diff_increment {x y f g : ℝ → R3}
    (cf : ContinuousOn f (Icc 0 T)) (cg : ContinuousOn g (Icc 0 T))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (p : x t-x s = ∫ r in s..t, f r) (q : y t-y s = ∫ r in s..t, g r) :
    ‖x t-y t‖ ≤ ‖x s-y s‖ + ∫ r in uIoc s t, ‖f r-g r‖ := by
  have h := uIcc_subset_Icc hs ht
  have he : x t-y t = (x s-y s) + ∫ r in s..t, f r-g r := by
    rw [intervalIntegral.integral_sub (cf.mono h).intervalIntegrable
      (cg.mono h).intervalIntegrable,←p,←q]
    abel
  rw [he]
  exact (norm_add_le ..).trans (add_le_add le_rfl intervalIntegral.norm_integral_le_integral_norm_uIoc)

def growth (N ρ T : ℝ) := Real.exp ((1+2/N*(4/ρ^3))*T)

lemma stability (k : K.T=T) (j : J.T=T) (e : K.N=J.N)
    (low : 0 < ρ) (l : ∀ r ∈ Icc 0 T, ρ ≤ ‖K.z r‖ ∧ ρ ≤ ‖J.z r‖)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    err K J t ≤ err K J s * growth K.N ρ T := by
  have kn := K.hN
  let L := 1+2/K.N*(4/ρ^3)
  have lp : 0 ≤ L := by unfold L; positivity
  have ep : 0 ≤ err K J s := by unfold err; positivity
  have zc : ContinuousOn K.z (Icc 0 T) := k ▸ K.hz_cont
  have vc : ContinuousOn K.v (Icc 0 T) := k ▸ K.hv_cont
  have zd : ContinuousOn J.z (Icc 0 T) := j ▸ J.hz_cont
  have vd : ContinuousOn J.v (Icc 0 T) := j ▸ J.hv_cont
  have ec : ContinuousOn (err K J) (Icc 0 T) :=
    (zc.sub zd).norm.add (vc.sub vd).norm
  have b : |t-s| ≤ T := abs_sub_le_iff.mpr ⟨by linarith [ht.2,hs.1], by linarith [hs.2,ht.1]⟩
  refine le_trans (rough_gronwall_unordered hs lp ep ec ?_ t ht)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left b lp)) ep)
  intro u hu
  have d := (uIoc_subset_uIcc (a:=s) (b:=u)).trans (uIcc_subset_Icc hs hu)
  have v := ((vc.sub vd).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set d
  have a := (((acc_c k).sub (acc_c j)).norm.integrableOn_compact
    (μ:=volume) isCompact_Icc).mono_set d
  have h := (ec.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set d
  have vc' := diff_increment vc vd hs hu
    (K.hz_int s (k.symm ▸ hs) u (k.symm ▸ hu)) (J.hz_int s (j.symm ▸ hs) u (j.symm ▸ hu))
  have ac' := diff_increment (acc_c k) (acc_c j) hs hu
    (K.hv_int s (k.symm ▸ hs) u (k.symm ▸ hu)) (J.hv_int s (j.symm ▸ hs) u (j.symm ▸ hu))
  apply (add_le_add vc' ac').trans
  rw [add_add_add_comm]
  simp only [Pi.sub_apply] at v a
  rw [←integral_add v a]
  apply add_le_add le_rfl
  apply setIntegral_mono_on (v.add a) (h.const_mul _) measurableSet_uIoc
  intro r hr
  obtain ⟨l₁,l₂⟩ := l r (d hr)
  change ‖K.v r-J.v r‖ + ‖acc K r-acc J r‖ ≤ L * err K J r
  rw [acc,acc,←e,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (probe_norm_coulombK_sub_le_of_ge low l₁ l₂) (by positivity))).trans
  unfold L err
  linarith only [norm_nonneg (K.z r-J.z r),
    show 0 ≤ 2/K.N*(4/ρ^3)*‖K.v r-J.v r‖ by positivity]

end Kick

end
end CoulombR3.Section3.TreeVolume
