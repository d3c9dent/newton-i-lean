import NewtonI.Occupation.Weight

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

def core (A : Cover.Family) := A.M+A.D.B.Emax+1
def deep (e : Edge A.n) := R.passing e ∧ 1 ≤ R.G.θ e

lemma eps_one : R.ε ≤ 1 := by
  have hs := R.L.hlamStar_lt
  norm_num at hs
  exact Real.rpow_le_one_of_one_le_of_nonpos R.one (by linarith : -(1/2:ℝ)+R.L.lamStar ≤ 0)

lemma field_integral (i : Fin A.n) (ht : t ∈ R.P.J) :
    ‖∫ z in (0:ℝ)..t, R.P.E i z‖ ≤ A.D.B.Emax := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z _ => A.D.B.hE_bound_global z (R.P.X i z))).trans
  rw [sub_zero,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right A.D.B.hEmax ((R.P.full ht).2.trans A.D.B.hT_le_one)

lemma removed (ht : t ∈ R.P.J) (h : ‖R.P.prim i j t‖ ≤ R.ε) :
    ‖R.P.V i t-R.P.push i j t‖ ≤ core A := by
  have he : R.P.V i t - R.P.push i j t =
      (R.P.x i).2 + (∫ z in (0:ℝ)..t, R.P.E i z) + R.P.prim i j t := by
    rw [Prefix.prim,Prefix.U,intervalIntegral.integral_add
      (((R.P.cforce i j).mono (uIcc_subset_Icc R.P.zero ht)).intervalIntegrable)
      (((R.P.cE i).mono (uIcc_subset_Icc R.P.zero ht)).intervalIntegrable),push]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_snd_le (R.P.x i)).trans (R.init.compact i))
      (R.field_integral i ht))) (h.trans R.eps_one))

lemma angular (h : R.deep e) : R.G.angle R.L e :=
  ⟨h.1.1,(Real.rpow_le_one_of_one_le_of_nonpos R.one (neg_nonpos.mpr R.L.chi_pos.le)).trans h.2⟩

lemma matching_deep (s : R.Stopped) (h : R.deep e) (h' : R.deep f)
    (he : e.touch i) (hf : f.touch i) : e = f := by
  by_contra hn
  exact (R.proposition_local s).angle e (R.angular h) f (R.angular h')
    (R.adj.mpr (Edge.adj_iff.mpr ⟨hn,i,he,hf⟩))

lemma high_errors (s : R.Stopped) (h : R.deep e) : R.P.Controlled e.l e.r R.ε :=
  R.neighbors_small s ((R.proposition_local s).neighbors _ (R.angular h))

lemma center (s : R.Stopped) (h : R.deep e) (ht : t ∈ R.P.J) :
    ‖R.P.V e.l t + R.P.V e.r t‖ ≤ 2*core A := by
  obtain ⟨hl,hr⟩ := R.high_errors s h t ht
  have he : R.P.push e.r e.l t = -R.P.push e.l e.r t := by
    unfold push
    simp_rw [show R.P.force e.r e.l = fun r => -R.P.force e.l e.r r from
      funext fun _ => pairForce_antisymmetric _ e.l e.r,intervalIntegral.integral_neg]
  rw [two_mul]
  have hh := norm_add_le _ _ |>.trans (add_le_add (R.removed ht hl) (R.removed ht hr))
  rw [he,sub_neg_eq_add,show R.P.V e.l t - R.P.push e.l e.r t +
    (R.P.V e.r t + R.P.push e.l e.r t) = R.P.V e.l t + R.P.V e.r t by abel] at hh
  exact hh

lemma member (x y : R3) : 2*‖x‖ ≤ ‖x+y‖+‖x-y‖ := by
  have he := norm_add_le (x+y) (x-y)
  rwa [show x+y+(x-y) = (2:ℝ) • x by module,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at he

lemma by_center (s : R.Stopped) (h : R.deep e) (hi : e.touch i) (ht : t ∈ R.P.J) :
    2*‖R.P.V i t‖ ≤ 2*core A + ‖R.P.v e.l e.r t‖ := by
  have he := R.center s h ht
  rcases hi with hi|hi <;> subst i
  · exact (member _ (R.P.V e.r t)).trans (add_le_add he le_rfl)
  · have ha := member (R.P.V e.r t) (R.P.V e.l t)
    rw [add_comm (R.P.V e.r t),norm_sub_rev] at ha
    exact ha.trans (add_le_add he le_rfl)

end
end NewtonI.Physical.Trial
