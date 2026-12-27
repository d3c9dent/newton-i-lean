import CoulombR3.Section3.OrbitImplicit
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable {n : ℕ} {x y : State n} {a : ℝ}

open Section1.TestGroup
abbrev Network (n : ℕ) := Fin n → Fin n → Op R3

def bonds (x y : State n) : Network n := fun i j =>
  if i = j then 0 else secantMat n (diff x i j) (diff y i j)

def system (A : Network n) : Op (State n) :=
  LinearMap.toContinuousLinearMap (show State n →ₗ[ℝ] State n from
  { toFun := fun z i => ((z i).2,∑ j, A i j (diff z i j))
    map_add' := by
      intro v w
      funext i
      apply Prod.ext
      · simp
      · simp [diff,add_sub_add_comm,map_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r v
      funext i
      apply Prod.ext
      · simp
      · simp [diff,map_smul,Finset.smul_sum,Finset.sum_sub_distrib,smul_sub] })

lemma system_at (A : Network n) (z : State n) (i : Fin n) :
    system A z i = ((z i).2,∑ j, A i j (diff z i j)) := rfl

theorem system_cont : Continuous (system (n:=n)) := by
  rw [continuous_clm_apply]
  intro z
  apply continuous_pi
  intro i
  simp only [system_at]
  fun_prop

theorem sec_cont {z w : R3} (hn : 0 < (n:ℝ)) (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) :
    ContinuousAt (fun p : R3 × R3 => secantMat n p.1 p.2) (z,w) := by
  rw [continuousAt_clm_apply]
  intro r
  simp only [secantMat,smul_apply,sub_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  fun_prop (disch := first | exact hz.ne' | exact hw.ne' | positivity)

theorem bonds_cont (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (hy : y ∈ safe 0) :
    ContinuousAt (fun p : State n × State n => bonds p.1 p.2) (x,y) := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  by_cases h : i = j
  · simp [bonds,h,continuousAt_const]
  simp only [bonds,ite_eq_right h]
  have c : ContinuousAt (fun p : State n × State n => (diff p.1 i j,diff p.2 i j)) (x,y) := by
    unfold diff; fun_prop
  exact (sec_cont hn (hx i j h) (hy i j h)).comp (f:=fun p : State n × State n => (diff p.1 i j,diff p.2 i j)) c

theorem rhs_sub (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (hy : y ∈ safe 0) :
    rhs x - rhs y = system (bonds x y) (x-y) := by
  funext i
  rw [system_at,Pi.sub_apply,rhs,rhs,Prod.mk_sub_mk,Pi.sub_apply]
  refine Prod.ext rfl ?_
  dsimp only
  rw [← smul_sub,← Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j; simp [diff,bonds]
  rw [coulombK_sub_eq_secantMat hn.ne' (norm_pos_iff.mp (hx i j h)) (norm_pos_iff.mp (hy i j h))]
  simp only [diff,Pi.sub_apply,Prod.fst_sub,sub_sub_sub_comm,bonds,ite_eq_right h]

lemma bonds_bound (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (hy : y ∈ safe 0)
    (i j : Fin n) (ne : i ≠ j) :
    ‖bonds x y i j‖ ≤ secantKernel 2 n ‖diff x i j‖ ‖diff y i j‖ := by
  rw [bonds,ite_eq_right ne]
  exact ContinuousLinearMap.opNorm_le_bound _ (by unfold secantKernel; positivity)
    (norm_secantMat_apply_le hn (norm_pos_iff.mp (hx i j ne)) (norm_pos_iff.mp (hy i j ne)))

end
end CoulombR3.Section3.Orbit
