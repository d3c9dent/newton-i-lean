import CoulombR3.Section3.CoordinatesResolvent
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

abbrev Force (a : ℝ) (V : Set (Fin n)) := V → Path a (State n →L[ℝ] R3)

def fire (i : V) : R3 →L[ℝ] State n :=
  ContinuousLinearMap.pi (fun j => if j = i.val then ContinuousLinearMap.inr ℝ R3 R3 else 0)

lemma fire_apply (i : V) (v : R3) (j : Fin n) :
    fire i v j = (0,if j = i.val then v else 0) := by
  by_cases h : j = i.val <;> simp [fire,h]
  rfl

def rowForce (i : V) (g : State n →L[ℝ] R3) : Op (State n) :=
  (fire i).comp g

def boost (g : Force a V) : Path a (Op (State n)) :=
  ⟨fun t => ∑ i, rowForce i (g i t),by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.clm_comp (g i).continuous⟩

lemma boost_apply (ha : 0 ≤ a) (g : Force a V) (t : ℝ) (x : State n) :
    curve ha (boost g) t x = ∑ i, fire i (curve ha (g i) t x) := by
  let l := ContinuousLinearMap.apply ℝ (State n) x
  exact map_sum l (fun i => rowForce i (g i (projIcc 0 a ha t))) _

def Accelerations (g : Force a V) := ∀ i u v, g i u (fire i v) = 0

lemma tr_sum {ι : Type} [Fintype ι] [FiniteDimensional ℝ E] (X : ι → Op E) :
    tr (∑ i, X i) = ∑ i, tr (X i) := by
  have e : (∑ i, X i).toLinearMap = ∑ i, (X i).toLinearMap := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.sum_apply]
    exact map_sum (ContinuousLinearMap.apply ℝ E z) X _
  simp only [tr,e,map_sum]

theorem tr_rows (g : Force a V) (s : Seg a) (D : Op (State n)) :
    tr ((boost g s).comp D) = ∑ i, tr (((g i s).comp D).comp (fire i)) := by
  have eq : (boost g s).comp D = ∑ i, rowForce i ((g i s).comp D) := by
    apply ContinuousLinearMap.ext
    intro x
    let l (z : State n) := ContinuousLinearMap.apply ℝ (State n) z
    exact (map_sum (l (D x)) (fun i => rowForce i (g i s)) _).trans
      (map_sum (l x) (fun i => rowForce i ((g i s).comp D)) _).symm
  rw [eq,tr_sum]
  exact Finset.sum_congr rfl (fun i _ => cycle (fire i) _)

lemma boost_trace {g : Force a V} (hg : Accelerations g) (s : Seg a) :
    tr (boost g s) = 0 := by
  change tr ((boost g s).comp (ContinuousLinearMap.id ℝ _)) = _
  rw [tr_rows]
  apply Finset.sum_eq_zero
  intro i _
  have e : ((g i s).comp (ContinuousLinearMap.id ℝ _)).comp (fire i) = 0 :=
    ContinuousLinearMap.ext (hg i s)
  rw [e,tr]
  exact map_zero (LinearMap.trace ℝ R3)

lemma tr_bound (D : Op R3) {b : ℝ} (h : ∀ x : R3, ‖x‖ ≤ 1 → ‖D x‖ ≤ b) : |tr D| ≤ 3*b := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [tr,LinearMap.trace_eq_sum_inner _ e]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have c (j) (_ : j ∈ Finset.univ) : |inner ℝ (e j) (D (e j))| ≤ b := by
    apply (abs_real_inner_le_norm ..).trans
    rw [e.orthonormal.1 j,one_mul]
    exact h (e j) (e.orthonormal.1 j).le
  exact (Finset.sum_le_sum c).trans (by simp)

end
end CoulombR3.Section3.Coordinates
