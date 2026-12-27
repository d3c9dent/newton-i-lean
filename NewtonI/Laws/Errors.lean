import NewtonI.Laws.Exchange

/-! Newton-I, (A) and (strong). The sum of the position and velocity norms
is taken before the time supremum, separately at each label. -/
open MeasureTheory Set Filter Function
open scoped Classical ENNReal
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
variable {n k : ℕ} {T : ℝ}

def phaseError (z w : PhasePoint) : ℝ := ‖z.1-w.1‖ + ‖z.2-w.2‖
lemma phaseError_nonneg (z w : PhasePoint) : 0 ≤ phaseError z w :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma norm_le_phaseError (z w : PhasePoint) : ‖z-w‖ ≤ phaseError z w := by
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

lemma euclidean_le_phaseError (z w : PhasePoint) :
    dist (euclidean z) (euclidean w) ≤ phaseError z w := by
  rw [dist_eq_norm,← map_sub]
  apply le_of_sq_le_sq _ (phaseError_nonneg _ _)
  rw [norm_euclidean_sq,Prod.fst_sub,Prod.snd_sub,phaseError]
  nlinarith [mul_nonneg (norm_nonneg (z.1-w.1)) (norm_nonneg (z.2-w.2))]

def costCurve (p q : Path T) : C(Icc 0 T,ℝ) where
  toFun t := phaseError (euclidean.symm (p t)) (euclidean.symm (q t))
  continuous_toFun := by
    have hp := euclidean.symm.continuous.comp p.continuous
    have hq := euclidean.symm.continuous.comp q.continuous
    exact (hp.fst.sub hq.fst).norm.add (hp.snd.sub hq.snd).norm

lemma measurable_costCurve : Measurable (fun pq : Path T × Path T => costCurve pq.1 pq.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have h := euclidean.symm.continuous.comp (ContinuousMap.evalCLM ℝ (M:=Phase) t).continuous
  have hp : Continuous (fun pq : Path T × Path T => euclidean.symm (pq.1 t)) :=
    h.comp continuous_fst
  have hq : Continuous (fun pq : Path T × Path T => euclidean.symm (pq.2 t)) :=
    h.comp continuous_snd
  exact ((hp.fst.sub hq.fst).norm.add (hp.snd.sub hq.snd).norm).measurable

lemma path_dist_le (p q : Path T) : dist p q ≤ ‖costCurve p q‖ := by
  apply (ContinuousMap.dist_le (norm_nonneg _)).mpr
  intro t
  have h := euclidean_le_phaseError (euclidean.symm (p t)) (euclidean.symm (q t))
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.trans ((le_abs_self _).trans ((costCurve p q).norm_coe_le_norm t))

lemma measurable_cost {X : Type*} [MeasurableSpace X] {p q : X → Path T}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => ‖costCurve (p x) (q x)‖) := by
  have hm : Measurable (fun x => costCurve (p x) (q x)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have hp' := euclidean.symm.continuous.measurable.comp
      (ContinuousMap.measurable_iff_eval.mp hp t)
    have hq' := euclidean.symm.continuous.measurable.comp
      (ContinuousMap.measurable_iff_eval.mp hq t)
    exact (hp'.fst.sub hq'.fst).norm.add (hp'.snd.sub hq'.snd).norm
  exact hm.norm

namespace NewtonBackground
variable (B : NewtonBackground) (hn : 0 < n)
def err (x : State n) (i : Fin n) := ‖costCurve (paths hn B.T x i) (B.path (x i))‖
def labelMean (x : State n) := (∑ i, B.err hn x i ^ 2) / n
def good (u : ℝ) : Set (State n) := domain B.T ∩ {x | B.labelMean hn x ≤ u}

lemma err_measurable (i : Fin n) : Measurable (fun x => B.err hn x i) :=
  by
    have hp : Measurable (fun x => paths hn B.T x i) := Particles.path_measurable hn B.hT.le i
    have hq : Measurable (fun x : State n => B.path (x i)) :=
      B.path_measurable.comp (measurable_pi_apply i)
    exact measurable_cost hp hq

lemma err_nonneg (x : State n) (i : Fin n) : 0 ≤ B.err hn x i := norm_nonneg _

theorem dist_le_error (x : State n) (i : Fin n) :
    dist (paths hn B.T x i) (B.path (x i)) ≤ B.err hn x i := path_dist_le _ _

lemma err_permute (σ : Perm n) (x : State n) (i : Fin n) :
    B.err hn (permute σ x) i = B.err hn x (σ i) := by
  unfold err
  rw [paths_permute]
  rfl

theorem labelMean_measurable : Measurable (B.labelMean hn) :=
  (Finset.measurable_fun_sum _ fun i _ => (B.err_measurable hn i).pow_const 2).div_const _

theorem measurable_good (u : ℝ) : MeasurableSet (B.good hn u) :=
  (open_domain hn B.hT.le).measurableSet.inter
    (measurableSet_le (B.labelMean_measurable hn) measurable_const)

theorem symmetric_good (u : ℝ) : SymmetricEvent (B.good hn u) := by
  refine (domain_symmetric B.T).inter ?_
  intro σ x
  change B.labelMean hn (permute σ x) ≤ u ↔ B.labelMean hn x ≤ u
  unfold labelMean
  simp_rw [B.err_permute]
  rw [Equiv.sum_comp σ (fun i => B.err hn x i ^ 2)]

theorem sum_err_le {u : ℝ} {x : State n} (hx : x ∈ B.good hn u) :
    (∑ i, B.err hn x i ^ 2) ≤ (n:ℝ) * u := by
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hx.2

lemma err_eval {x : State n} (hx : x ∈ domain B.T) (i : Fin n) (t : Icc 0 B.T) :
    costCurve (paths hn B.T x i) (B.path (x i)) t =
      phaseError (evolve t x i) (B.Φ t (x i)) := by
  simp [costCurve,paths,Particles.path_eval hn i hx,path]

theorem error_at {x : State n} (hx : x ∈ domain B.T) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    phaseError (evolve t x i) (B.Φ t (x i)) ≤ B.err hn x i := by
  rw [← B.err_eval hn hx i ⟨t,ht⟩]
  exact (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm _ _)

theorem err_le_iff {x : State n} (hx : x ∈ domain B.T) (i : Fin n)
    {r : ℝ} (hr : 0 ≤ r) :
    B.err hn x i ≤ r ↔ ∀ t ∈ Icc 0 B.T, phaseError (evolve t x i) (B.Φ t (x i)) ≤ r := by
  refine ⟨fun h _ ht => (B.error_at hn hx i ht).trans h,fun h => ?_⟩
  refine (ContinuousMap.norm_le _ hr).mpr (fun t => ?_)
  rw [B.err_eval hn hx i,Real.norm_of_nonneg (phaseError_nonneg _ _)]
  exact h _ t.property

theorem mem_good_of_bound {x : State n} (hx : x ∈ domain B.T) {u : ℝ}
    {e : Fin n → ℝ} (h0 : ∀ i, 0 ≤ e i)
    (h : ∀ i t, t ∈ Icc 0 B.T → phaseError (evolve t x i) (B.Φ t (x i)) ≤ e i)
    (hs : (∑ i, e i ^ 2) / n ≤ u) : x ∈ B.good hn u := by
  refine ⟨hx, le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_)
    (Nat.cast_nonneg n)) hs⟩
  intro i _
  exact pow_le_pow_left₀ (B.err_nonneg hn x i) ((B.err_le_iff hn hx i (h0 i)).mpr (h i)) 2

end NewtonBackground
end
end NewtonI
