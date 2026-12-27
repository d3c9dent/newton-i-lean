import NewtonI.Laws.Errors

/-! Fixed-label path comparison under the original coupling, §9.3.
This is quantitative for every threshold u on the squared mean. -/
open MeasureTheory Set Filter Function
open scoped Classical ENNReal
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
variable {n k : ℕ}

theorem integral_preserved {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} {f : X → Y} (h : MeasurePreserving f P Q)
    {g : Y → ℝ} (hg : Measurable g) : (∫ x, g (f x) ∂P) = ∫ y, g y ∂Q :=
  (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

namespace NewtonBackground
variable (B : NewtonBackground) (hn : 0 < n) (P : Measure PhasePoint) [IsProbabilityMeasure P]

theorem err_sq_integrable (u : ℝ) (i : Fin n) :
    IntegrableOn (fun x => B.err hn x i ^ 2) (B.good hn u) (product P n) := by
  refine (integrable_const ((n:ℝ)*u)).mono'
    ((B.err_measurable hn i).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (B.measurable_good hn u)] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (Finset.single_le_sum (f:=fun j => B.err hn x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (B.sum_err_le hn hx)

theorem integral_err_eq (u : ℝ) (i j : Fin n) :
    (∫ x in B.good hn u, B.err hn x i ^ 2 ∂product P n) =
      ∫ x in B.good hn u, B.err hn x j ^ 2 ∂product P n := by
  have hp := symmetric_restrict (B.symmetric_good hn u) (B.measurable_good hn u)
    P (Equiv.swap j i)
  have he := integral_preserved hp ((B.err_measurable hn j).pow_const 2)
  simpa only [B.err_permute,Equiv.swap_apply_left] using he

/-- The expectation retains the survival factor. -/
theorem integral_err_le (u : ℝ) (i : Fin n) :
    (∫ x in B.good hn u, B.err hn x i ^ 2 ∂product P n) ≤
      (product P n).real (B.good hn u) * u := by
  have hi := B.err_sq_integrable hn P u
  have hs := setIntegral_mono_on (μ:=product P n)
    (f:=fun x => ∑ j, B.err hn x j ^ 2) (g:=fun _ => (n:ℝ) * u)
    (integrable_finsetSum _ fun j _ => hi j) (integrable_const _)
    (B.measurable_good hn u) (fun _ hx => B.sum_err_le hn hx)
  rw [integral_finsetSum _ (fun j _ => hi j),setIntegral_const,smul_eq_mul] at hs
  simp_rw [fun j => B.integral_err_eq hn P u j i] at hs
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm _ (n:ℝ)] at hs
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp hs

theorem fixed_label_cost {u : ℝ} (hu : 0 ≤ u) (f : Fin k → Fin n) :
    (∫ x in B.good hn u, ∑ j, B.err hn x (f j) ^ 2 ∂product P n) ≤ (k:ℝ)*u := by
  rw [integral_finsetSum _ (fun j _ => B.err_sq_integrable hn P u (f j))]
  calc
    _ ≤ ∑ _ : Fin k, u := Finset.sum_le_sum fun i _ =>
      (B.integral_err_le hn P u (f i)).trans
        (mul_le_of_le_one_left hu (prob_real_le _ _))
    _ = _ := by simp

def badPaths (hk : k ≤ n) (r : ℝ) : Set (State n) :=
  (domain B.T)ᶜ ∪ {x | ∃ i : Fin k, r ≤
    dist (paths hn B.T x (i.castLE hk)) (B.path (x (i.castLE hk)))}

theorem badPaths_measurable (hk : k ≤ n) (r : ℝ) : MeasurableSet (B.badPaths hn hk r) := by
  refine (open_domain hn B.hT.le).measurableSet.compl.union ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion (fun i => measurableSet_le measurable_const ?_)
  have hp : Measurable (fun x => paths hn B.T x (i.castLE hk)) :=
    Particles.path_measurable hn B.hT.le _
  have hq : Measurable (fun x : State n => B.path (x (i.castLE hk))) :=
    B.path_measurable.comp (measurable_pi_apply _)
  exact hp.dist hq

theorem badPaths_bound {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (hk : k ≤ n) :
    (product P n).real (B.badPaths hn hk r) ≤
      (product P n).real (B.good hn u)ᶜ + (k:ℝ)*u / r^2 := by
  let A := B.good hn u
  let f := Fin.castLE hk
  let g (x : State n) := ∑ j, B.err hn x (f j) ^ 2
  let C := {x | r^2 ≤ g x}
  have hm : MeasurableSet C := measurableSet_le measurable_const (Finset.measurable_fun_sum _
    fun j _ => (B.err_measurable hn (f j)).pow_const 2)
  have sub : B.badPaths hn hk r ⊆ Aᶜ ∪ (C ∩ A) := by
    intro x hx
    by_cases ha : x ∈ A
    · refine Or.inr ⟨?_,ha⟩
      obtain ⟨i,hi⟩ := hx.resolve_left (not_not.mpr ha.1)
      exact (pow_le_pow_left₀ hr.le (hi.trans (B.dist_le_error hn x _)) 2).trans
        (Finset.single_le_sum (s:=Finset.univ) (f:=fun j => B.err hn x (f j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    · exact Or.inl ha
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ?_))
  rw [← measureReal_restrict_apply hm,le_div_iff₀ (by positivity : 0 < r^2),mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (μ:=(product P n).restrict A) (f:=g)
    (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (integrable_finsetSum _ fun j _ => B.err_sq_integrable hn P u (f j)) _).trans
      (B.fixed_label_cost hn P hu f)

end NewtonBackground
end
end NewtonI
