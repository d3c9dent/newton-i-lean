import NewtonI.Bulk.Total

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

abbrev powerMass := R.N^(R.q.df/2)
lemma powerMass_one : 1 ≤ R.powerMass := Real.one_le_rpow R.one (half_pos R.q.hf).le

def impulseLimit (K : ℕ) (H M G C : ℝ) := 2*shortMass K H M G C + 28802*K
def velocityLimit (K : ℕ) (H M G C : ℝ) := M + 3*impulseLimit K H M G C
def positionLimit (K : ℕ) (H M E : ℝ) := M + speedLimit K M H E + 12

lemma initial_speed (i : Fin A.n) : ‖R.P.V i 0‖ ≤ A.M := by
  rw [Prefix.V,R.P.regular.initial]
  exact (norm_snd_le (R.P.x i)).trans (R.init.compact i)
lemma incident_mass (s : R.Stopped) (a : R.traceSize) (e : Edge A.n) :
    R.P.I e.l e.r ≤ 28802*R.powerMass := by
  by_cases h : R.passing e
  · apply (R.incident_I s h).trans
    have he : R.G.Q e ≤ 1 := (R.G.path e).scale_upper _ (R.G.path e).zero
    have hu : Real.sqrt (R.G.θ e) ≤ R.powerMass := by
      apply (Real.sqrt_le_sqrt (R.penetration s h)).trans_eq
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul R.nn.le,powerMass]
      congr 1;ring
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) he) ((min_le_right _ _).trans hu)
      (le_min (R.G.θ_pos _).le (Real.sqrt_nonneg _)) (by norm_num)
  · exact ((R.other_I s a.1.1 le_rfl h).trans R.unit_one).trans
      (one_le_mul_of_one_le_of_one_le (by norm_num) R.powerMass_one)

lemma strong_total (s : R.Stopped) (a : R.traceSize) (i : Fin A.n) :
    ∑ j ∈ R.strongSet i, R.P.I i j ≤ (28802*R.q.K)*R.powerMass := by
  apply le_trans (b:=∑ _ ∈ R.strongSet i, 28802*R.powerMass)
  · apply Finset.sum_le_sum
    intro j hj
    rw [← R.P.in_order (R.strong_mem.mp hj).1]
    exact R.incident_mass s a _
  · rw [Finset.sum_const,nsmul_eq_mul,mul_comm 28802 (R.q.K:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (R.strong_retained i)).trans (R.degree s i)))
      (mul_nonneg (by norm_num) (zero_le_one.trans R.powerMass_one))

lemma split_mass (i : Fin A.n) :
    R.allMass i = (∑ j ∈ live i (R.strongSet i), R.P.I i j) +
      ∑ j ∈ R.strongSet i, R.P.I i j := by
  have eq : live i (R.strongSet i) = (Finset.univ.erase i) \ R.strongSet i := by
    ext; simp [live,excluded]
  have hs : R.strongSet i ⊆ Finset.univ.erase i :=
    fun _ h => Finset.mem_erase.mpr ⟨(R.strong_mem.mp h).1.symm,Finset.mem_univ _⟩
  rw [eq,Finset.sum_sdiff hs]

lemma all_mass (x : R.Tested G C D) (i : Fin A.n) :
    R.allMass i ≤ impulseLimit R.q.K A.H A.M G C*R.powerMass := by
  rw [R.split_mass,impulseLimit,add_mul]
  exact add_le_add ((R.weak_total x (R.strong_admissible x.s i)).trans
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) (R.absolute_nn G x.c)) R.powerMass_one))
    (R.strong_total x.s x.trace i)

lemma v_total (i : Fin A.n) (ht : t ∈ R.P.J) : ‖R.P.V i t‖ ≤ A.M + R.allMass i := by
  have hu := R.v_accumulated i ht (left_mem_Icc.mpr ht.1)
  rw [R.accumulated_add i _ ht (left_mem_Icc.mpr ht.1)] at hu
  have hh := hu.trans (Finset.sum_le_sum fun j _ => R.mass_sub i j (Icc_subset_Icc_right ht.2))
  have h := norm_sub_le (R.P.V i t - R.P.V i 0) (-R.P.V i 0)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
  exact h.trans ((add_le_add hh (R.initial_speed i)).trans_eq (add_comm _ _))


end
end NewtonI.Physical.Trial
