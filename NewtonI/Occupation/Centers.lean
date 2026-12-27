import NewtonI.Occupation.Tail

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix CoulombR3.Section2 NewtonI.Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n} {t u U : ℝ} {i j : Fin A.n}

open Mask
abbrev retained (i : Fin A.n) := Mask.kept R.G.w R.F i
lemma degree (s : R.Stopped) (i : Fin A.n) : (R.retained i).card ≤ R.q.K :=
  (Mask.degree _ s.stars (R.mask s).threshold R.ready.tree i).le

def pair (i : Fin A.n) (k : {j // j ∈ R.retained i}) : Edge A.n :=
  Edge.make ((Mask.mem_kept R.G.w).mp k.property).1

def centers (i : Fin A.n) : Finset ℝ :=
  (((R.retained i).attach).filter (fun k => R.passing (R.pair i k))).image
    (fun k => R.G.τ (R.pair i k))

lemma centers_card (s : R.Stopped) (i : Fin A.n) : (R.centers i).card ≤ R.q.K :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
    (Finset.card_attach.le.trans (R.degree s i)))

lemma center_mem (h : i ≠ j) (hj : j ∈ R.retained i) (hp : R.passing (Edge.make h)) :
    R.G.τ (Edge.make h) ∈ R.centers i :=
  Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hp⟩,rfl⟩

abbrev maskAt (i : Fin A.n) := ξ R.G.w R.F i
def retainedForce (i : Fin A.n) (t : ℝ) :=
  ∑ k ∈ R.retained i, R.maskAt i k • R.P.push i k t
def deviation (i : Fin A.n) (t : ℝ) :=
  R.P.V i t - (∫ v in (0:ℝ)..t, R.P.E i v)

lemma retained_eq (i : Fin A.n) (t : ℝ) : R.retainedForce i t =
    ∑ k, R.maskAt i k • R.P.push i k t := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  by_cases h : i = k
  · subst k
    rw [R.P.push_self,smul_zero]
  · have he : weight R.G.w i k ≤ R.F/2 := le_of_not_ge fun he =>
      hk ((mem_kept _).mpr ⟨h,he⟩)
    rw [maskAt,low _ (zero_lt_one.trans_le R.scale_lower) he,zero_smul]

lemma deviation_eq (i : Fin A.n) (ht : t ∈ R.P.J) :
    R.deviation i t = (R.P.x i).2 + R.P.smooth i (R.maskAt i) t + R.retainedForce i t := by
  rw [deviation,R.retained_eq,R.P.smooth_eq i _ ht,← R.P.vel_eq i ht]
  abel

def Clear (i : Fin A.n) (t u U : ℝ) :=
  ∀ r ∈ R.centers i, ∀ v ∈ uIcc t u, R.W U ≤ |v-r|

lemma retained_oscillation (s : R.Stopped) (l : R.light) (hU : R.Umin ≤ U)
    (ht : t ∈ R.P.J) (hu : u ∈ R.P.J) (ha : R.Clear i t u U) :
    ‖R.retainedForce i u-R.retainedForce i t‖ ≤ (R.q.K:ℝ)*(2*R.unitError U) := by
  have hi := R.U_pos.trans_le hU
  unfold retainedForce
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ R.retained i, 2*R.unitError U := by
      apply Finset.sum_le_sum
      intro j hj
      have h := ((mem_kept _).mp hj).1
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Mask.nn R.G.w R.F i j)]
      apply (mul_le_of_le_one_left (norm_nonneg _) (Mask.one R.G.w R.F i j)).trans
      rw [R.push_oriented h]
      exact R.push_oscillation s l hU ht hu (fun hp => ha _ (R.center_mem h hj hp))
    _ = ((R.retained i).card:ℝ)*(2*R.unitError U) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast R.degree s i)
      (mul_nonneg (by norm_num) (div_nonneg hi.le (D_pos _).le))

lemma deviation_oscillation (s : R.Stopped) (l : R.light) (hU : R.Umin ≤ U)
    (ht : t ∈ R.P.J) (hu : u ∈ R.P.J) (ha : R.Clear i t u U) :
    ‖R.deviation i u-R.deviation i t‖ ≤ U/2000 := by
  have he (x) (hx : x ∈ R.P.J) : ‖R.P.smooth i (R.maskAt i) x‖ ≤ R.unitError U :=
    ((R.mask s).smooth i _ hx).trans (R.smooth_S.trans (R.S_small l hU))
  rw [R.deviation_eq i hu,R.deviation_eq i ht,add_sub_add_comm,add_sub_add_left_eq_sub]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add (he u hu) (he t ht)))
    (R.retained_oscillation s l hU ht hu ha)).trans
  rw [← two_mul]
  exact Occupation.total (R.U_pos.trans_le hU) R.q.K

end
end NewtonI.Physical.Trial
