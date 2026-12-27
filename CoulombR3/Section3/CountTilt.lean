import CoulombR3.Section3.CountLocalTilt
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Counting
open Section1 Section2 SimpleGraph
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {m h n : ℕ} {z U : ℝ}


def totalTilt (D : SimpleGraph V) (m h : ℕ) (S : Finset V) :=
  ∑ a : Tags D m, ∏ v ∈ S, tilt h a v

lemma resample_le [DecidableEq I] (hm : 0 < m) (i : I) (f g : (I → Fin m) → ℝ)
    (k : ℝ) (hk : ∀ a, (∑ j, f (update a i j)) ≤ m * k * g a) :
    ∑ a, f a ≤ k * ∑ a, g a := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  rw [←resample_sum i,←mul_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hk a

set_option maxHeartbeats 320000 in
lemma step (hm : 0 < m) (hh : 1 ≤ h) (hhm : h ≤ 101*m)
    {S : Finset V} {x u v : V} (hx : x ∈ S) (hu : u ∉ S)
    (uv : u ≠ v) (eq : subNhd (core D) x = {u,v}) :
    totalTilt D m h S ≤ (103 / (h:ℝ)) * totalTilt D m h (S.erase x) := by
  have au : D.Adj x u := (doublePrune_le (graph D)).2
    (show (core D).Adj x u from (Finset.mem_filter.mp
      (show u ∈ subNhd (core D) x by simp [eq])).2)
  let e : D.edgeSet := ⟨s(x,u),au⟩
  refine resample_le hm e (fun a => ∏ y ∈ S, tilt h a y)
    (fun a => ∏ y ∈ S.erase x, tilt h a y) (103 / (h:ℝ)) ?_
  intro a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (local_tilt (x:=x) hm hh hhm a uv eq e rfl)
    (Finset.prod_nonneg fun y _ => (Real.exp_pos _).le))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [←Finset.mul_prod_erase _ _ hx]
  apply le_of_eq
  apply congrArg (tilt h (update a e j) x * ·)
  apply Finset.prod_congr rfl
  intro y hy
  obtain ⟨yx,ys⟩ := Finset.mem_erase.mp hy
  rw [tilt,unaffected (x:=x) (u:=u) a e rfl j yx (by rintro rfl; exact hu ys),tilt]

lemma tilt_bound (tr : D.IsTree) (hm : 0 < m) (hh : 1 ≤ h) (hhm : h ≤ 101*m)
    (S : Finset V) (hs : S ⊆ comparisons D) :
    totalTilt D m h S ≤ (103 / (h:ℝ)) ^ S.card * Fintype.card (Tags D m) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp [totalTilt]
  obtain ⟨x,hx,u,v,hu,uv,eq⟩ := terminal_pair tr hs ne
  refine (step hm hh hhm hx hu uv eq).trans ?_
  have b := ih _ (Finset.erase_ssubset hx) ((Finset.erase_subset _ _).trans hs)
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 103 / (h:ℝ))).trans ?_
  rw [←mul_assoc,←pow_succ',Finset.card_erase_add_one hx]

def feasible (D : SimpleGraph V) (m : ℕ) (U : ℝ) :=
  Finset.univ.filter fun a : Tags D m => stampVariation (tagged D a) ≤ U

def prob (D : SimpleGraph V) (m : ℕ) (U : ℝ) : ℝ :=
  ((feasible D m U).card : ℝ) / Fintype.card (Tags D m)

lemma prob_nonneg (D : SimpleGraph V) (m : ℕ) (U : ℝ) : 0 ≤ prob D m U := by
  unfold prob; positivity

lemma feasible_card (tr : D.IsTree) (hm : 0 < m) (hh : 1 ≤ h) (hhm : h ≤ 101*m) :
    ((feasible D m U).card : ℝ) ≤ Real.exp (h * U) *
      ((103 / (h:ℝ)) ^ (comparisons D).card * Fintype.card (Tags D m)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_bound tr hm hh hhm _ (Finset.Subset.refl _))
    (Real.exp_pos _).le)
  rw [feasible,←Finset.sum_boole,totalTilt,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simp only [tilt,←Real.exp_sum,←Real.exp_add,←Finset.mul_sum]
  split
  next ha =>
    have b := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (comparisons D)) (fun v _ _ => vertexVariation_nonneg (tagged D a) v)
    apply Real.one_le_exp_iff.mpr
    rw [neg_mul,←sub_eq_add_neg,←mul_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (b.trans ha))
  next => exact (Real.exp_pos _).le

end
end CoulombR3.Section3.Counting
