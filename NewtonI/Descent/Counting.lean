import NewtonI.Descent.Bands

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial
variable {r u θ C₀ : ℝ} {i j : ℕ}
open Finset
variable {n : ℕ} {F : ℝ}

def rate (a : ℝ) (v : Band) := a * (3/4:ℝ)^(v.2+1)

lemma tilt_div (v : Band) (a C₀ : ℝ) :
    tilt v * (a / depth C₀ v) = rate (a/C₀) v := by
  rw [tilt,depth,rate,show (3/4:ℝ) = (3/2:ℝ)/2 by norm_num,div_pow (3/2:ℝ) 2]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma geometric (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    ∑ j ∈ range k, a * (3/4:ℝ)^(j+1) ≤ a*3 := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ ha
  simp_rw [pow_succ]
  rw [← sum_mul]
  have h := geom_sum_mul ((3:ℝ)/4) k
  linarith only [h,show 0 ≤ (3/4:ℝ)^k by positivity]

lemma total_rate (ha : 0 ≤ a) (hN : 1 ≤ Real.log N) (r : ℝ) :
    (∑ v ∈ bands N r, rate a v) ≤ 9 * Real.log N * a := by
  rw [bands,Finset.sum_product]
  apply (sum_le_sum (fun i _ => geometric a ha (count (r*Real.log N)))).trans
  rw [sum_const,nsmul_eq_mul,card_range]
  have k : (count (Real.log N) : ℝ) ≤ 3 * Real.log N := by
    have : 0 ≤ Real.log N := by linarith
    unfold count
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*Real.log N by positivity)]
  linarith only [mul_le_mul_of_nonneg_right k ha]

lemma edge_card (n : ℕ) : Fintype.card (Edge n) ≤ n^2 := by
  have m : Fintype.card (Edge n) ≤ Fintype.card (Fin n × Fin n) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  simpa [Fintype.card_prod,sq] using m

lemma all_subsets {X : Type} [Fintype X] (ha : 0 ≤ a) :
    ∑ S ∈ (univ : Finset X).powerset, a^S.card ≤ Real.exp (Fintype.card X * a) := by
  rw [show (∑ S ∈ (univ : Finset X).powerset, a^S.card) =
      (∏ _ : X, (1 + a)) by rw [prod_one_add]; simp]
  rw [prod_const,card_univ,Real.exp_natCast_mul]
  have l : 1 + a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
  exact pow_le_pow_left₀ (by positivity) l _

lemma all_maps {X : Type} [Fintype X] [DecidableEq X] (b : Finset Band) (f : Band → ℝ) :
    ∑ w ∈ Fintype.piFinset (fun _ : X => b), ∏ i, f (w i) =
      (∑ v ∈ b, f v)^(Fintype.card X) := by
  rw [← Finset.prod_univ_sum (fun _ : X => b) (fun _ v => f v),prod_const,card_univ]

lemma count_exp (hn : 0 < (n:ℝ)) (l : 1 ≤ Real.log n) (ha : 0 ≤ a) (r : ℝ) :
    (∑ S ∈ (univ : Finset (Edge n)).powerset,
      ∑ w ∈ Fintype.piFinset (fun _ : S => bands n r), ∏ i, rate (a * (n:ℝ)⁻¹^2) (w i)) ≤
      Real.exp (9 * Real.log n * a) := by
  let z := ∑ v ∈ bands n r, rate (a * (n:ℝ)⁻¹^2) v
  have hz : 0 ≤ z := sum_nonneg fun _ _ => by unfold rate; positivity
  have eq (S : Finset (Edge n)) : (∑ w ∈ Fintype.piFinset (fun _ : S => bands n r),
      ∏ i, rate (a * (n:ℝ)⁻¹^2) (w i)) = z^S.card :=
    (all_maps _ _).trans (by rw [Fintype.card_coe])
  simp_rw [eq]
  apply (all_subsets hz).trans
  apply Real.exp_le_exp.mpr
  have ne : (Fintype.card (Edge n):ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast edge_card n
  apply (mul_le_mul_of_nonneg_right ne hz).trans
  apply (mul_le_mul_of_nonneg_left (total_rate (by positivity : 0 ≤ a * (n:ℝ)⁻¹^2) l r)
    (sq_nonneg (n:ℝ))).trans
  exact le_of_eq (by field_simp)

end
end NewtonI.Descent

