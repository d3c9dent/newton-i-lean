import NewtonI.Start.StarTiny

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

lemma tiny_strict {x : Fin n → Pt} (hn : 1 < (n:ℝ)) (ha : 0 < A)
    (L : A*Real.log n ≤ (n:ℝ)^(1/20:ℝ)) (hb : 0 ≤ b) (b1 : b ≤ 1/10)
    (hv : ν ≤ 1/100) (hk : κ ≤ 1/100)
    (reg : Regular F x) (hg : Good F n A b σ x)
    (low : x ∉ starEvent F n k A ((n:ℝ)^(-1/3+κ)) ((n:ℝ)^(1-ξ/2)) (ξ/2))
    {e : Sym2 (Fin n)} (he : e ∈ special n κ x)
    {G : SimpleGraph (Fin n)} (D : G.Subgraph) (ed : e ∈ D.edgeSet)
    (m : ℕ) (c B : ℝ) (hz : ζ ≤ 1/100) (hp : 0 ≤ α) (hα : α ≤ 1/100) :
    pointed m k n ((n:ℝ)^ζ) c B α (W F n A x) (special n ν x) D <
      (n:ℝ)^ξ * W F n A x e := by
  let t := (n:ℝ)^(1-ξ/2)
  let R := (n:ℝ)^(-1/3+κ)
  let u := augmented F n A R t x
  have np := zero_lt_one.trans hn
  have tp : 0 < t := Real.rpow_pos_of_pos np _
  have wt := (Real.rpow_le_rpow_of_exponent_le hn.le b1).trans (star_heavy hn hk ha L reg e he)
  have ht : t ≤ u e := by
    unfold u
    rw [augmented_eq,star_bump hn hk he]
    exact le_add_of_nonneg_left (mul_nonneg (W_nn hn.le ha F x _) (by split <;> positivity))
  have le (i) : premiumWeight n (W F n A x i) ≤ u i := by
    unfold u
    rw [augmented_eq]
    apply le_add_of_nonneg_right
    induction i using Sym2.ind with | _ j l => exact surplus_nn R tp.le _
  have z := bill_bound m k c B hn.le hz hp hα ha (by unfold heavy; linarith)
    hg (special_heavy hn hv ha L reg) ed wt u le ht tp.le
  refine lt_of_mul_lt_mul_left (z.trans_lt ?_) tp.le
  have p : 0 < W F n A x e := (Real.rpow_pos_of_pos np _).trans_le wt
  have q : stars F n A R t k x < (n:ℝ)^(1+ξ/2) := lt_of_not_ge low
  refine (mul_lt_mul_of_pos_left q p).trans_eq ?_
  rw [←mul_assoc,mul_comm _ (W F n A x e)]
  unfold t
  rw [←Real.rpow_add np]
  ring_nf

end
end NewtonI.Start
