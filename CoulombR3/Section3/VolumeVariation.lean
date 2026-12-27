import CoulombR3.Section3.PinsClock
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {H : G.Subgraph} {C T : ℝ} {k : ℕ}

theorem variation {x y : ℕ → ℝ} {δ : ℕ → ℝ}
    (h : ∀ i < k, |y i - x i| ≤ δ i)
    (b : ∀ j : ℕ, j ≤ 1 → (∑ i ∈ Finset.range (k-1), δ (i+j)) ≤ C) :
    pathVar k y ≤ pathVar k x + 2*C := by
  have u (i) (m : i ∈ Finset.range (k-1)) :
      |y i-y (i+1)| ≤ |x i-x (i+1)| + δ i + δ (i+1) := by
    have a := Finset.mem_range.mp m
    have b₀ := abs_le.mp (h i (by omega))
    have b₁ := abs_le.mp (h (i+1) (by omega))
    rw [abs_le]
    constructor <;> linarith only [b₀.1,b₀.2,b₁.1,b₁.2,le_abs_self (x i-x (i+1)),neg_le_abs (x i-x (i+1))]
  apply (Finset.sum_le_sum u).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  unfold pathVar
  have q := b 0 zero_le_one
  simp only [Nat.add_zero] at q
  linarith only [q,b 1 le_rfl]

theorem change_tracks {u t : Sym2 V → ℝ} (a : Pins.Tracks H T u C)
    (b : Finset (Sym2 V)) (tp : 0 ≤ T)
    (bound : ∀ j ∈ H.edgeSet, u j ≤ T ∧ t j ≤ T)
    (same : ∀ j ∈ H.edgeSet, j ∉ b → t j = u j) :
    Pins.Tracks H T t (C + 2*b.card) := by
  intro k v inj adj
  let e := fun i => s(v i,v (i+1))
  let δ := fun i => if e i ∈ b then T else 0
  have d (i) (hi : i < k) : |max (t (e i)) 0 - max (u (e i)) 0| ≤ δ i := by
    have m : e i ∈ H.edgeSet := adj _ hi
    by_cases h : e i ∈ b
    · have p := bound _ m
      simp only [δ,ite_eq_left h]
      exact abs_sub_le_iff.mpr ⟨sub_le_self _ (le_max_right ..) |>.trans (max_le p.2 tp),
        sub_le_self _ (le_max_right ..) |>.trans (max_le p.1 tp)⟩
    simp [δ,h,same _ m h]
  have cost (j : ℕ) (m : j ≤ 1) :
      (∑ i ∈ Finset.range (k-1), δ (i+j)) ≤ (b.card:ℝ)*T := by
    let I := (Finset.range (k-1)).filter fun i => e (i+j) ∈ b
    have c : I.card ≤ b.card := by
      apply Finset.card_le_card_of_injOn (fun i => e (i+j)) (fun _ hi => (Finset.mem_filter.mp hi).2)
      intro i hi l hl eq
      have qi := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have ql := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      rcases Sym2.eq_iff.mp eq with ⟨p,r⟩|⟨p,r⟩
      · have := inj (show i+j ≤ k by omega) (show l+j ≤ k by omega) p; omega
      have := inj (show i+j ≤ k by omega) (show l+j+1 ≤ k by omega) p
      have := inj (show i+j+1 ≤ k by omega) (show l+j ≤ k by omega) r
      omega
    simp only [δ,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) tp
  apply (variation d cost).trans
  rw [add_mul,mul_assoc]
  exact add_le_add_left (a k v inj adj) _

end
end CoulombR3.Section3.TreeVolume
