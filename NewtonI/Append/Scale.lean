import NewtonI.Append.Divide

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Append
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {u v x y : V} {e f : Sym2 V} {n m j R : ℕ}
variable {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ} {M C : ℝ}
variable {D H J : Support V} {F : Finset (Sym2 V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

variable {K L : ℕ} {δ N c B α ε z : ℝ} {high : Prop}

structure Scale (K R L : ℕ) (δ N c B C α ε : ℝ) : Prop where
  growth : 1 < N
  pos : 0 < c
  large : 0 < B
  cost : 0 ≤ C
  eps : 0 < ε
  unit : α ≤ 1
  rank : ∀ j, rankThreshold K δ j ≤ 1+ε
  fall : ∀ j, 0 < j → rankThreshold K δ j ≤ 1+ε-α
  short : ((L+R+2:ℕ):ℝ) ≤ 2*c*Real.log N
  stamps : (C+276)^2/B^2 ≤ ε
  join : 200*B*(C+68*(R+1:ℝ)) + (C+68*(R+1:ℝ))^2 ≤ ε*B^2
  count : ((cells (L+R+2) R).card:ℝ) * Real.exp (203*((R:ℝ)+2)/c) ≤ N^ε

def bound (n : ℕ) (N c z : ℝ) := Real.exp (203*(n:ℝ)/c) * N^z

variable (h : Scale K R L δ N c B C α ε)
include h

theorem gather {ι : Type*} (s : Finset ι) (p q : ι → ℕ)
    (f : ι → ℝ) (z : ℝ) (hl : n ≤ L)
    (hm : ∀ i ∈ s, p i ≤ n+R+2 ∧ q i ≤ R)
    (hy : ∀ a b, a ≤ n+R+2 → b ≤ R → (a:ℝ) ≤ 2*c*Real.log N →
       ∀ t : Finset ι, (∀ i ∈ t, i ∈ s ∧ p i = a ∧ q i = b) →
       ∑ i ∈ t, f i ≤ bound a N c z) :
    ∑ i ∈ s, f i ≤ bound n N c (ε+z) := by
  have hn := zero_lt_one.trans h.growth
  let u := n+R+2
  apply le_trans (layers s (cells u R) (fun i => (p i,q i)) f (bound u N c z)
    (fun i hi => cells_mem.mpr (hm i hi)) ?_)
  · have cc : ((cells u R).card:ℝ) * Real.exp (203*((R:ℝ)+2)/c) ≤ N^ε := by
      apply le_trans _ h.count
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [cells_card,cells_card]
      unfold u
      gcongr
    unfold bound u
    push_cast
    rw [show 203*((n:ℝ)+R+2)/c = 203*(n:ℝ)/c+203*((R:ℝ)+2)/c by ring,
      Real.exp_add,Real.rpow_add hn]
    convert mul_le_mul_of_nonneg_left cc (mul_nonneg (Real.exp_pos (203*(n:ℝ)/c)).le
      (Real.rpow_pos_of_pos hn z).le) using 1 <;> ring
  · rintro ⟨a,b⟩ hmem t hT
    obtain ⟨ha,hb⟩ := cells_mem.mp hmem
    have hs : (a:ℝ) ≤ 2*c*Real.log N := le_trans
      (Nat.cast_le.mpr (show a ≤ L+R+2 by unfold u at ha; omega)) h.short
    apply le_trans (hy a b ha hb hs t (fun i hi => ⟨(hT i hi).1,Prod.mk.inj (hT i hi).2⟩))
    unfold bound
    have := h.pos
    gcongr

lemma weak : C^2/B^2 ≤ ε := by
  have := h.cost
  have := h.large
  exact le_trans (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg B)) h.stamps

omit h in
lemma exp_two (hc : 0 < c) (hn : 0 < N) :
    Real.exp (2*(n:ℝ)/c) * N^z ≤ bound n N c z := by
  unfold bound
  gcongr
  norm_num

end
end NewtonI.Append
