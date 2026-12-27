import CoulombR3.Section3.PinsVariation
import CoulombR3.Section3.WordsBlocks
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)


variable {T N : ℝ}

lemma bin_step (ht : 0 < T) (hn : 3 ≤ N) (x y : ℝ) (h : x-y < blockLen T N) :
    (wordBin T hn x).val ≤ (wordBin T hn y).val + 1 := by
  have p := blockLen_pos ht hn
  have a : x/blockLen T N < y/blockLen T N + 1 := by
    rw [← sub_lt_iff_lt_add',← sub_div]
    exact (div_lt_one p).mpr h
  have b : x/blockLen T N < ((⌊y/blockLen T N⌋₊ + 2:ℕ):ℝ) := by
    push_cast
    linarith [Nat.lt_floor_add_one (y/blockLen T N)]
  have u := (Nat.floor_lt' (by omega : ⌊y/blockLen T N⌋₊ + 2 ≠ 0)).mpr b
  unfold wordBin
  dsimp only
  omega

lemma bin_gap (ht : 0 < T) (hn : 3 ≤ N) (x y : ℝ) (h : |x-y| < blockLen T N) :
    |((wordBin T hn x).val:ℝ)/blockCount N - ((wordBin T hn y).val:ℝ)/blockCount N|
      ≤ 1/(blockCount N:ℝ) := by
  rw [← sub_div,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a : ((wordBin T hn x).val:ℝ) ≤ (wordBin T hn y).val + (1:ℝ) :=
    by exact_mod_cast bin_step ht hn x y (lt_of_le_of_lt (le_abs_self _) h)
  have b : ((wordBin T hn y).val:ℝ) ≤ (wordBin T hn x).val + (1:ℝ) :=
    by exact_mod_cast bin_step ht hn y x (lt_of_le_of_lt (le_abs_self _) ((abs_sub_comm y x).trans_lt h))
  rw [abs_le]
  constructor <;> linarith

def bins (V : Type) (T : ℝ) {N : ℝ} (hn : 3 ≤ N) (_ : Sym2 V) := wordBin T hn

def Tracks (H : G.Subgraph) (T : ℝ) (t : Sym2 V → ℝ) (C₁₀ : ℝ) :=
  ∀ (k : ℕ) (v : ℕ → V), InjOn v (Iic k) → (∀ i < k, H.Adj (v i) (v (i+1))) →
      pathVar k (fun i => max (t s(v i,v (i+1))) 0) ≤ C₁₀*T

def variationCap (B : ℝ) (M : ℕ) : ℝ := 100*B+2*((M:ℝ)+100)

def Accurate (H : G.Subgraph) (T : ℝ) (hn : 3 ≤ N) (t : Sym2 V → ℝ) (B : ℝ) (M : ℕ) :=
    stampVariation (restamp H (bins V T hn) t) ≤ variationCap B M ∧
    Tracks H T t (4+variationCap B M+200)

lemma close_times {B c : ℝ} {M : ℕ} (ht : 0 < T) (hn : 3 ≤ N)
    (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1)
    (X : ConnStampedSubgraph G (Fin (blockCount N)))
    (sz : graphSizeD c B (Real.log N) X.1 ≤ 100)
    {E : Sym2 V → Set ℝ} {x t : Sym2 V → ℝ} (oldx : x ∈ box (bins V T hn) E X)
    (limit : ∀ e ∈ X.1.sub.edgeSet, t e ≤ T)
    {D : Finset (Sym2 V)} (big : D.card ≤ M)
    (move : ∀ e ∈ X.1.sub.edgeSet, e ∉ D → |t e-x e| < blockLen T N) :
    Accurate X.1.sub T hn t B M := by
  let Y := restamp X.1.sub (bins V T hn) t
  have l := log_pos_of_three_le hn
  have b : (0:ℝ) < blockCount N := Nat.cast_pos.mpr (one_le_blockCount hn)
  have w : (edgeCount X.1:ℝ)/blockCount N ≤ 100 := by
    rw [div_le_iff₀ b]
    apply ((div_le_iff₀ (mul_pos hc l)).mp (max_le_iff.mp sz).1).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_of_le_one_left l.le hc').trans (Nat.le_ceil _)
  have u : stampVariation Y ≤ variationCap B M := by
    have g : stampVariation X.1 ≤ 100*B := (div_le_iff₀ hb).mp (max_le_iff.mp sz).2
    apply le_trans _ (add_le_add g (mul_le_mul_of_nonneg_left
      (add_le_add_right w (M:ℝ)) (by norm_num : (0:ℝ) ≤ 2)))
    apply retain_u (X:=X.1) (Y:=Y) rfl big
    intro e he h
    have eq : Y.stamp e = some (wordBin T hn (t e)) := by simp [Y,restamp,he,bins]
    rw [normStamp,normStamp,eq,(stamp_of_box oldx e he).1]
    exact bin_gap ht hn _ _ (move e he h)
  refine ⟨u,?_⟩
  intro k v inj adj
  have pin (i : ℕ) (hi : i < k) :
      ∃ j, Y.stamp s(v i,v (i+1)) = some j ∧
      (t s(v i,v (i+1)) ∈ blockSet T N (j.val+1) ∨ (j.val = 0 ∧ t s(v i,v (i+1)) ≤ 0)) := by
    let e := s(v i,v (i+1))
    have m : e ∈ X.1.sub.edgeSet := adj i hi
    refine ⟨wordBin T hn (t e),by simp [Y,restamp,bins,e,adj i hi],?_⟩
    rcases le_total 0 (t e) with h|h
    · exact Or.inl ((bin_law ht hn).2.2 T le_rfl (wordBin T hn (t e))
        ⟨⟨h,limit e m⟩,rfl⟩).1
    right
    refine ⟨?_,h⟩
    simp [wordBin,e,Nat.floor_eq_zero.mpr (lt_of_le_of_lt
      (div_nonpos_of_nonpos_of_nonneg h (blockLen_pos ht hn).le) zero_lt_one)]
  apply (path_times ht hn Y v inj adj _ pin).trans
  rw [mul_comm _ T]
  apply mul_le_mul_of_nonneg_left _ ht.le
  have r : 2 * (edgeCount Y:ℝ)/blockCount N ≤ 200 := by
    change 2 * (edgeCount X.1:ℝ)/blockCount N ≤ 200
    rw [mul_div_assoc]
    linarith
  exact add_le_add (add_le_add le_rfl u) r

end
end CoulombR3.Section3.Pins
