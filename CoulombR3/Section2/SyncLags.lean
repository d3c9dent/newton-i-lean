import CoulombR3.Section2.SyncTests
import CoulombR3.Section2.SyncJoin
import CoulombR3.Section2.DominantTrees
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
open CoulombR3.Section1
set_option maxHeartbeats 2000000

lemma budget {A B a : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 1 ≤ B) :
    ∀ᶠ N : ℝ in atTop, A*Real.log N^2*N^(-2*a) ≤ 1/4 ∧
      (2*B*(A*Real.log N^2)+1)*N^(-2*a) < 1/2 := by
  have bp : 0 < B := by linarith
  filter_upwards [eventually_log_mul_rpow_small ha (show 0 ≤ 2*B*A+1 by positivity)
    (show (0:ℝ)<1/4 by norm_num), eventually_log_mul_rpow_small (K:=1) ha zero_le_one zero_lt_one,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop (1:ℝ)]
    with N u v l n
  have np : 0 < N := by linarith
  have f := mul_le_mul u v (by have : 0 < Real.log N := (zero_lt_one.trans_le l); positivity) (by norm_num)
  have g : (2*B*A+1)*Real.log N^2*N^(-2*a) ≤ 1/4 := by
    rw [show -2*a = -a + -a by ring,Real.rpow_add np]
    linarith only [f]
  have lt : 1 ≤ Real.log N^2 := by nlinarith
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith : A ≤ 2*B*A+1) (sq_nonneg _)) (by positivity)) g
  · exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [lt] : 2*B*(A*Real.log N^2)+1 ≤ (2*B*A+1)*Real.log N^2)
      (by positivity)) g) (by norm_num)

noncomputable def size (g : ℕ) (b : ℝ) := ⌈10^4*((g:ℝ)+1)^2/b⌉₊

theorem lemma_2_10_lags {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ A L : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    (hA : 0 < A) (hL : 1 ≤ L) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] (F : Finset (Sym2 V))
    (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ R, rankSum F (weightP (G:=(⊤ : SimpleGraph V)) (N^ζ) c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ (q : Sym2 V → ℝ → ℝ), (∀ e, Monotone (q e)) →
    ¬ Test (· < ·) ⊤ q w k (N^(-a)) (N^b) (N^(-2*a)) →
    ∀ h τ : Sym2 V → ℝ, (∀ e, N^ζ < w e → 0 < h e ∧ Window (q e) (h e) (τ e) (A*Real.log N^2) L) →
    ∀ (D : SimpleGraph V), graphNullity D ≤ R → ∀ {n : ℕ} (s : Sym2 V → ℝ) (E : Fin n → Sym2 V),
    Sorted D s E → ∀ J, Shortest (gap (s ∘ E)) R J →
    let U := cyclic (above D w (N^ζ))
    U.card ≤ R*k ∧ (∏ j ∈ J, min 1 (N^ζ * gap (s ∘ E) j)) ≤
      capFactor (N^ζ) w (⊤ : D.Subgraph) * ∏ e ∈ U, (1 + |s e - τ e| / h e) := by
  intro R k
  have bp := ha.trans hab
  have zp := bp.trans hb
  have big : 1+δ' ≤ ((k-1:ℕ):ℝ)*ζ := by
    let g := firstRank (K:=K) (by omega) δ (-30)
    have u : 10^4*((g:ℝ)+1)^2 ≤ (k:ℝ)*b := (div_le_iff₀ bp).mp (Nat.le_ceil _)
    have v : 10000 ≤ (k:ℝ)*ζ := by
      have gg : 0 ≤ (g:ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg (α:=ℝ) k)]
    have f : (k:ℝ) ≤ ((k-1:ℕ):ℝ)+1 := by exact_mod_cast (show k ≤ (k-1)+1 by omega)
    linarith [mul_le_mul_of_nonneg_right f zp.le]
  filter_upwards [small_tree29 hk hd (hd'.trans hu) hd' k] with B tree
  intro c hc
  filter_upwards [tree c hc,budget ha hA hL,eventually_gt_atTop (1:ℝ)] with N tr bd hn
  intro V _ F w hw m wl hp hs hr q hq safe h τ win D rank n s E ho J hj
  have np : 0 < N := by linarith
  have t := tr (G:=(⊤ : SimpleGraph V)) F (M:=N^ζ) (by positivity) w hw wl hp hs hr
  apply lag_integrated (k:=k) ho rank hj (by positivity) (Real.rpow_le_rpow_of_exponent_le hn.le hb.le)
    (by positivity) (by linarith : 0 ≤ L) bd.1 bd.2 w (fun e _ => hw e) q hq h τ
  · intro e he
    obtain ⟨pos,inc,width⟩ := win e (mem_above.mp he).2
    have mid := inc (show q e (1/2) ∈ Icc (q e (1/10)) (q e (9/10)) from
      ⟨hq e (by norm_num),hq e (by norm_num)⟩)
    exact ⟨pos,width,abs_le.mpr ⟨by linarith [mid.1],by linarith [mid.2]⟩⟩
  · intro S hS
    obtain ⟨u,v⟩ := loop_above hS
    exact (loop_small hn zp (by linarith) big w t S (loop_mono le_top u) v).le
  · rintro ⟨S,u,v,x,y,z⟩
    exact safe ⟨S,loop_mono le_top u,y,z,.inl ⟨v,x⟩⟩

end CoulombR3.Section2.Sync


