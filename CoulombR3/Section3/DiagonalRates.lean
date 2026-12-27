import CoulombR3.Section3.DiagonalChannels
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter

def lengthRate (m n : ℕ) (ε : ℝ) := if m ≤ n then (-40:ℝ) else ε

def Factorials (m R : ℕ) (A c T C L N ε : ℝ) :=
  ∀ n ≤ m, (perEdge C (2*(L*A*Real.log N)))^n * Real.exp (203*(n:ℝ)/c) *
    walkLn R n T ≤ N^lengthRate m n ε

theorem choose_strength {T L c ε : ℝ} (ht : 0 < T) (hl : 0 < L)
    (hc : 0 < c) (he : 0 < ε) (he1 : ε ≤ 1) (R : ℕ) (C : ℝ) :
    ∃ Amax : ℝ, 0 < Amax ∧ ∀ A : ℝ, 0 < A → A ≤ Amax → ∀ᶠ N : ℝ in atTop,
      Factorials ⌈c*Real.log N⌉₊ R A c T C L N ε := by
  let H := 4 * Real.exp (4*C) * L
  have hp : 0 < H := by unfold H; positivity
  refine ⟨(ε/2)/(T*H*Real.exp (244/c)),by positivity,?_⟩
  intro A ha cap
  have sm : 1*T*H*A*Real.exp (244/c) ≤ ε/2 := by
    convert (le_div_iff₀ (by positivity : 0 < T*H*Real.exp (244/c))).mp cap using 1
    ring
  filter_upwards [exterior_factorials R hp.le zero_le_one ha.le hc ht.le he he1 sm,
    eventually_gt_atTop (1:ℝ)] with N fact hn
  let m := ⌈c*Real.log N⌉₊
  have eq : perEdge C (2*(L*A*Real.log N)) = H*A*Real.log N := by unfold perEdge H; ring
  have pos := Real.log_pos hn
  have mp : 0 < m := Nat.ceil_pos.mpr (mul_pos hc pos)
  intro n h
  rw [eq]
  by_cases g : m ≤ n
  · have nm : n = m := le_antisymm h g
    rw [nm,lengthRate,ite_eq_left (le_refl _)]
    simpa only [extWeightB,one_mul] using fact.2.2
  rw [lengthRate,ite_eq_right g]
  by_cases z : n = 0
  · simpa [z,walkLn,walkJn] using Real.one_le_rpow hn.le he.le
  have mem : n ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega,h⟩
  have p := Finset.single_le_sum (f:=extWeightB R H 1 A (Real.log N) c T)
    (fun i _ => extWeightB_nonneg R hp.le zero_le_one ha.le pos.le ht.le i) mem
  simpa only [extWeightB,one_mul] using p.trans fact.2.1

omit [Fintype V] in
lemma branch_rate (r : Rules V) {ε α : ℝ} (_he : 0 < ε) (hu : ε ≤ 1) (ha : 0 < α)
    (n j : ℕ) :
    lengthRate r.n n ε + rate r true ε α j ≤
      if limitHit r true n j then -17 else 3*ε := by
  have non : 0 ≤ α*(j:ℝ) := by positivity
  by_cases rank : rankStop r true j
  · simp [lengthRate,rate,limitHit,rank]
    split <;> linarith
  by_cases len : r.n ≤ n <;> simp [lengthRate,rate,limitHit,rank,len] <;> linarith

def tranche (B Y N ε : ℝ) := N^(3*ε) * B + N^(-17:ℝ)*Y

omit [Fintype V] in
lemma branch_charge (r : Rules V) {B Y N ε α : ℝ}
    (hb : 0 ≤ B) (hy : 0 ≤ Y) (hn : 1 < N) (he : 0 < ε) (hu : ε ≤ 1) (ha : 0 < α)
    (n j : ℕ) :
    N^lengthRate r.n n ε * N^rate r true ε α j * (if limitHit r true n j then Y else B)
      ≤ tranche B Y N ε := by
  have np : 0 < N := by linarith
  rw [← Real.rpow_add np]
  have br := branch_rate r he hu ha n j
  unfold tranche
  split <;> rename_i t
  · rw [ite_eq_left t] at br
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le br) hy)
  rw [ite_eq_right t] at br
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le br) hb) (by positivity)

variable {r : Rules V} {J : Family V} {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
  {k : Kernel V} {s T C A c L U N ε α B Y : ℝ} {w : Sym2 V → ℝ} {R : ℕ}

theorem one_band (tr : Along r J P)
    (env : Envelope r J k s C (2*(L*A*Real.log N)) U w)
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y)
    (n : ℕ) (le : n ≤ r.n) (j : ℕ) (rj : j ≤ R - exteriorRank r.F r.H) :
    ∑ D ∈ channel r J R n j, fibreWeight D k s *
      price (atLimit r) (ENNReal.ofReal B) (ENNReal.ofReal Y) D ≤
        ENNReal.ofReal (2 * front C U T R * tranche B Y N ε) := by
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  let W := 2*(L*A*Real.log N)
  have wp : 0 ≤ W := by unfold W; positivity
  have f0 := front_nn C T R hu
  have g0 : 0 ≤ chargeFactor C W U T R n := by
    unfold chargeFactor perEdge
    positivity [walkLn_nonneg R n (hs.trans ht)]
  have nn : 0 ≤ ∑ D ∈ bags r J n j, ∏ e ∈ D, w e :=
    Finset.sum_nonneg fun D _ => Finset.prod_nonneg fun e _ => hw e
  let z := if limitHit r true n j then Y else B
  have z0 : 0 ≤ z := by unfold z; split <;> assumption
  have eq : (if limitHit r true n j then ENNReal.ofReal Y else ENNReal.ofReal B) =
      ENNReal.ofReal z := by unfold z; split <;> rfl
  apply (channel_cost tr env hc wp hu hw hs ht R n j _ _).trans
  rw [eq,← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg g0 nn))]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bag n le j rj) g0) (by norm_num : (0:ℝ) ≤ 2)) z0)
  calc
    _ = 2 * front C U T R *
        ((perEdge C W ^ n * Real.exp (203*(n:ℝ)/c) * walkLn R n T) *
          N^rate r true ε α j * z) := by unfold chargeFactor; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fact n le)
        (Real.rpow_nonneg np.le _)) z0).trans (branch_charge r hb hy hn he he1 ha n j)

def overhead (m R : ℕ) (C U T : ℝ) :=
  ((m:ℝ)+1)*((R:ℝ)+1)*(2*front C U T R)

theorem series_cost (tr : Along r J P)
    (env : Envelope r J k s C (2*(L*A*Real.log N)) U w)
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y) :
    totalWords (· ∈ permitted r J R) (atLimit r) (twice k) (ENNReal.ofReal B)
      (ENNReal.ofReal Y) s ≤ ENNReal.ofReal (overhead r.n R C U T * tranche B Y N ε) := by
  apply (by_support ..).trans
  rw [← Finset.sum_fiberwise_of_maps_to (s:=permitted r J R) (g:=band r) (t:=bands r R)
    (fun _ h => tr.band_mem h)]
  let M := 2 * front C U T R * tranche B Y N ε
  apply le_trans (b:=∑ _i ∈ bands r R, ENNReal.ofReal M)
  · apply Finset.sum_le_sum
    rintro ⟨n,j⟩ m
    obtain ⟨x,y⟩ := Finset.mem_product.mp m
    exact one_band tr env hw bag fact hc hl hA hu hs ht hn he he1 ha hb hy n
      (Nat.le_of_lt_succ (Finset.mem_range.mp x)) j (Nat.le_of_lt_succ (Finset.mem_range.mp y))
  have np : 0 < N := by linarith
  have nn : 0 ≤ M := by unfold M tranche; positivity [front_nn C T R hu]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => nn)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const,nsmul_eq_mul,bands,Finset.card_product,Finset.card_range,Finset.card_range]
  have count : (((r.n+1)*(R-exteriorRank r.F r.H+1) : ℕ):ℝ) ≤
      ((r.n:ℝ)+1)*((R:ℝ)+1) := by
    push_cast
    gcongr
    exact Nat.sub_le _ _
  exact (mul_le_mul_of_nonneg_right count nn).trans_eq (by unfold M overhead; ring)

lemma log_overhead (R : ℕ) (C : ℝ) (hu : 0 ≤ U) (_ht : 0 ≤ T) (hb : 1 ≤ B)
    (he : 0 < ε) (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, B^2*(1 + overhead ⌈c*Real.log N⌉₊ R C U T) ≤ N^ε := by
  have bp : 0 < B := by linarith
  let a := ((R:ℝ)+1)*(2*front C U T R)
  have ap : 0 ≤ a := by unfold a; positivity [front_nn C T R hu]
  let K := B^2*(1+(c+2)*a)
  have kp : 0 < K := by unfold K; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), (isLittleO_log_rpow_rpow_atTop (1:ℝ) he).bound
      (inv_pos.mpr kp)] with N hn h b
  have lp := Real.log_pos hn
  have np : 0 < N := by linarith
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos lp,abs_of_pos (Real.rpow_pos_of_pos np _)] at b
  have sz : (⌈c*Real.log N⌉₊:ℝ)+1 ≤ (c+2)*Real.log N := by
    linarith [Nat.ceil_lt_add_one (mul_pos hc lp).le]
  apply le_trans _ ((le_inv_mul_iff₀ kp).mp b)
  unfold overhead K
  rw [mul_assoc (B^2) _ (Real.log N),mul_assoc _ _ (2*front C U T R)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
  exact (add_le_add h (mul_le_mul_of_nonneg_right sz ap)).trans_eq (by ring)

lemma overhead_scale (m R : ℕ) (C T : ℝ) (_hu : 0 ≤ U) {F : ℝ} (hf : 1 ≤ F) :
    overhead m R C (U*F) T ≤ overhead m R C U T * F := by
  unfold overhead front
  rw [mul_assoc _ _ F,mul_assoc _ _ F,mul_assoc _ _ F]
  gcongr
  nlinarith

lemma absorb_size {F G : ℝ} (hb : 1 ≤ B) (hf : 1 ≤ F) (hg : 0 ≤ G)
    (hy : 0 ≤ Y) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1)
    (count : B^2*(1+G) ≤ N^ε) :
    B+B*(G*F*tranche B Y N ε) ≤ F * (N^(5*ε)+N^(-14:ℝ)*Y) := by
  have np : 0 < N := by linarith
  have fp : 0 ≤ F := by linarith
  have bp : 0 ≤ B := by linarith
  have hp := Real.one_le_rpow hn.le (by linarith : 0 ≤ 3*ε)
  have one : B ≤ F * (B^2 * N^(3*ε)) := by
    nlinarith only [mul_le_mul hf (mul_le_mul (le_refl (B^2)) hp zero_le_one (sq_nonneg B))
      (by positivity) fp, hb]
  have bg : B*G ≤ N^ε := by
    nlinarith [mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith) hg]
  have main : B^2*(1+G) * N^(3*ε) ≤ N^(5*ε) := by
    apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ N^(3*ε))).trans
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  have rem : B*G*N^(-17:ℝ) ≤ N^(-14:ℝ) := by
    apply (mul_le_mul_of_nonneg_right bg (by positivity : 0 ≤ N^(-17:ℝ))).trans
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  unfold tranche
  linarith only [one,mul_le_mul_of_nonneg_left main fp,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rem hy) fp]

end
end CoulombR3.Section3.Diagonal
