import CoulombR3.Section2.DominantCost
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2
set_option maxHeartbeats 1600000 in

theorem retained_mass29 {K : ℕ} {δ α ε B c d : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (hp : 0 < α) (he : 0 < ε) (he' : ε < α/10) (k : ℕ)
    (hb : 2 ≤ B) (hb' : 404/B < d) (hbk : 8*(k:ℝ)^2 ≤ ε*B^2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hc' : 300*c*Real.log 2 < ε/2) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    α*(r:ℝ) < 1 →
    (∀ j < r, α < rankThreshold K δ j - rankThreshold K δ (j+1)) →
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ N : ℝ in atTop,
    ∀ {U : Type} [Fintype U] {G : SimpleGraph U}
    [DecidableEq U] [DecidableRel G.Adj]
    (F : Finset (Sym2 U)), (F : Set (Sym2 U)) ⊆ G.edgeSet →
    ∀ (M : ℝ), 0 < M → ∀ (w : Sym2 U → ℝ), (∀ e, 0 < w e) →
    ∀ {m : ℕ} (wl : Sym2 U → Fin m → ℝ), (∀ e l, 0 ≤ wl e l) →
    (∀ e, ∑ l, wl e l = w e) →
    ∀ (q : Sym2 U → Fin m → ℝ), (∀ e l, 0 ≤ q e l) → (∀ e l, q e l ≤ 1) →
    (∀ e, ∑ l, wl e l * q e l ≤ N^(-d) * w e) →
    let W := weightP (G:=G) M c B (Real.log N) w wl
    (∀ j ≤ r, rankSum F W j ≤ N ^ rankThreshold K δ j) →
    ∀ (A : G.Subgraph) (a s : ℕ → ℝ),
    ((∃ i ≤ r, A = ⊥ ∧ rankSum F W i = N ^ rankThreshold K δ i ∧
      a = plain29 i ∧ s = fun _ => N^(-4/(K:ℝ))) ∨
      (A.Connected ∧ A.edgeSet.ncard ≤ k ∧ seedRank29 F A ≤ r ∧
       N^(-2:ℝ) ≤ capFactor M w A * ∏ e ∈ (Set.toFinite A.edgeSet).toFinset, w e ∧
       a = tilt29 N α (seedRank29 F A) ∧ s = fun _ => N^(-4*α))) →
    let n := ⌊300*c*Real.log N⌋₊
    let T := cutoff29 N α ε (rankThreshold K δ)
    let Good : ConnStampedSubgraph G (Fin m) → Prop := fun H =>
      A ≤ H.1.sub ∧ stampedRank F H.1 < g ∧ graphSizeD c B (Real.log N) H.1 ≤ 100 ∧
      (∀ j ≤ r - stampedRank F H.1, extensionWeight F W n H j ≤ T (stampedRank F H.1) j) ∧
      (∀ e ∈ cyclicEdgesOutside A H, s (stampedRank F H.1) ≤ w e)
    1-ρ ≤ ∑ H : ConnStampedSubgraph G (Fin m),
      if Good H then selectionMass F A r a W H * clean29 q H else 0 := by

  intro g r har gap ρ hρ
  have bp : 0 < B := by linarith
  obtain ⟨hkg,hr,hgr⟩ : K < g ∧ 100 ≤ r ∧ 4*g ≤ r := rank_range29 hk hd hu
  have rk : (K:ℝ) ≤ r := by exact_mod_cast (show K ≤ r by omega)
  have kp : (10:ℝ) ≤ K := by exact_mod_cast hk
  have h1 : ε ≤ 1/(K:ℝ) := (le_div_iff₀ (by linarith)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left rk hp.le])
  have h2 : ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left rk hp.le]
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 hk hd hu j).1
  filter_upwards [eventually_gt_atTop 1,plain_rank29 hk hd,budgets29 r he hc hc' hb' hρ,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/c)),
    Real.tendsto_log_atTop.eventually
      (large_square29 (show 0 < ε*c^2 by positivity) (2*(k:ℝ)^2))] with N hn plain budget lp lq
  intro U _ G _ _ F hF M hm w hw m wl hw' hs q hq hq' hbnd W hz A a s family n T Good
  have np : 0 < N := by linarith
  have hw0 : ∀ X, 0 ≤ W X := weightP_nonneg _ _ _ _ _ _ hw'
  let Z := selectionZ F A r a W
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    rcases family with ⟨i,_,_,_,rfl,_⟩|⟨_,_,_,_,rfl,_⟩
    · unfold plain29; split <;> norm_num
    · unfold tilt29; positivity
  have ham : ∀ j ≤ r, a j ≤ N := by
    intro j hj
    rcases family with ⟨i,_,_,_,rfl,_⟩|⟨_,_,_,_,rfl,_⟩
    · unfold plain29; split <;> linarith
    · unfold tilt29
      apply Real.rpow_le_self_of_one_le hn.le
      have h : (j:ℝ) ≤ r := by exact_mod_cast hj
      nlinarith [mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) (seedRank29 F A))]
  have sn : ∀ j, 0 ≤ s j := by
    intro j
    rcases family with ⟨_,_,_,_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩ <;> positivity
  have low : N^(-30:ℝ) ≤ Z ∧ ∀ j, g ≤ j → j ≤ r →
      a j * specifiedRankSum F A W j ≤ N^(-26:ℝ)*Z := by
    unfold Z
    rcases family with ⟨i,hi,rfl,e,rfl,_⟩|⟨conn,size,rank,base,rfl,_⟩
    · have u := plain (A:=G) F hm hc hc1 bp w (fun e => (hw e).le) wl hw' hz i hi e
      erw [plain_z29 F W r i hi]
      refine ⟨u.2.le,?_⟩
      intro j hj _
      erw [plain29,if_neg (by have := u.1; change i < g at this; omega),zero_mul,e]
      positivity
    · have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le (α:=ℝ) |>.mpr size) 2
      have seed := seed_sum_lower_bound F A conn r rank hm hc bp hn w wl hw' hs _ ha
        (by simp [tilt29,seedRank29,mark29])
        (penalty_exponent_le (by positivity) hc bp he (Real.log_pos hn) (by linarith) (by linarith))
      have z : N^(-3:ℝ) ≤ selectionZ F A r (tilt29 N α (seedRank29 F A)) W := by
        refine le_trans ?_ ((mul_le_mul_of_nonneg_left base (Real.rpow_pos_of_pos np (-ε)).le).trans seed)
        rw [← Real.rpow_add np]
        exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
      refine ⟨(Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num : (-30:ℝ) ≤ -3)).trans z,?_⟩
      intro j hj jr
      have t : rankThreshold K δ g ≤ -30 := (first_spec _ _ _).1
      refine (mul_le_mul (ham j jr) ((spec_le29 F A W hw0 j).trans (hz j jr))
        (specifiedRankSum_nonneg hw0 _) np.le).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by positivity))
      rw [← Real.rpow_add np]
      calc
        _ = N^((1:ℝ)+rankThreshold K δ j) := by rw [Real.rpow_add np,Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by linarith [anti.antitone hj])
  have zp : 0 < Z := lt_of_lt_of_le (Real.rpow_pos_of_pos np _) low.1
  have costs := shifts29 F A W hw0 hn hk hd hu gap hp (by linarith : ε ≤ 2*α) h1 h2 hz a ha ham s
    (family.imp_right fun x => ⟨_,x.2.2.2.2⟩) low.1 n
  have high : (∑ j ∈ Finset.Icc g r, a j * specifiedRankSum F A W j) / Z ≤
      ((r:ℝ)+1)*N^(-26:ℝ) := by
    rw [div_le_iff₀ zp,mul_assoc]
    refine le_trans (b:=∑ _j ∈ Finset.Icc g r, N^(-26:ℝ)*Z) (Finset.sum_le_sum ?_) ?_
    · intro j hj; exact low.2 j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.sub_le (r+1) g
  have tail : (N * (((r:ℝ)+1)^2 * N^(4-(100:ℝ)^2/100))) / Z ≤ ((r:ℝ)+1)^2 * N^(-65:ℝ) := by
    rw [div_le_iff₀ zp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low.1 (by positivity))
    rw [mul_assoc,← Real.rpow_add np,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [show (-65:ℝ)+ -30 = 1+(4-(100:ℝ)^2/100) by norm_num,Real.rpow_add np,Real.rpow_one]
  have loss := selection_time29 F hF A g r hm hc hb hn
    (by rw [mul_comm]; exact (div_le_iff₀ hc).mp lp) w hw wl hw' hs a ha ham T
    (by intros; unfold T cutoff29; split <;> positivity) s sn d q hq hq' hbnd zp
    (fun j hj => (hz j hj).trans (Real.rpow_le_rpow_of_exponent_le hn.le (threshold_two hk hd hu j)))
  have bound := (loss.trans (add_le_add (add_le_add (add_le_add high tail) costs) le_rfl)).trans budget
  have arith (x : ℝ) (h : 1-x ≤ ρ) : 1-ρ ≤ x := by linarith
  exact arith _ bound 
end CoulombR3.Section2


