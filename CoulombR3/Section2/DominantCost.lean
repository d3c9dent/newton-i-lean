import CoulombR3.Section2.DominantTimes
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)

noncomputable def cutoff29 (N α ε : ℝ) (t : ℕ → ℝ) (g j : ℕ) :=
  if t (g+j) ≤ -60 then N^(-20:ℝ) else N^(ε-α*j)

noncomputable def cost29 (R n : ℕ) (x : ℝ) :=
  ((R:ℝ)+1)*((((n:ℝ)+1)*2^n)*(((R:ℝ)+1)*x) + ((n:ℝ)+1)^2*(x+x))

lemma cost_bound29 (F : Finset (Sym2 V)) (A : G.Subgraph) (R n : ℕ) (a : ℕ → ℝ)
    (W : C → ℝ) (T : ℕ → ℕ → ℝ) (s : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hz : 0 < selectionZ F A R a W)
    (fwd : ∀ g ≤ R, ∀ j, g+j ≤ R →
      a g * (specifiedRankSum F A W (g+j) / T g j) ≤ x * selectionZ F A R a W)
    (rev : ∀ g ≤ R, ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      a g * s g * specifiedRankSumInt F A W (g-i) ≤ x * selectionZ F A R a W) :
    selectionBound F A R n a W T s ≤ cost29 R n x := by
  let Z := selectionZ F A R a W
  let b := ((n:ℝ)+1)*2^n*(((R:ℝ)+1)*x)+((n:ℝ)+1)^2*(x+x)
  unfold selectionBound
  rw [one_div,inv_mul_le_iff₀ hz]
  refine le_trans (b:=∑ _g ∈ Finset.range (R+1), b * Z) (Finset.sum_le_sum ?_) ?_
  · intro g hg
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
    have a1 := rev g h 1 le_rfl (by decide)
    have a2 := rev g h 2 (by decide) le_rfl
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at a1 a2
    have sum : a g * (∑ j ∈ Finset.range (R-g+1), specifiedRankSum F A W (g+j) / T g j) ≤
        ((R:ℝ)+1)*(x*Z) := by
      rw [Finset.mul_sum]
      refine le_trans (b:=∑ _j ∈ Finset.range (R-g+1), x*Z) (Finset.sum_le_sum ?_) ?_
      · intro j hj
        exact fwd g h j (by have := Finset.mem_range.mp hj; omega)
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hx hz.le)
      exact_mod_cast (show R-g+1 ≤ R+1 by omega)
    have b1 := mul_le_mul_of_nonneg_left sum (show 0 ≤ ((n:ℝ)+1)*2^n by positivity)
    have b2 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (sq_nonneg ((n:ℝ)+1))
    unfold b
    dsimp [Z] at *
    linarith only [b1,b2]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold cost29
  dsimp [b,Z]
  exact le_of_eq (by ring)

lemma steep_cost29 {N ε a z Z : ℝ} (hn : 1 < N) (he : ε ≤ 1) (ha : a ≤ N)
    (hz : z ≤ N^(-60:ℝ)) (hz0 : 0 ≤ z) (hZ : N^(-30:ℝ) ≤ Z) :
    a * (z / N^(-20:ℝ)) ≤ N^(-ε)*Z := by
  have np : 0 < N := by linarith
  refine le_trans (mul_le_mul ha (div_le_div_of_nonneg_right hz (by positivity))
    (div_nonneg hz0 (by positivity)) np.le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by positivity))
  rw [← Real.rpow_sub np,← Real.rpow_add np]
  calc
    _ = N^((1:ℝ)+(-60 - -20)) := by rw [Real.rpow_add np,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)

lemma zterm29 (F : Finset (Sym2 V)) (A : G.Subgraph) (W : C → ℝ) (hw : ∀ X, 0 ≤ W X)
    (R : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (j : ℕ) (hj : j ≤ R) :
    a j * specifiedRankSum F A W j ≤ selectionZ F A R a W :=
  Finset.single_le_sum (f:=fun i => a i * specifiedRankSum F A W i)
    (fun i _ => mul_nonneg (ha i) (specifiedRankSum_nonneg hw i))
    (Finset.mem_range.mpr (by omega))

lemma spec_le29 (F : Finset (Sym2 V)) (A : G.Subgraph) (W : C → ℝ) (hw : ∀ X, 0 ≤ W X)
    (j : ℕ) : specifiedRankSum F A W j ≤ rankSum F W j := by
  apply Finset.sum_le_sum
  intro X _
  split_ifs <;> first | exact le_rfl | exact hw X | tauto


lemma gap29 {K R : ℕ} {δ α : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (gap : ∀ j < R, α < rankThreshold K δ j - rankThreshold K δ (j+1))
    (g j : ℕ) (h : g+j ≤ R) :
    α*j ≤ rankThreshold K δ g - rankThreshold K δ (g+j) ∧
    rankThreshold K δ g - rankThreshold K δ (g+j) ≤ (3/2/(K:ℝ))*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [← Nat.add_assoc,Nat.cast_succ]
    constructor <;> linarith [gap (g+j) (by omega),(rank_step29 hk hd hu (g+j)).2]

noncomputable def plain29 (i j : ℕ) : ℝ := if j=i then 1 else 0

lemma plain_z29 (F : Finset (Sym2 V)) (W : C → ℝ) (R i : ℕ) (hi : i ≤ R) :
    selectionZ F ⊥ R (plain29 i) W = rankSum F W i := by
  unfold selectionZ plain29
  rw [Finset.sum_eq_single i]
  · simp [specifiedRankSum,rankSum]
  · intro j _ h; simp [h]
  · simp [hi]

lemma shifts29 (F : Finset (Sym2 V)) (A : G.Subgraph) (W : C → ℝ) (hw : ∀ X, 0 ≤ W X)
    {K R : ℕ} {N δ α ε : ℝ} (hn : 1 < N) (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (gap : ∀ j < R, α < rankThreshold K δ j - rankThreshold K δ (j+1))
    (hp : 0 < α) (he : ε ≤ 2*α) (he' : ε ≤ 1/(K:ℝ)) (he1 : ε ≤ 1)
    (hz : ∀ j ≤ R, rankSum F W j ≤ N ^ rankThreshold K δ j)
    (a : ℕ → ℝ) (ha : ∀ g, 0 ≤ a g) (ham : ∀ g ≤ R, a g ≤ N)
    (s : ℕ → ℝ)
    (cases : (∃ i ≤ R, A = ⊥ ∧ rankSum F W i = N ^ rankThreshold K δ i ∧
      a = plain29 i ∧ s = fun _ => N^(-4/(K:ℝ))) ∨
      (∃ q, a = tilt29 N α q ∧ s = fun _ => N^(-4*α)))
    (low : N^(-30:ℝ) ≤ selectionZ F A R a W) (n : ℕ) :
    selectionBound F A R n a W (cutoff29 N α ε (rankThreshold K δ)) s ≤ cost29 R n (N^(-ε)) := by
  have np : 0 < N := by linarith
  have zp := lt_of_lt_of_le (Real.rpow_pos_of_pos np _) low
  have ub (j : ℕ) (h : j ≤ R) := (spec_le29 F A W hw j).trans (hz j h)
  apply cost_bound29 _ _ _ _ _ _ _ _ (by positivity) zp
  · intro g h j hj
    unfold cutoff29
    split
    next ht =>
      exact steep_cost29 hn he1 (ham g h)
        ((ub _ hj).trans (Real.rpow_le_rpow_of_exponent_le hn.le ht)) (specifiedRankSum_nonneg hw _) low
    next =>
      rcases cases with ⟨i,hi,rfl,eq,rfl,rfl⟩|⟨q,rfl,rfl⟩
      · rw [plain_z29 F W R i hi,eq]
        by_cases e : g=i
        · subst g
          rw [plain29,if_pos rfl,one_mul]
          refine (div_le_div_of_nonneg_right (ub _ hj) (by positivity)).trans ?_
          rw [← Real.rpow_sub np,← Real.rpow_add np]
          exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith [(gap29 hk hd hu gap i j hj).1])
        · simp only [plain29,if_neg e,zero_mul]; positivity
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (zterm29 F A W hw R _ ha _ hj) (by positivity))
        unfold tilt29
        rw [← mul_div_assoc,mul_div_right_comm,← Real.rpow_sub np,← mul_assoc,← Real.rpow_add np,
          Nat.cast_add]
        exact le_of_eq (by congr 2; ring)
  · intro g h i hi hi'
    unfold specifiedRankSumInt
    split
    next hge =>
      have hh : i ≤ g := by omega
      rw [show ((g:ℤ)-i).toNat = g-i by omega]
      have hq : g-i ≤ R := by omega
      have hi2 : (i:ℝ) ≤ 2 := by exact_mod_cast hi'
      rcases cases with ⟨u,hu',rfl,eq,rfl,rfl⟩|⟨q,rfl,rfl⟩
      · rw [plain_z29 F W R u hu',eq]
        by_cases e : g=u
        · subst u
          rw [plain29,if_pos rfl,one_mul]
          refine (mul_le_mul_of_nonneg_left (ub _ hq) (by positivity)).trans ?_
          rw [← Real.rpow_add np,← Real.rpow_add np]
          have b := (gap29 hk hd hu gap (g-i) i (by omega)).2
          rw [Nat.sub_add_cancel hh] at b
          have z := mul_le_mul_of_nonneg_left hi2 (show 0 ≤ 3/2/(K:ℝ) by positivity)
          rw [show -4/(K:ℝ) = -4*(1/K) by ring] 
          rw [show 3/2/(K:ℝ) = 3/2*(1/K) by ring] at z b
          exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
        · simp only [plain29,if_neg e,zero_mul]; positivity
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (zterm29 F A W hw R _ ha _ hq) (by positivity))
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (specifiedRankSum_nonneg hw _)
        unfold tilt29
        rw [← Real.rpow_add np,← Real.rpow_add np,Nat.cast_sub hh]
        apply Real.rpow_le_rpow_of_exponent_le hn.le
        by_cases h1 : i = 1
        · subst i; norm_num; linarith
        · have : i = 2 := by omega
          subst i; norm_num; linarith
    next => rw [mul_zero]; exact mul_nonneg (by positivity) zp.le


lemma budgets29 (R : ℕ) {ε c B d : ℝ} (he : 0 < ε) (hc : 0 < c)
    (hc' : 300*c*Real.log 2 < ε/2) (hb : 404/B < d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ N : ℝ in atTop,
      ((R:ℝ)+1)*N^(-26:ℝ) + ((R:ℝ)+1)^2*N^(-65:ℝ) +
        cost29 R ⌊300*c*Real.log N⌋₊ (N^(-ε)) +
        100*c*Real.log N*N^(404/B-d) ≤ ρ := by
  let r := (R:ℝ)+1
  have small (coef p : ℝ) (hp : p < 0) : ∀ᶠ N : ℝ in atTop, coef*N^p ≤ ρ/5 := by
    have a := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).const_mul coef
    simp only [neg_neg,mul_zero] at a
    exact a.eventually (gt_mem_nhds (by positivity))
      |>.mono fun _ h => le_of_lt h
  have exc : Tendsto (fun N : ℝ => 100*c*(Real.log N/N^(d-404/B))) atTop (nhds 0) := by
    simpa using ((isLittleO_log_rpow_atTop (sub_pos.mpr hb)).tendsto_div_nhds_zero.const_mul (100*c))
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    small r (-26) (by norm_num), small (r^2) (-65) (by norm_num),
    small (r^2) (-ε/4) (by linarith),small (2*r) (-ε/2) (by linarith),
    exc.eventually (gt_mem_nhds (show (0:ℝ)<ρ/5 by positivity)),
    (isLittleO_log_rpow_atTop (show 0 < ε/4 by linarith)).bound
      (show 0 < 1/(300*c+1) by positivity)] with N hn hl a b u v ex h
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  let n := ⌊300*c*Real.log N⌋₊
  have fn : (n:ℝ) ≤ 300*c*Real.log N := Nat.floor_le (by positivity)
  simp only [Real.norm_eq_abs,abs_of_pos lp,abs_of_pos (Real.rpow_pos_of_pos np _)] at h
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h
  have n1 : (n:ℝ)+1 ≤ N^(ε/4) := by linarith
  have n2 : (2:ℝ)^n ≤ N^(ε/2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos np]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left fn (Real.log_pos (by norm_num : (1:ℝ)<2)).le,
      mul_lt_mul_of_pos_right hc' lp]
  have m1 := mul_le_mul n1 n2 (by positivity) (by positivity)
  have m2 := pow_le_pow_left₀ (by positivity) n1 2
  have r0 : 0 ≤ r := by unfold r; positivity
  have e1 := mul_le_mul_of_nonneg_left m1
    (show 0 ≤ r^2*N^(-ε) from mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos np _).le)
  have e2 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ 2*r*N^(-ε) by positivity)
  rw [← Real.rpow_add np,mul_assoc (r^2) _ (N^_),← Real.rpow_add np,
    show -ε+(ε/4+ε/2) = -ε/4 by ring] at e1
  rw [sq (N^(ε/4)),← Real.rpow_add np,mul_assoc (2*r) _ (N^_),← Real.rpow_add np,
    show -ε+(ε/4+ε/4) = -ε/2 by ring] at e2
  change 100*c*(Real.log N/N^(d-404/B)) < ρ/5 at ex
  rw [div_eq_mul_inv,← Real.rpow_neg np.le,show -(d-404/B) = 404/B-d by ring] at ex
  change r*N^(-26:ℝ)+r^2*N^(-65:ℝ)+r*(((n:ℝ)+1)*2^n*(r*N^(-ε))+((n:ℝ)+1)^2*(N^(-ε)+N^(-ε)))+
    100*c*Real.log N*N^(404/B-d) ≤ ρ
  linarith only [a,b,e1.trans u,e2.trans v,ex]

end CoulombR3.Section2



