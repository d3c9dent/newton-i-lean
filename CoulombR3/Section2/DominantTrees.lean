import CoulombR3.Section2.Dominant
import CoulombR3.Section2.TerminalPaper
import CoulombR3.Section2.StampPath
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma rank_step29 {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10) (j : ℕ) :
    0 < rankThreshold K δ j - rankThreshold K δ (j+1) ∧
    rankThreshold K δ j - rankThreshold K δ (j+1) ≤ 3/2 / (K : ℝ) := by
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  by_cases h : j < K
  · simp only [rankThreshold, if_pos (show j ≤ K by omega), if_pos (show j+1 ≤ K by omega), Nat.cast_add, Nat.cast_one]
    constructor
    · field_simp; linarith
    · field_simp; linarith
  have hj : K ≤ j := by omega
  refine ⟨sub_pos.mpr (rankThreshold_strictAnti_ge K (by omega) δ hj (by omega)), ?_⟩
  rw [rankThreshold_eq_top K (by omega) δ _ hj,rankThreshold_eq_top K (by omega) δ _ (by omega)]
  have hj' : (K:ℝ) ≤ j := by exact_mod_cast hj
  have jp : (0:ℝ) < j := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < ((j:ℝ)+1)/j by positivity)
  rw [Real.log_div (by positivity) jp.ne'] at ht
  rw [Real.log_div (by positivity) hp.ne',Real.log_div (by positivity) hp.ne',Nat.cast_add,Nat.cast_one]
  have h1 : ((j:ℝ)+1)/j - 1 ≤ 1/(K:ℝ) := by field_simp; linarith
  rw [show 3/2/(K:ℝ) = 3/2*(1/K) by ring,show rankXi = (1:ℝ)/1000000 by norm_num [rankXi]]
  linarith [ht.trans h1,show 0 < 1/(K:ℝ) by positivity]

lemma rank_range29 {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    K < g ∧ 100 ≤ r ∧ 4*g ≤ r := by
  intro g r
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 hk hd hu j).1
  have hg : rankThreshold K δ g ≤ -30 := (first_spec _ _ _).1
  have hr : rankThreshold K δ r ≤ -64 := (first_spec _ _ _).1
  have hkg : K < g := by
    by_contra! hn
    have a := anti.antitone hn
    rw [rankThreshold_at_Kstar K (by omega)] at a
    linarith
  have hh (i : ℕ) (hi : g ≤ i) (h : i ≤ 10*g) : -64 < rankThreshold K δ i := by
    have hl := (first_spec (K:=K) (by omega) δ (-30)).2 (g-1) (by change g-1 < g; omega)
    have step := (rank_step29 hk hd hu (g-1)).2
    rw [Nat.sub_add_cancel (by omega)] at step
    have kp : (10:ℝ) ≤ K := by exact_mod_cast hk
    have hb : 3/2/(K:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have gp : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have ip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have a := Real.log_le_sub_one_of_pos (div_pos ip gp)
    rw [Real.log_div ip.ne' gp.ne'] at a
    have b : (i:ℝ)/g ≤ 10 := (div_le_iff₀ gp).mpr (by exact_mod_cast h)
    rw [rankThreshold_eq_top K (by omega) δ g hkg.le,Real.log_div gp.ne' (by linarith)] at step
    rw [rankThreshold_eq_top K (by omega) δ i (by omega),Real.log_div ip.ne' (by linarith)]
    unfold rankXi at *
    linarith
  have hgr : g ≤ r := by
    by_contra! he
    linarith [(first_spec (K:=K) (by omega) δ (-30)).2 r he]
  have : 10*g < r := by by_contra! h; linarith [hh r hgr h]
  omega

lemma acyclic_sub29 {D J : G.Subgraph} (h : J ≤ D) (ha : D.coe.IsAcyclic) : J.coe.IsAcyclic := by
  intro v c hc
  let f : J.coe →g D.coe := { toFun := fun u => ⟨u.1,h.1 u.2⟩, map_rel' := fun he => h.2 he }
  exact ha (c.map f) (hc.map (show Function.Injective f from fun _ _ e => Subtype.ext (Subtype.mk.inj e)))

noncomputable def mark29 (F : Finset (Sym2 V)) (D : G.Subgraph) :=
  (D.edgeSet ∩ (F : Set (Sym2 V))).ncard

lemma split29 (F : Finset (Sym2 V)) (D : G.Subgraph) (hc : D.Connected)
    (h : 100 ≤ mark29 F D) :
    ∃ J K : G.Subgraph, J ≤ D ∧ K ≤ D ∧ J.Connected ∧ K.Connected ∧
      Disjoint (Set.toFinite J.edgeSet).toFinset (Set.toFinite K.edgeSet).toFinset ∧
      (Set.toFinite D.edgeSet).toFinset =
        (Set.toFinite J.edgeSet).toFinset ∪ (Set.toFinite K.edgeSet).toFinset ∧
      mark29 F D = mark29 F J + mark29 F K ∧
      mark29 F D ≤ 4 * mark29 F J ∧ mark29 F D ≤ 4 * mark29 F K := by
  let H : ConnStampedSubgraph G Unit :=
    ⟨⟨D, fun e => if e ∈ D.edgeSet then some () else none,by intro e; split <;> simp_all⟩,hc⟩
  let μ := fun e : Sym2 V => if e ∈ F then (1:ℝ) else 0
  have eq (X : ConnStampedSubgraph G Unit) :
      ∑ e ∈ edgeFinset X.1, μ e = (mark29 F X.1.sub : ℝ) := by
    unfold μ mark29
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 2
    ext; simp [mem_edgeFinset]
  obtain ⟨J,K,hj,hk,hd,hu,a,b⟩ := exists_connected_edge_split H μ
    (by intros; unfold μ; split <;> norm_num) (by intros; unfold μ; split <;> norm_num)
    (by rw [eq]; change (100:ℝ) ≤ (mark29 F D:ℝ); exact_mod_cast h)
  have add := Finset.sum_union hd (f := μ)
  rw [← hu,eq,eq,eq] at add
  rw [eq,eq,div_le_iff₀ (by norm_num),mul_comm] at a b
  exact ⟨J.1.sub,K.1.sub,hj.1,hk.1,J.2,K.2,hd,hu,by exact_mod_cast add,
    by exact_mod_cast a,by exact_mod_cast b⟩


lemma large_square29 {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∀ᶠ b : ℝ in atTop, x ≤ a * b^2 := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (x/a)] with b hb h
  exact ((div_le_iff₀ ha).mp h).trans (by nlinarith [mul_le_mul_of_nonneg_left (show b ≤ b^2 by nlinarith) ha.le])

theorem small_tree29 {K : ℕ} (hk : 10 ≤ K) {δ δ' : ℝ} (hd : 0 < δ) (hu : δ < 1/10)
    (hd' : δ < δ') (k : ℕ) :
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (F : Finset (Sym2 V)) {M : ℝ}, 0 < M →
    ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ r, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ D : G.Subgraph, D.Connected → D.coe.IsAcyclic → D.edgeSet.ncard ≤ k →
      ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e ≤ N ^ (1+δ') := by
  intro r
  let g := firstRank (K:=K) (by omega) δ (-30)
  obtain ⟨hkg,hr,hgr⟩ : K < g ∧ 100 ≤ r ∧ 4*g ≤ r := rank_range29 hk hd hu
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 hk hd hu j).1
  let η := min (δ'-δ) 1
  have he : 0 < η := lt_min (by linarith) one_pos
  filter_upwards [eventually_gt_atTop 0,large_square29 he (8*(k:ℝ)^2)] with B hb hb'
  intro c hc
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually
    (large_square29 (show 0 < η*c^2 by positivity) (2*(k:ℝ)^2))] with N hn hl
  intro V _ G F M hm w hw m wl hw' hs hz
  let p := fun D : G.Subgraph => ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e
  have low (D : G.Subgraph) (conn : D.Connected) (acy : D.coe.IsAcyclic)
      (size : D.edgeSet.ncard ≤ k) (hr' : mark29 F D ≤ r) :
      p D ≤ N ^ (rankThreshold K δ (mark29 F D) + η) := by
    let t := rankThreshold K δ (mark29 F D)
    have h := small_tree_low_rank_bound F hm hc hb hn w hw wl hw' hs D conn acy k size
      (t-1) (t+η-1) (by linarith) (by ring_nf; convert hb' using 1 <;> ring)
      (by convert hl using 1 <;> ring) (by rw [show 1+(t-1) = t by ring]; exact hz _ hr')
    rw [show 1+(t+η-1) = t+η by ring] at h
    exact h
  have high (i : ℕ) (D : G.Subgraph) (conn : D.Connected) (acy : D.coe.IsAcyclic)
      (size : D.edgeSet.ncard ≤ k) (hi : mark29 F D = i) (hg : g ≤ i) : p D ≤ 1 := by
    induction i using Nat.strong_induction_on generalizing D with
    | ind i ih =>
      by_cases hir : i ≤ r
      · refine (low D conn acy size (by omega)).trans ?_
        apply Real.rpow_le_one_of_one_le_of_nonpos hn.le
        have ht : rankThreshold K δ g ≤ -30 := (first_spec _ _ _).1
        linarith [anti.antitone (show g ≤ mark29 F D by omega), show η ≤ 1 from min_le_right _ _]
      obtain ⟨J,Q,hj,hq,cj,cq,dis,un,add,a,b⟩ := split29 F D conn (by omega)
      have aux (X : G.Subgraph) (hx : X ≤ D) (cx : X.Connected)
          (lt : mark29 F X < i) (ge : g ≤ mark29 F X) : p X ≤ 1 :=
        ih _ lt X cx (acyclic_sub29 hx acy)
          ((Set.ncard_le_ncard (Subgraph.edgeSet_mono hx)).trans size) rfl ge
      have u := aux J hj cj (by omega) (by omega)
      have v := aux Q hq cq (by omega) (by omega)
      have eq : p D = p J * p Q := by unfold p; rw [un,Finset.prod_union dis]
      rw [eq]
      exact mul_le_one₀ u (Finset.prod_nonneg fun e _ => hw e) v
  intro D conn acy size
  by_cases a : mark29 F D ≤ r
  · refine (low D conn acy size a).trans (Real.rpow_le_rpow_of_exponent_le hn.le ?_)
    have b := anti.antitone (Nat.zero_le (mark29 F D))
    rw [show rankThreshold K δ 0 = 1+δ by simp [rankThreshold]] at b
    linarith [show η ≤ δ'-δ from min_le_left _ _]
  exact (high _ D conn acy size rfl (by omega)).trans (Real.one_le_rpow hn.le (by linarith))


noncomputable def seedRank29 (F : Finset (Sym2 V)) (A : G.Subgraph) :=
  A.edgeSet.ncard + 1 - Nat.card A.verts + mark29 F A

noncomputable def tilt29 (N α : ℝ) (q g : ℕ) := N ^ (α * ((g:ℝ)-q))

theorem seed_lower29 {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (k : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (F : Finset (Sym2 V)) (A : G.Subgraph), A.Connected → A.edgeSet.ncard ≤ k →
    ∀ (R : ℕ), seedRank29 F A ≤ R → ∀ (α M : ℝ), 0 < M →
    ∀ w : Sym2 V → ℝ, ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    let mass := capFactor M w A * ∏ e ∈ (Set.toFinite A.edgeSet).toFinset, w e
    N ^ (-2:ℝ) ≤ mass →
    N ^ (-3:ℝ) ≤ N ^ (-ε) * mass ∧ N ^ (-ε) * mass ≤
      selectionZ F A R (tilt29 N α (seedRank29 F A)) (weightP (G:=G) M c B (Real.log N) w wl) := by
  filter_upwards [eventually_gt_atTop 0,large_square29 he (8*(k:ℝ)^2)] with B hb hb'
  intro c hc
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually
    (large_square29 (show 0 < ε*c^2 by positivity) (2*(k:ℝ)^2))] with N hn hl
  intro V _ G F A conn hsize R hr α M hm w m wl hw hs mass hmass
  have hp : 0 < N := by linarith
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass (Real.rpow_pos_of_pos hp (-ε)).le)
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le (α:=ℝ) |>.mpr hsize) 2
  exact seed_sum_lower_bound F A conn R hr hm hc hb hn w wl hw hs _
    (by intro g; unfold tilt29; positivity) (by simp [tilt29,seedRank29,mark29])
    (penalty_exponent_le (by positivity) hc hb he (Real.log_pos hn) (by linarith) (by linarith))

theorem plain_rank29 {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ N : ℝ in atTop, ∀ {U : Type} [Fintype U] {A : SimpleGraph U}
      (F : Finset (Sym2 U)) {M c B : ℝ}, 0 < M → 0 < c → c ≤ 1 → 0 < B →
      ∀ (w : Sym2 U → ℝ), (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) →
      let W := weightP (G := A) M c B (Real.log N) w wl
      (∀ j ≤ r, rankSum F W j ≤ N ^ rankThreshold K δ j) →
      ∀ j ≤ r, rankSum F W j = N ^ rankThreshold K δ j →
      j < g ∧ N ^ (-30:ℝ) < rankSum F W j := by
  intro g r
  filter_upwards [eventually_gt_atTop 1,proposition_2_8_terminal hk hd] with N hn ht
  intro U _ A F M c B hm hc hc' hb w hw m wl hw' W hz j hj he
  have h : j < g := lt_of_not_ge fun a =>
    (ht (G:=A) F hm hc hc' hb w hw wl hw' hz j a hj).ne he
  rw [he]
  exact ⟨h,Real.rpow_lt_rpow_of_exponent_lt hn ((first_spec _ _ _).2 _ h)⟩

end CoulombR3.Section2





