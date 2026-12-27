import CoulombR3.Section3.WordsFinal
open Filter SimpleGraph Set MeasureTheory
open scoped Classical ENNReal Topology
namespace CoulombR3.Section3.Exterior
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 4000000
/- The tree estimate fixes Z before the width constants are selected.
Only the large-particle threshold in the lag budget depends on them. -/
theorem lemma_2_10_lags_uniform {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∀ᶠ B : ℝ in atTop, ∀ {A L : ℝ}, 0 < A → 1 ≤ L → ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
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
  intro A L hA hL c hc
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

theorem project_words_uniform {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∀ᶠ B : ℝ in atTop, ∀ {A L : ℝ}, 0 < A → 1 ≤ L → ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type} [Fintype V] (F : Finset (Sym2 V))
    (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    (∀ j ≤ R, rankSum F (weightP (G:=(⊤ : SimpleGraph V)) (N^ζ) c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ (q : Sym2 V → ℝ → ℝ), (∀ e, Monotone (q e)) →
    ¬ Test (· < ·) ⊤ q w k (N^(-a)) (N^b) (N^(-2*a)) →
    ∀ h τ : Sym2 V → ℝ, (∀ e, N^ζ < w e → 0 < h e ∧ Window (q e) (h e) (τ e) (A*Real.log N^2) L) →
    ∀ {G : SimpleGraph V} (D : G.Subgraph), graphNullity D.spanningCoe ≤ R →
    Projection D w h τ R k (N^ζ) (cyclic (above D.spanningCoe w (N^ζ))) := by
  intro R k
  filter_upwards [lemma_2_10_lags_uniform hk hd hd' hu ha hab hb hz] with B base
  intro A L hA hL c hc
  filter_upwards [base hA hL c hc] with N lag
  intro V _ F w hw m wl hp hs hr q hq safe h τ win G D rank
  have res {n : ℕ} := lag F w hw wl hp hs hr q hq safe h τ win D.spanningCoe rank (n:=n)
  obtain ⟨E,so⟩ := sorted_exists D.spanningCoe (fun _ => 0)
  obtain ⟨J,hj⟩ := shortest_exists (gap ((fun _ => 0) ∘ E)) R
  refine ⟨?_,(res _ E so J hj).1,?_,fun s E so J hj => (res s E so J hj).2⟩
  · intro e he
    exact (Set.Finite.mem_toFinset _).mpr (mem_above.mp
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1)).1
  intro e he
  exact (win e (mem_above.mp ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1)).2).1

variable {β γ C c : ℝ}
theorem pay_prefix_uniform (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c)
    (hz' : 10*p.lam ≤ ζ) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∀ᶠ Z : ℝ in atTop, ∀ A : ℝ, 0 < A → ∃ L : ℝ, 1 ≤ L ∧ ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      ∀ P : GroupSystem n, Prefix B p β γ C A c P → ∀ f : Sym2 (Fin n) → LocalEdge P,
        Control B A f R k K ζ a b δ d Z → ∀ D : Full n, graphNullity D.spanningCoe ≤ R →
        Paid B p β γ C A c f R k ζ (L*(1+Real.log n)^2) D := by
  intro R k
  filter_upwards [project_words_uniform hk hd hd' hu ha hab hb hz] with Z pr
  intro A hA
  obtain ⟨Y,M,L,hy,hm,hl,n₀,law⟩ := windows_mix B p hβ hβγ hγ hC hA hc hz'
  refine ⟨L,hl,?_⟩
  intro d dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (pr hy hm d dp),eventually_ge_atTop n₀,
    eventually_ge_atTop 3] with n use hn h3
  rintro P hp f ⟨⟨F,rank⟩,safe⟩ D rd
  have h3r : 3 ≤ (n:ℝ) := by exact_mod_cast h3
  have np : 3 ≤ P.N := by
    obtain ⟨_,_,_,_,_,sys,_⟩ := hp
    rwa [sys.2.2.2.2.1]
  have w (e) : 0 ≤ total B A f e := by
    unfold total
    rw [← omega_weight hp np hA]
    exact measureReal_nonneg
  have mono (e) : Monotone (qtime B A f e) :=
    (omega_law (f e) (prefix_info hp).2.1 B.hT B.hTbar hA np).mono _
  obtain ⟨nn,sum,_⟩ := stamp_law hp h3r hA f
  have ex (e) (he : (n:ℝ)^ζ < total B A f e) : ∃ u v, (0 < u ∧ Window (qtime B A f e) u v (Y*Real.log n^2) M) ∧
      ∀ Q : GroupSystem n, Prefix B p β γ C A c Q → ∀ g : LocalEdge Q,
        Mix n (min P.t₁ Q.t₁) (radius (f e)) (radius g) u v ≤
          ENNReal.ofReal (L*(1+Real.log n)^2*Real.sqrt (total B A f e * weight B A g)) := by
    obtain ⟨u,v,x,y,z⟩ := law hn P hp (f e) he
    exact ⟨u,v,⟨x,y⟩,z⟩
  choose! h τ win mix using ex
  refine ⟨_,h,τ,use F _ w _ nn sum rank _ mono safe h τ win D rd,?_⟩
  intro e he
  exact mix e (mem_above.mp ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1)).2

theorem lemma_3_2_walkintegral_physical_uniform (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c)
    (hz' : 10*p.lam ≤ ζ) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∃ Cm Cs : ℝ, 1 ≤ Cm ∧ 0 < Cs ∧ ∀ᶠ Z : ℝ in atTop, ∀ A : ℝ, 0 < A →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
        (hq : Prefix B p β γ C A c Q),
      let f := labels hn (prefix_info hp).1
      let g := labels hn (prefix_info hq).1
      Control B A f R k K ζ a b δ d Z → Control B A g R k K ζ a b δ d Z →
      ∀ D : Full n, D.Connected → (Set.toFinite D.edgeSet).toFinset.Nonempty →
        graphNullity D.spanningCoe ≤ R →
        (Set.toFinite D.edgeSet).toFinset.card ≤ 200 * blockCount n →
        ∀ M m₁, FixedBound B p A ζ Cm Cs L R k M m₁ D (by exact_mod_cast hn) f g := by
  intro R k
  obtain ⟨Cm,cm,mom⟩ := prefix_moments B p hβ hβγ hγ hC hc (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨Cs,cs,sec⟩ := block_secant B.toVlasovBackground β
  refine ⟨Cm,Cs,cm,cs,?_⟩
  filter_upwards [pay_prefix_uniform B p hk hd hd' hu ha hab hb hz hβ hβγ hγ hC hc hz'] with Z paid
  intro A hA
  obtain ⟨n₁,moments⟩ := mom A hA
  obtain ⟨n₂,views⟩ := prefix_views B p hβ hβγ hγ hC hc hA
  obtain ⟨L,hl,z⟩ := paid A hA
  refine ⟨L,hl,?_⟩
  intro d dp
  filter_upwards [z d dp,eventually_ge_atTop n₁,eventually_ge_atTop n₂] with n pay n1 n2
  intro hn P Q hp hq f g x y D con ne rank sz M m₁
  obtain ⟨U,h,τ,pr,mix⟩ := pay P hp f x D rank
  obtain ⟨V,h',τ',pr',mix'⟩ := pay Q hq g y D rank
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have wm : WordMoments ⊤ (regularEdges p f g) n (p.chi/5) (min P.t₁ Q.t₁) Cm
      (kernels f g) := moments n n1 hn P Q hp hq
  obtain ⟨nn,sum,prev⟩ := stamp_law hp h3 hA f
  obtain ⟨nn',sum',prev'⟩ := stamp_law hq h3 hA g
  have eq : (fun e => ∑ l, stamps B A f e l) = total B A f := funext sum
  have eq' : (fun e => ∑ l, stamps B A g e l) = total B A g := funext sum'
  have s0 := le_min (prefix_info hp).2.2.1 (prefix_info hq).2.2.1
  have st := (min_le_left P.t₁ Q.t₁).trans (prefix_info hp).2.2.2
  have r := (embed_rank con).trans rank
  unfold graphNullity at r
  rw [coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr con.coe,Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (Set.toFinite D.edgeSet),
    Set.ncard_eq_toFinset_card _ (Set.toFinite D.verts)] at r
  obtain ⟨bin,mono,_⟩ := bin_law B.hT h3
  unfold FixedBound
  dsimp only
  refine walk_sum (G:=(⊤ : SimpleGraph (Fin n))) (C_star:=409 + 144 * (R : ℝ) + 8 * (M : ℝ) + 4 * (R : ℝ) * (k : ℝ)) (M_cap:=(n:ℝ)^ζ) (T:=B.T) (s:=min P.t₁ Q.t₁) (N:=(n:ℝ)) (M:=M) (m₁:=m₁) (R:=R) (k':=k) (one_le_blockCount h3) D ne
    (regularEdges p f g) (Nat.sub_le_iff_le_add'.mp r) sz (Real.one_le_rpow h1 (ha.trans (hab.trans hb)).le)
    s0 st h1 (by positivity [p.chi_pos] : 0 ≤ p.chi/5) hA (log_pos_of_three_le h3)
    (zero_le_one.trans cm) (by positivity : 0 ≤ 2*(L*(1+Real.log n)^2)) cs
    (kernels f g) wm (wordBin B.T h3) bin (fun _ _ _ _ le => mono le)
    _ _ nn nn' U V le_rfl h τ h' τ' (by rw [eq]; exact pr) (by rw [eq']; exact pr') ?_ ?_
  · intro e _
    rw [sum,sum']
    have x1 := mix_pair (s:=min P.t₁ Q.t₁) (N:=(n:ℝ)) (r:=radius (f e)) (q:=radius (g e))
      (U:=U) (V:=V) (h:=h) (τ:=τ) (h':=h') (τ':=τ') (L:=L*(1+Real.log n)^2)
      (w:=weight B A (f e)) (v:=weight B A (g e)) e (wm.2.1 e)
      (fun he => mix e he Q hq (g e)) (fun he => by rw [min_comm]; exact mix' e he P hp (f e))
    apply le_trans _ x1
    apply lintegral_mono
    intro t
    by_cases hu : e ∈ U <;> by_cases hv : e ∈ V <;> simp only [hu,hv,↓reduceIte,kernels,le_refl]
  intro e _ l
  rw [← prev,← prev']
  exact sec h3 hA st (f e) (g e)
    (views n n2 P hp (f e) _ s0 (min_le_left ..))
    (views n n2 Q hq (g e) _ s0 (min_le_right ..)) l

theorem wordbound_uniform (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} (hk : 10 ≤ K) {δ δ' a b ζ : ℝ}
    (hd : 0 < δ) (hd' : δ < δ') (hu : δ' < 1/10)
    (ha : 0 < a) (hab : a < b) (hb : b < ζ) (hz : ζ < 1/100)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c)
    (hz' : 10*p.lam ≤ ζ) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∃ Cm Cs : ℝ, 1 ≤ Cm ∧ 0 < Cs ∧ ∀ᶠ Z : ℝ in atTop, ∀ A : ℝ, 0 < A →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
        (hq : Prefix B p β γ C A c Q),
      let f := labels hn (prefix_info hp).1
      let g := labels hn (prefix_info hq).1
      Control B A f R k K ζ a b δ d Z → Control B A g R k K ζ a b δ d Z →
      ∀ D : Full n, D.Connected → (Set.toFinite D.edgeSet).toFinset.Nonempty →
        graphNullity D.spanningCoe ≤ R →
        (Set.toFinite D.edgeSet).toFinset.card ≤ 200 * blockCount n →
        ∀ M m₁, ManuscriptBound B p A ζ Cm Cs L R k M m₁ D (by exact_mod_cast hn) f g := by

  intro R k
  obtain ⟨Cm,Cs,cm,cs,H⟩ := lemma_3_2_walkintegral_physical_uniform B p hk hd hd' hu ha hab hb hz hβ hβγ hγ hC hc hz'
  refine ⟨Cm,Cs,cm,cs,?_⟩
  filter_upwards [H] with Z z
  intro A hA
  obtain ⟨L,hl,h⟩ := z A hA
  refine ⟨L,hl,?_⟩
  intro d dp
  filter_upwards [h d dp, word_prefactor (T:=B.T) cs hA hl R k] with n bound pref
  intro hn P Q hp hq f g x y D con ne rank sz M m₁
  have fixed := bound hn P Q hp hq x y D con ne rank sz M m₁
  have log := log_pos_of_three_le (show 3 ≤ (n:ℝ) by exact_mod_cast hn)
  unfold ManuscriptBound
  dsimp only
  rw [reverse_sum]
  apply and_self_iff.mpr
  unfold FixedBound at fixed
  dsimp only at fixed
  apply le_trans fixed
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (walkLn_nonneg R _ B.hT.le)
  exact mul_le_mul_of_nonneg_right pref (by positivity)

end
end CoulombR3.Section3.Exterior

