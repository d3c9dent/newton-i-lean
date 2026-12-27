import CoulombR3.Section2.DominantHalf
import CoulombR3.Section2.DominantCap
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}

def touching29 (J : G.Subgraph) (e : Sym2 V) :=
  e ∉ J.edgeSet ∧ ∃ u v, e = s(u,v) ∧ u ∈ J.verts ∧ G.Adj u v

noncomputable def boundary29 (F : Finset (Sym2 V)) (J : G.Subgraph) (j : ℕ) :=
  Finset.univ.filter fun e => touching29 J e ∧ jump29 F J e = j

noncomputable def clipped29 (M : ℝ) (w : Sym2 V → ℝ) (J : G.Subgraph) (e : Sym2 V) :=
  if ∀ x ∈ e, x ∈ J.verts then min (w e) M else w e

theorem boundary_sum29 (F : Finset (Sym2 V)) {M c B N ε : ℝ}
    (hm : 0 < M) (hc : 0 < c) (hb : 1 ≤ B) (hn : 1 < N)
    (hcl : 1 ≤ c*Real.log N) (hbl : 100000 ≤ ε*B) (hl : 402 ≤ ε*c*Real.log N)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e)
    (wl : Sym2 V → Fin m → ℝ) (hw' : ∀ e l, 0 ≤ wl e l) (hs : ∀ e, ∑ l, wl e l = w e)
    (H : ConnStampedSubgraph G (Fin m))
    (hpos : 0 < weightP M c B (Real.log N) w wl H)
    (hd : graphSizeD c B (Real.log N) H.1 ≤ 100) (j : ℕ) :
    ∑ e ∈ boundary29 F H.1.sub j, clipped29 M w H.1.sub e ≤
      N^ε * extensionWeight F (weightP M c B (Real.log N) w wl) ⌊300*c*Real.log N⌋₊ H j := by
  let S := boundary29 F H.1.sub j
  let n := ⌊300*c*Real.log N⌋₊
  have lp := Real.log_pos hn
  have size : edgeCount H.1 + 1 ≤ n := by
    apply Nat.le_floor
    push_cast
    linarith [(div_le_iff₀ (mul_pos hc lp)).mp (max_le_iff.mp hd).1]
  have spec (e : Sym2 V) (he : e ∈ S) (l : Fin m) :
      ∃ Y : ConnStampedSubgraph G (Fin m), H.1 ≤ Y.1 ∧
        edgeFinset Y.1 = insert e (edgeFinset H.1) ∧ Y.1.stamp e = some l ∧
        stampedRank F Y.1 = stampedRank F H.1 + j ∧
        factor29 M w H.1.sub e * capFactor M w H.1.sub ≤ capFactor M w Y.1.sub ∧
        penaltyS c B (Real.log N) Y.1 - penaltyS c B (Real.log N) H.1 ≤ ε*Real.log N := by
    obtain ⟨⟨miss,u,v,rfl,hu,h⟩,jump⟩ := (Finset.mem_filter.mp he).2
    refine ⟨⟨H.1.addEdge u v h l,touch_conn29 _ H.2 hu h⟩,
      H.1.le_addEdge u v h l miss,touch_edges_fin29 _ h l,?_,?_,?_,
      penalty_inc29 hc hb lp hcl hbl hl _ hd h miss l⟩
    · simp [StampedSubgraph.addEdge]
    · exact (jump_add29 F H hu h miss l).trans (by rw [jump])
    · have eq : (∀ x ∈ s(u,v), x ∈ H.1.sub.verts) ↔ v ∈ H.1.sub.verts := by simp [hu]
      rw [factor29,if_congr eq rfl rfl]
      exact cap_increment29 hm w hw H.1.sub H.2 hu h miss
  choose Y hY using spec
  have b := one_edge_extension_boundary_sum F n j hm hn w wl hw' hs H hpos size S
    (fun e he => (Finset.mem_filter.mp he).2.1.1) Y
    (fun e he l => (hY e he l).1) (fun e he l => (hY e he l).2.1)
    (fun e he l => (hY e he l).2.2.1) (fun e he l => (hY e he l).2.2.2.1)
    (factor29 M w H.1.sub)
    (by intro e _; unfold factor29; split; exact le_min zero_le_one (div_nonneg hm.le (hw e).le); norm_num)
    (fun e he l => (hY e he l).2.2.2.2.1) (fun e he l => (hY e he l).2.2.2.2.2)
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) b
  intro e _
  unfold clipped29 factor29
  split
  · rw [min_mul_of_nonneg _ _ (hw e).le,one_mul,div_mul_cancel₀ _ (hw e).ne']
  · rw [one_mul]

lemma cutoff_le29 {N ε α : ℝ} (hn : 1 < N) (he : 0 < ε) (ha : 0 < α)
    {r : ℕ} (hr : α*r < 1) (t : ℕ → ℝ) (i j : ℕ) (hj : j ≤ r) :
    cutoff29 N α ε t i j ≤ N^(ε-α*j) ∧
    (t (i+j) ≤ -60 → cutoff29 N α ε t i j ≤ N^(-20:ℝ)) := by
  unfold cutoff29
  split
  · refine ⟨Real.rpow_le_rpow_of_exponent_le hn.le ?_,fun _ => le_rfl⟩
    linarith [mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ r by exact_mod_cast hj) ha.le]
  · exact ⟨le_rfl,by intro h; contradiction⟩


theorem boundary_paper29 {K : ℕ} {δ α ε : ℝ} (hk : 10 ≤ K) (hδ : 0 < δ) (hu : δ < 1/10)
    (ha : 0 < α) (he : 0 < ε) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    α*(r:ℝ) < 1 → ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {U : Type} [Fintype U] {A : SimpleGraph U} {m : ℕ} (F : Finset (Sym2 U))
      {M : ℝ}, 0 < M → ∀ (w : Sym2 U → ℝ), (∀ e, 0 < w e) →
    ∀ (wl : Sym2 U → Fin m → ℝ), (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
    ∀ H : ConnStampedSubgraph A (Fin m),
      let W := weightP (G:=A) M c B (Real.log N) w wl
      let E := extensionWeight F W ⌊300*c*Real.log N⌋₊ H
      0 < W H → stampedRank F H.1 < g → graphSizeD c B (Real.log N) H.1 ≤ 100 →
      (∀ j ≤ r-stampedRank F H.1, E j ≤ cutoff29 N α ε (rankThreshold K δ) (stampedRank F H.1) j) →
      (∀ j ≤ 2, (∑ e ∈ boundary29 F H.1.sub j, clipped29 M w H.1.sub e) ≤ N^ε * E j ∧
        N^ε * E j ≤ N^(2*ε-α*j)) ∧
      (∀ e, touching29 H.1.sub e →
        ((∀ x ∈ e, x ∈ H.1.sub.verts) → min (w e) M ≤ N^(2*ε-α)) ∧
        (¬(∀ x ∈ e, x ∈ H.1.sub.verts) → w e ≤ N^(2*ε))) := by
  intro g r har
  obtain ⟨hkg,hr,hgr⟩ : K < g ∧ 100 ≤ r ∧ 4*g ≤ r := rank_range29 hk hδ hu
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (100000/ε)] with B hb hb'
  intro c hc
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/c)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (402/(ε*c)))] with N hn hl hl'
  intro U _ A m F M hm w hw wl hw' hs H W E pos hg hd ext
  have np : 0 < N := by linarith
  have b (j : ℕ) (hj : j ≤ 2) :
      (∑ e ∈ boundary29 F H.1.sub j, clipped29 M w H.1.sub e) ≤ N^ε * E j ∧
      N^ε * E j ≤ N^(2*ε-α*j) := by
    refine ⟨boundary_sum29 F hm hc hb hn (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl)
      (by rw [mul_comm]; exact (div_le_iff₀ he).mp hb')
      (by rw [mul_comm]; exact (div_le_iff₀ (mul_pos he hc)).mp hl') w hw wl hw' hs H pos hd j,?_⟩
    refine (mul_le_mul_of_nonneg_left ((ext j (by omega)).trans
      (cutoff_le29 hn he ha har _ _ j (by omega)).1) (Real.rpow_pos_of_pos np ε).le).trans_eq ?_
    rw [← Real.rpow_add np]; congr 1; ring
  refine ⟨b,?_⟩
  intro e touch
  let j := jump29 F H.1.sub e
  have hj : j ≤ 2 := by unfold j jump29; split_ifs <;> decide
  have hmem : e ∈ boundary29 F H.1.sub j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,touch,rfl⟩
  have v := (Finset.single_le_sum (f:=clipped29 M w H.1.sub)
    (fun f _ => by unfold clipped29; split; exact le_min (hw f).le hm.le; exact (hw f).le)
    hmem).trans ((b j hj).1.trans (b j hj).2)
  unfold clipped29 at v
  constructor
  · intro a
    rw [if_pos a] at v
    have h1 : 1 ≤ j := by unfold j jump29; rw [if_pos a]; omega
    exact v.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by
      nlinarith [show (1:ℝ) ≤ j by exact_mod_cast h1]))
  · intro a
    rw [if_neg a] at v
    exact v.trans (Real.rpow_le_rpow_of_exponent_le hn.le (sub_le_self _ (by positivity)))


theorem exists_alpha29 {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (hu : δ < 1/10) (r : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α*r < 1 ∧
      ∀ j < r, α < rankThreshold K δ j - rankThreshold K δ (j+1) := by
  induction r with
  | zero => exact ⟨1,by norm_num,by norm_num,by simp⟩
  | succ r ih =>
    obtain ⟨α,ha,_,g⟩ := ih
    let gap := rankThreshold K δ r - rankThreshold K δ (r+1)
    have hp : 0 < gap := (rank_step29 hk hd hu r).1
    have h : (0:ℝ) < (r+1:ℕ) := by positivity
    let z := min α (min gap (1/((r+1:ℕ):ℝ)))
    have hz : 0 < z := lt_min ha (lt_min hp (by positivity))
    have h' : z/2 < z := by linarith
    refine ⟨z/2,by positivity,(lt_div_iff₀ h).mp
      (h'.trans_le ((min_le_right _ _).trans (min_le_right _ _))),?_⟩
    intro i hi
    by_cases he : i = r
    · subst i; exact h'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (h'.trans_le (min_le_left _ _)).trans (g i (by omega))

theorem piece_ratio29 {K : ℕ} {δ : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ N : ℝ in atTop, ∀ z : ℕ → ℝ, (∀ j ≤ r, z j ≤ N^rankThreshold K δ j) →
      (∑ j ∈ Finset.Icc g (2*g), z j) ≤ ((g:ℝ)+1)*N^(-30:ℝ) ∧
      ((g:ℝ)+1)*N^(-30:ℝ) ≤ 1/2 := by
  intro g r
  have u : 4*g ≤ r := (rank_range29 hk hd hu).2.2
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun j => sub_pos.mp (rank_step29 hk hd hu j).1
  have lim := (tendsto_rpow_neg_atTop (show (0:ℝ)<30 by norm_num)).const_mul ((g:ℝ)+1)
  rw [mul_zero] at lim
  filter_upwards [eventually_gt_atTop 1,lim.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with N hn h
  intro z hz
  refine ⟨?_,le_of_lt h⟩
  have a : rankThreshold K δ g ≤ -30 := (first_spec _ _ _).1
  refine le_trans (b:=∑ _i ∈ Finset.Icc g (2*g), N^(-30:ℝ)) (Finset.sum_le_sum ?_) ?_
  · intro i hi
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hi
    exact (hz i (by omega)).trans (Real.rpow_le_rpow_of_exponent_le hn.le ((anti.antitone hl).trans a))
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,show 2*g+1-g=g+1 by omega,Nat.cast_add,Nat.cast_one]


lemma cap_leaf_eq29 {M : ℝ} (hm : 0 < M) (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e)
    (J : G.Subgraph) (conn : J.Connected) {u v : V} (hu : u ∈ J.verts)
    (hv : v ∉ J.verts) (h : G.Adj u v) :
    capFactor M w (J ⊔ G.subgraphOfAdj h) = capFactor M w J := by
  have miss : s(u,v) ∉ J.edgeSet := fun he => hv (J.edge_vert (Subgraph.mem_edgeSet.mp he).symm)
  have lo := cap_increment29 hm w hw J conn hu h miss
  rw [if_neg hv,one_mul] at lo
  exact le_antisymm (capFactor_anti hm w le_sup_left (fun e _ => (hw e).le)) lo

/-- Distinct unordered arm collections are represented by their rooted edge sets.
The depth and size cutoffs allow more collections than the arm-count cutoff. -/
noncomputable def armFamily29 (A : SimpleGraph V) (i : V) (L : ℝ) : Finset A.Subgraph :=
  Finset.univ.filter fun D => D.Connected ∧ D.coe.IsAcyclic ∧
    (∃ hi : i ∈ D.verts, ∀ v, D.coe.dist ⟨i,hi⟩ v ≤ 2) ∧ D.edgeSet.ncard ≤ 2*⌊L⌋₊

theorem rooted_arms29 {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/10) :
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ N : ℝ in atTop, ∀ {U : Type} [Fintype U] {A : SimpleGraph U} {m : ℕ}
      (F : Finset (Sym2 U)) {M c B : ℝ}, 0 < M → 0 < c →
      ∀ w : Sym2 U → ℝ, (∀ e, 0 ≤ w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      (∀ j ≤ r, rankSum F (weightP (G:=A) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
      ∀ i : U, (∑ D ∈ armFamily29 A i (Real.log N), ∏ e ∈ (Set.toFinite D.edgeSet).toFinset, w e)
        ≤ N ^ (5 + 4/c^2) := by
  intro r
  filter_upwards [eventually_gt_atTop 1,arms29 hk hd hu] with N hn h
  intro U _ A m F M c B hm hc w hw wl hw' hs hz i
  refine h (G:=A) F hm hc w hw wl hw' hs hz _ ?_
  intro D hD
  obtain ⟨con,acy,⟨hi,d⟩,sz⟩ := (Finset.mem_filter.mp hD).2
  refine ⟨con,acy,⟨⟨i,hi⟩,d⟩,?_⟩
  have u := Nat.cast_le (α:=ℝ) |>.mpr sz
  push_cast at u
  linarith [Nat.floor_le (Real.log_pos hn).le]

end CoulombR3.Section2



