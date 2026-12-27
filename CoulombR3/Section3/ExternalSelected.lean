import CoulombR3.Section3.ExternalBills
open SimpleGraph Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CoulombR3.Section3.Exterior
open Section1 Section2 Section2.Sync Section2.Repeat
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {m : ℕ}

def Selected (K g R : ℕ) (δ α ε ζ c Z N : ℝ) (F : Finset (Sym2 V))
    (H : Support V) (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) : Prop :=
  let W := weightP (G:=(⊤ : SimpleGraph V)) (N^ζ) c Z (Real.log N) w wl
  (∀ j ≤ R, rankSum F W j ≤ N^rankThreshold K δ j) ∧
  ∃ J : ExteriorStamp (⊤ : SimpleGraph V) m, J.1.sub = H ∧
    0 < W J ∧ stampedRank F J.1 < g ∧ graphSizeD c Z (Real.log N) J.1 ≤ 100 ∧
    ∀ j ≤ R-stampedRank F J.1, extensionWeight F W ⌊300*c*Real.log N⌋₊ J j ≤
      cutoff29 N α ε (rankThreshold K δ) (stampedRank F J.1) j

def supportMass (hm : 0 < m) (N ζ C : ℝ) (w : Sym2 V → ℝ)
    (wl : Sym2 V → Fin m → ℝ) (D : Support V) :=
  supportF hm D (capFactor (N^ζ) w D) wl C

def Prepared (r : Rules V) (R : ℕ) (N c ε α : ℝ) (w : Sym2 V → ℝ)
    (f : Support V → ℝ) : Prop :=
  r.H.Connected ∧ exteriorRank r.F r.H < r.g ∧
  (∀ i j, i ∈ r.H.verts → j ∉ r.H.verts → w s(i,j) ≤ N^(2*ε)) ∧
  ∀ ret n j, n ∈ Finset.Icc 1 r.n → j ≤ R →
    ∑ D ∈ slice r ret R n j, f D ≤ Real.exp (203*(n:ℝ)/c)*N^rate r ret ε α j

theorem prepare {K : ℕ} {δ α ε ζ C : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (ha : 0 < α) (he : 0 < ε) (hz : 2*ε < ζ) (cp : 0 ≤ C) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α*(R:ℝ) < 1 → ∀ᶠ Z : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {U : Type} [Fintype U] {m : ℕ} (hm : 0 < m) (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected K g R δ α ε ζ c Z N F H w wl → ∀ reg M,
      Prepared ⟨H,F,reg,⌈c*Real.log N⌉₊,M,K,g,δ⟩ R N c ε α w (supportMass hm N ζ C w wl) := by
  intro g R ar
  let u := C+68*(R+1:ℝ)
  filter_upwards [boundary_paper29 hk hd hu ha he ar, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((200*u+u^2)/ε)] with Z bound z z'
  have zp : 0 < Z := by linarith
  have big : 200*Z*u+u^2 ≤ ε*Z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp z') zp.le,
      mul_le_mul_of_nonneg_right z (sq_nonneg u)]
  have smallC : C^2/Z^2 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have su : C ≤ u := by unfold u; linarith [Nat.cast_nonneg (α:=ℝ) R]
    nlinarith
  intro c hc
  filter_upwards [bound c hc,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/c))] with N bd hn hl
  intro U _ m hm F H w hw wl hwl mass sel reg M
  obtain ⟨rank,J,rfl,pos,rk,sz,budget⟩ := sel
  let r : Rules U := ⟨J.1.sub,F,reg,⌈c*Real.log N⌉₊,M,K,g,δ⟩
  have np : 0 < N := by linarith
  have mp := Real.rpow_pos_of_pos np ζ
  have touch := (bd F mp w hw wl hwl mass J pos rk sz budget).2
  refine ⟨J.2,rk,?_,?_⟩
  · intro i j a b
    have ne : i ≠ j := fun e => b (e ▸ a)
    have t : touching29 J.1.sub s(i,j) := ⟨fun e => b (show J.1.sub.Adj i j from e).snd_mem,
      i,j,rfl,a,ne⟩
    exact (touch _ t).2 fun p => b (p j (Sym2.mem_mk_right ..))
  intro ret n j h hj
  let S := slice r ret R n j
  have small : (n:ℝ) ≤ 2*c*Real.log N := by
    have le : (n:ℝ) ≤ (⌈c * Real.log N⌉₊:ℝ) := by
      exact_mod_cast (show n ≤ ⌈c * Real.log N⌉₊ from (Finset.mem_Icc.mp h).2)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ c * Real.log N by positivity [Real.log_pos hn]),
      (div_le_iff₀ hc).mp hl]
  cases ret
  · apply le_trans (exterior_absolute F hc zp hn cp w hm wl hwl n j S ?_ small smallC (rank j hj))
    · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg np.le _)
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hc.le
    intro D mem
    obtain ⟨a,e,b⟩ := Finset.mem_filter.mp mem
    exact ⟨(Finset.mem_filter.mp a).2.1,e,b⟩
  · by_cases jr : j ≤ R-stampedRank F J.1
    · obtain ⟨s1,s2⟩ := max_le_iff.mp sz
      have sh : (edgeCount J.1:ℝ) ≤ 100*c*Real.log N := by
        rw [mul_assoc]; exact (div_le_iff₀ (mul_pos hc (Real.log_pos hn))).mp s1
      have lim : edgeCount J.1+n ≤ ⌊300*c*Real.log N⌋₊ := by apply Nat.le_floor; push_cast; linarith
      let t := if rankThreshold K δ (stampedRank F J.1+j) ≤ -60 then (-20:ℝ) else ε-α*j
      have eq : rate r true ε α j = ε+t := by
        simp [rate,rankStop,r,base,t,show exteriorRank F J.1.sub = stampedRank F J.1 from rfl]
        split <;> ring
      change (∑ D ∈ slice r true R n j, supportMass hm N ζ C w wl D) ≤ _ * N^rate r true ε α j
      rw [eq]
      refine support_sum_relwords mp hc zp hn R big w (fun e => (hw e).le) wl hwl hm J F n j _
        pos sh ((div_le_iff₀ zp).mp s2) small lim hj _ ?_ ?_
      rotate_left
      ·
        have bb := budget j jr
        unfold cutoff29 at bb
        unfold t
        split <;> rename_i test <;> simp only [test,↓reduceIte] at bb <;> exact bb
      intro D mem
      obtain ⟨a,e,b⟩ := Finset.mem_filter.mp mem
      obtain ⟨con,ne,_,_,extra⟩ := (Finset.mem_filter.mp a).2
      obtain ⟨ds,meet⟩ := extra rfl
      refine ⟨con,ne,e,ds,meet,?_,b⟩
      intro i v h ad
      have l := touch s(i,v) ⟨Set.disjoint_left.mp ds.symm (show s(i,v) ∈ D.edgeSet from ad),
        i,v,rfl,h,D.adj_sub ad⟩
      have z := Real.rpow_lt_rpow_of_exponent_lt hn hz
      by_cases ii : ∀ x ∈ s(i,v), x ∈ J.1.sub.verts
      · have y := (l.1 ii).trans (Real.rpow_le_rpow_of_exponent_le hn.le (show 2*ε-α ≤ 2*ε by linarith))
        exact ((min_lt_iff.mp (y.trans_lt z)).resolve_right (lt_irrefl _)).le
      exact (l.2 ii).trans z.le
    · have em : slice r true R n j = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro D mem
        obtain ⟨a,_,b⟩ := Finset.mem_filter.mp mem
        have v := (Finset.mem_filter.mp a).2.2.2.2.1
        rw [b] at v
        change stampedRank F J.1 + j ≤ R at v
        omega
      change (∑ D ∈ slice r true R n j, _) ≤ _
      rw [em,Finset.sum_empty]
      positivity

variable {n : ℕ} {P : GroupSystem n} {B : ExtendedBackground}
  {p : LocalTestParams} {β γ C A c : ℝ}

lemma physical_weights (hp : Prefix B p β γ C A c P) (hn : 3 ≤ (n:ℝ)) (ha : 0 < A)
    (f : Sym2 (Fin n) → LocalEdge P) :
    (∀ e, 0 < total B A f e) ∧ (∀ e l, 0 ≤ stamps B A f e l) ∧
    (∀ e, ∑ l, stamps B A f e l = total B A f e) := by
  obtain ⟨nn,mass,_⟩ := stamp_law hp hn ha f
  refine ⟨?_,nn,mass⟩
  intro e
  have hi := prefix_info hp
  have np : 3 ≤ P.N := by
    obtain ⟨_,_,_,_,_,sys,_⟩ := hp
    rwa [sys.2.2.2.2.1]
  let i := (f e).left
  let j := (f e).right
  have sep : ∀ t ∈ Icc (0:ℝ) P.t₁, 0 < P.r i j t :=
    (regular (f e) hi.2.1 le_rfl).pos
  change 0 < P.totalWeight i j B.T A
  unfold GroupSystem.totalWeight
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=P.blockWeight i j B.T A)
    (fun l _ => P.blockWeight_nonneg B.hT ha np sep hi.2.2.1 l)
    (Finset.mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ blockCount P.N from ⟨le_rfl,one_le_blockCount np⟩)))
  have hr := sep 0 ⟨le_rfl,hi.2.2.1⟩
  have hq := P.qScale_pos_of_r_pos hr
  have hw := P.W_int_nonneg sep (blockTrunc_measurableSet B.T P.N P.t₁ 1)
    (blockTrunc_subset_Icc _ _ _ _)
  have hy := P.I_int_nonneg i j (blockTrunc B.T P.N P.t₁ 1)
  have hl := log_pos_of_three_le np
  have bl := blockLen_pos B.hT np
  simp only [GroupSystem.blockWeight,one_ne_zero,↓reduceIte]
  positivity [P.hN]

lemma ready {r : Rules V} {R : ℕ} (hk : 10 ≤ r.K) (hd : 0 < r.δ) (hu : r.δ < 1/10)
    (g : r.g = firstRank (K:=r.K) (by omega) r.δ (-30))
    (rank : R = firstRank (K:=r.K) (by omega) r.δ (-64))
    (hc : r.H.Connected) (hr : exteriorRank r.F r.H < r.g)
    (nm : 0 < r.n) (mm : 0 < r.M)
    (reg : ∀ i j, i ∈ r.H.verts → j ∉ r.H.verts → s(i,j) ∈ r.reg) : Ready r R := by
  refine ⟨hc,?_,hk,hd,hu,g,rank,reg⟩
  intro ret i
  have e : (start i).support = ⊥ := by
    refine Subgraph.ext ?_ ?_
    · ext v; simp [ForceWalk.support]
    funext a b
    simp [ForceWalk.support]
  have rp : repeats r.reg (start i) = ∅ := by
    ext x
    simp [repeats,e]
  have gt : 1 < r.g := by
    have a := (rank_range29 hk hd hu).1
    rw [g]
    omega
  have low := (first_spec (K:=r.K) (by omega) r.δ (-30)).2 _ (g ▸ hr)
  have z : exteriorRank r.F (⊥ : Support V) = 1 := by simp [exteriorRank]
  unfold stop
  rw [rp,e,Finset.card_empty,Subgraph.edgeSet_bot,Set.ncard_empty]
  refine not_or.mpr ⟨not_le.mpr nm,not_or.mpr ⟨not_le.mpr mm,?_⟩⟩
  cases ret
  · simpa [z] using gt
  · simp only [↓reduceIte,sup_bot_eq]
    linarith


lemma log_count {ε c T L : ℝ} (he : 0 < ε) (hc : 0 < c) (hl : 1 ≤ L) (R k : ℕ) :
    ∀ᶠ N : ℝ in atTop, (⌈c*Real.log N⌉₊:ℝ)*(R+1:ℝ)*
      ((2 * (max 1 T)^R * (8*L)^(2*R*k)) * Real.log N ^ (4*R*k)) ≤ N^ε := by
  let K := (c+1)*(R+1:ℝ)*(2 * (max 1 T)^R * (8*L)^(2*R*k))
  have kp : 0 < K := by unfold K; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), (isLittleO_log_rpow_rpow_atTop ((4*R*k+1:ℕ):ℝ) he).bound
      (inv_pos.mpr kp)] with N hn h b
  have lp := Real.log_pos hn
  have np : 0 < N := by linarith
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos lp _),
    abs_of_pos (Real.rpow_pos_of_pos np _)] at b
  have sz : (⌈c*Real.log N⌉₊:ℝ) ≤ (c+1)*Real.log N := by
    linarith [Nat.ceil_lt_add_one (mul_pos hc lp).le]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sz
    (by positivity : 0 ≤ (R:ℝ)+1)) (by positivity))
  apply le_trans _ ((le_inv_mul_iff₀ kp).mp b)
  unfold K
  rw [pow_succ]
  exact le_of_eq (by ring)

lemma factorial_pay {ε c T A C : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (hc : 0 < c)
    (ht : 0 ≤ T) (ha : 0 < A) (hp : 0 ≤ C) (R : ℕ)
    (small : 1*T*C*A*Real.exp (244/c) ≤ ε/2) :
    ∀ᶠ N : ℝ in atTop, ∀ n ∈ Finset.Icc 1 ⌈c*Real.log N⌉₊,
    extWeightB R C 1 A (Real.log N) c T n ≤
      N^(if ⌈c*Real.log N⌉₊ ≤ n then (-40:ℝ) else ε) := by
  filter_upwards [exterior_factorials R hp zero_le_one ha.le hc ht he hu small,
    eventually_gt_atTop (1:ℝ)] with N a hn
  intro n h
  split
  next z =>
    rw [le_antisymm (Finset.mem_Icc.mp h).2 z]
    exact a.2.2
  exact (Finset.single_le_sum (f:=extWeightB R C 1 A (Real.log N) c T)
    (fun n _ => extWeightB_nonneg R hp zero_le_one ha.le (Real.log_pos hn).le ht n) h).trans a.2.1

lemma regular_cross {Q : GroupSystem n} (hp : Prefix B p β γ C A c P)
    (hq : Prefix B p β γ C A c Q) (hn : 3 ≤ n) (ha : 0 < A)
    (e : Sym2 (Fin n)) (ne : ¬ e.IsDiag) {ε : ℝ} (_he : 2*ε < 1/10)
    (ex : ∀ (u : LocalEdge P) (v : LocalEdge Q), u.left = v.left → u.right = v.right →
      (u.omega B.T B.Tbar A).real univ ≤ P.N^(2*ε) →
        cost 2 n (min P.t₁ Q.t₁) (radius u) (radius v) ≤ (n:ℝ)^(-(p.chi/5))) :
    let f := labels hn (prefix_info hp).1
    let g := labels hn (prefix_info hq).1
    total B A f e ≤ (n:ℝ)^(2*ε) → e ∈ regularEdges p f g := by
  intro f g w
  have eq : P.N = n := by
    obtain ⟨_,_,_,_,_,sys,_⟩ := hp
    exact sys.2.2.2.2.1
  have np : 3 ≤ P.N := by rw [eq]; exact_mod_cast hn
  have x : s((f e).left,(f e).right) = e := labels_spec _ _ _ ne
  have y : s((g e).left,(g e).right) = e := labels_spec _ _ _ ne
  rcases Sym2.eq_iff.mp (x.trans y.symm) with ⟨l,u⟩|⟨l,u⟩
  · apply ex _ _ l u
    rw [omega_weight hp np ha,eq]
    exact w
  have lt : (f e).left < (f e).right := (f e).property.1
  rw [l,u] at lt
  exact False.elim ((g e).property.1.not_gt lt)

end
end CoulombR3.Section3.Exterior

