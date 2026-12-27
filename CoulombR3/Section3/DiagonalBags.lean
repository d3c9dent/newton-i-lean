import CoulombR3.Section3.DiagonalRange
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter

def pack (D : Family V) : Support V where
  verts := {v | ∃ w, s(v,w) ∈ D ∧ v ≠ w}
  Adj v w := s(v,w) ∈ D ∧ v ≠ w
  adj_sub h := h.2
  edge_vert h := ⟨_,h⟩
  symm := ⟨fun v w h => ⟨by rw [Sym2.eq_swap]; exact h.1, Ne.symm h.2⟩⟩

def bags (r : Rules V) (J : Family V) (n j : ℕ) :=
  (outer r J).powerset.filter fun D => D.card = n ∧
    edgeRank r D = exteriorRank r.F r.H + j

variable {r : Rules V} {J D : Family V} {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}

lemma pack_edges (tr : Along r J P) (sub : D ⊆ J) : (pack D).edgeSet = ↑D := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    change (s(x,y) ∈ D ∧ x ≠ y) ↔ s(x,y) ∈ D
    exact ⟨And.left,fun h => ⟨h,tr.proper _ (sub h)⟩⟩

lemma pack_inverse (tr : Along r J P) (sub : D ⊆ J) : edges (pack D) = D := by
  ext; simp only [edges,Set.Finite.mem_toFinset,pack_edges tr sub,Finset.mem_coe]

lemma pack_verts (tr : Along r J P) (sub : D ⊆ J) :
    (pack D).verts = ↑(D.biUnion Sym2.toFinset) := by
  ext x
  simp only [Finset.mem_coe, Finset.mem_biUnion, Sym2.mem_toFinset]
  constructor
  · rintro ⟨w,h,_⟩
    exact ⟨_,h,Sym2.mem_mk_left ..⟩
  rintro ⟨e,h,m⟩
  induction e using Sym2.ind with
  | _ v w =>
    have ne : v ≠ w := tr.proper _ (sub h)
    rcases Sym2.mem_iff.mp m with rfl|rfl
    · exact ⟨_,h,ne⟩
    exact ⟨_,by rw [Sym2.eq_swap]; exact h,ne.symm⟩

lemma pack_rank (tr : Along r J P) (sub : D ⊆ J) :
    exteriorRank r.F (r.H ⊔ pack D) = edgeRank r D := by
  have e : (r.H ⊔ pack D).edgeSet = ↑(edges r.H ∪ D) := by
    rw [Subgraph.edgeSet_sup,pack_edges tr sub,Finset.coe_union]
    simp [edges]
  have v : (r.H ⊔ pack D).verts = ↑(touchVerts r.H D) := by
    rw [Subgraph.verts_sup,pack_verts tr sub,touchVerts,Finset.coe_union]
    simp [vertices]
  unfold exteriorRank edgeRank
  rw [e,v,← Finset.coe_inter,Set.ncard_coe_finset,Set.ncard_coe_finset,Set.ncard_coe_finset]

lemma mem_bags {n j : ℕ} (h : D ∈ bags r J n j) :
    D ⊆ outer r J ∧ D.card = n ∧ edgeRank r D = exteriorRank r.F r.H + j := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp h
  exact ⟨Finset.mem_powerset.mp a,b⟩

def BagBound (r : Rules V) (J : Family V) (R : ℕ) (N c ε α : ℝ)
    (w : Sym2 V → ℝ) : Prop :=
  ∀ n ≤ r.n, ∀ j ≤ R - exteriorRank r.F r.H,
    ∑ D ∈ bags r J n j, ∏ e ∈ D, w e ≤
      Real.exp (203*(n:ℝ)/c)*N^rate r true ε α j

theorem prepare_bags {K : ℕ} {δ α ε ζ : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (ha : 0 < α) (he : 0 < ε) (hz : 2*ε < ζ) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α*(R:ℝ) < 1 → ∀ᶠ Z : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {U : Type} [Fintype U] {m : ℕ} (F : Finset (Sym2 U)) (H : Support U)
      (w : Sym2 U → ℝ), (∀ e, 0 < w e) → ∀ (wl : Sym2 U → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = w e) →
      Selected K g R δ α ε ζ c Z N F H w wl →
      let r : Rules U := ⟨H,F,∅,⌈c*Real.log N⌉₊,0,K,g,δ⟩
      RangeData r R ∧ ∀ (J : Family U) {x y : U} {P : (⊤ : SimpleGraph U).Walk x y},
        Along r J P → BagBound r J R N c ε α w := by
  intro g R ar
  let u := 48*(1+(R:ℝ))
  filter_upwards [boundary_paper29 hk hd hu ha he ar, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((200*u+u^2)/ε)] with Z bound z z'
  have zp : 0 < Z := by linarith
  have big : 200*Z*u+u^2 ≤ ε*Z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp z') zp.le,
      mul_le_mul_of_nonneg_right z (sq_nonneg u)]
  intro c hc
  filter_upwards [bound c hc,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/c))] with N bd hn hl
  intro U _ m F H w hw wl hwl mass sel
  obtain ⟨rank,J,rfl,pos,rk,sz,budget⟩ := sel
  let r : Rules U := ⟨J.1.sub,F,∅,⌈c*Real.log N⌉₊,0,K,g,δ⟩
  have np : 0 < N := by linarith
  have mp := Real.rpow_pos_of_pos np ζ
  have touch := (bd F mp w hw wl hwl mass J pos rk sz budget).2

  have lp := Real.log_pos hn
  change RangeData r R ∧ _
  refine ⟨⟨hk,hd,hu,rfl,rk,Nat.ceil_pos.mpr (mul_pos hc lp)⟩,?_⟩
  intro E x y P tr n h j jr
  change Along r E P at tr
  have hj : j ≤ R := le_trans jr (Nat.sub_le ..)
  have small : (n:ℝ) ≤ 2*c*Real.log N := by
    have le : (n:ℝ) ≤ (⌈c * Real.log N⌉₊:ℝ) := by
      exact_mod_cast (show n ≤ ⌈c * Real.log N⌉₊ from h)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ c * Real.log N by positivity [Real.log_pos hn]),
      (div_le_iff₀ hc).mp hl]
  obtain ⟨s1,s2⟩ := max_le_iff.mp sz
  have sh : (edgeCount J.1:ℝ) ≤ 100*c*Real.log N := by
    rw [mul_assoc]; exact (div_le_iff₀ (mul_pos hc (Real.log_pos hn))).mp s1
  have lim : edgeCount J.1+n ≤ ⌊300*c*Real.log N⌋₊ := by apply Nat.le_floor; push_cast; linarith
  let t := if rankThreshold K δ (stampedRank F J.1+j) ≤ -60 then (-20:ℝ) else ε-α*j
  have eq : rate r true ε α j = ε+t := by
    simp [rate,rankStop,r,base,t,show exteriorRank F J.1.sub = stampedRank F J.1 from rfl]
    split <;> ring
  let S := (bags r E n j).image pack
  have eqsum : (∑ D ∈ bags r E n j, ∏ e ∈ D, w e) = ∑ X ∈ S, ∏ e ∈ edges X, w e := by
    have inv (D) (m : D ∈ bags r E n j) := pack_inverse tr ((mem_bags m).1.trans Finset.sdiff_subset)
    have inj : Set.InjOn (pack (V:=U)) (↑(bags r E n j) : Set (Family U)) := by
      intro D a B b eq
      rw [← inv D a, ← inv B b,eq]
    unfold S
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro D hD
    rw [inv D hD]
  rw [eqsum,eq]
  refine disconnected_relwords mp hc zp hn R big w (fun e => (hw e).le) wl hwl mass J F n j _
    pos sh ((div_le_iff₀ zp).mp s2) small lim hj S P tr.simple tr.inside ?_ ?_
  · intro X m
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨sub,sz,rr⟩ := mem_bags hD
    have ds : D ⊆ E := sub.trans Finset.sdiff_subset
    refine ⟨fun _ h => h,?_,?_,fun v u adj => tr.crossing v u (sub adj.1),?_⟩
    · rw [pack_edges tr ds,Set.ncard_coe_finset,sz]
    · intro e eh
      rw [pack_edges tr ds] at eh
      have a := sub eh
      induction e using Sym2.ind with
      | _ v u =>
        have low (i l) (hi : i ∈ P.support) (hl : l ∉ J.1.sub.verts) :
            w s(i,l) ≤ N^ζ := by
          have ne : i ≠ l := fun eq => hl (eq ▸ tr.old i hi)
          have miss : s(i,l) ∉ J.1.sub.edgeSet := fun h => hl (show J.1.sub.Adj i l from h).snd_mem
          have p := (touch s(i,l) ⟨miss,i,l,rfl,tr.old _ hi,ne⟩).2 fun h =>
            hl (h _ (Sym2.mem_mk_right ..))
          exact p.trans (Real.rpow_le_rpow_of_exponent_le hn.le hz.le)
        rcases tr.crossing v u a with q|q
        · exact low v u q.1 q.2
        rw [Sym2.eq_swap]
        exact low u v q.1 q.2
    · exact (pack_rank tr ds).trans rr
  · have bb := budget j jr
    unfold cutoff29 at bb
    unfold t
    split <;> rename_i test <;> simp only [test,↓reduceIte] at bb <;> exact bb

end
end CoulombR3.Section3.Diagonal
