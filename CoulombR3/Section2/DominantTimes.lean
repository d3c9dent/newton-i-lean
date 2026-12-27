import CoulombR3.Section2.DominantArms
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)

noncomputable def swapStamp29 (e : Sym2 V) (p : C × Fin m) : C × Fin m :=
  if h : e ∈ p.1.1.sub.edgeSet then
    (⟨⟨p.1.1.sub, Function.update p.1.1.stamp e (some p.2), by
        intro f
        by_cases hf : f = e
        · subst f; simp [h]
        · simp [Function.update_of_ne hf,p.1.1.stamp_support]⟩,p.1.2⟩,
      (p.1.1.stamp e).getD p.2)
  else p

lemma swapStamp_inv29 (e : Sym2 V) : Function.Involutive (swapStamp29 (G:=G) (m:=m) e) := by
  rintro ⟨X,l⟩
  by_cases h : e ∈ X.1.sub.edgeSet
  · obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp ((X.1.stamp_support e).mpr h)
    simp only [swapStamp29,h,↓reduceDIte,hk,Option.getD_some,Function.update_self]
    refine Prod.ext (Subtype.ext (StampedSubgraph.ext rfl ?_)) rfl
    funext f
    by_cases hf : f = e
    · subst f; simp [hk]
    · simp [Function.update_of_ne hf]
  · simp [swapStamp29,h]

lemma change_penalty29 {B c N : ℝ} (hb : 1 ≤ B) (hn : 1 < N)
    (X Y : C) (e : Sym2 V) (h : X.1.sub = Y.1.sub)
    (hs : ∀ f, f ≠ e → X.1.stamp f = Y.1.stamp f)
    (hu : stampVariation X.1 ≤ 100*B) :
    Real.exp (-penaltyS c B (Real.log N) X.1) ≤
      N^(404/B) * Real.exp (-penaltyS c B (Real.log N) Y.1) := by
  have hp := Real.log_pos hn
  have bp : 0 < B := by linarith
  have diff := le_trans (le_abs_self _) (stampVariation_update_diff_le_two X.1 Y.1 e h hs)
  have sq := pow_le_pow_left₀ (stampVariation_nonneg _) (show stampVariation Y.1 ≤ stampVariation X.1 + 2 by linarith) 2
  have bound : stampVariation Y.1 ^ 2 - stampVariation X.1 ^ 2 ≤ 404 * B := by nlinarith
  have eq : edgeCount X.1 = edgeCount Y.1 := by rw [edgeCount,edgeCount,h]
  rw [Real.rpow_def_of_pos (by linarith : 0 < N),← Real.exp_add,Real.exp_le_exp,penaltyS,penaltyS,eq]
  have a := mul_le_mul_of_nonneg_left bound hp.le
  have b := div_le_div_of_nonneg_right a (sq_nonneg B)
  rw [show Real.log N * (404 * B) / B^2 = Real.log N * (404/B) by field_simp] at b
  rw [mul_sub,sub_div] at b
  linarith

lemma mass_swap29 (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) {B c N M : ℝ} (hb : 1 ≤ B) (hn : 1 < N)
    (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ wl e l)
    (hz : 0 < selectionZ F A R a (weightP M c B (Real.log N) w wl))
    (X Y : C) (e : Sym2 V) (k l : Fin m) (h : X.1.sub = Y.1.sub)
    (hs : ∀ f, f ≠ e → X.1.stamp f = Y.1.stamp f)
    (hk : X.1.stamp e = some k) (hl : Y.1.stamp e = some l)
    (hu : stampVariation X.1 ≤ 100*B) :
    let P := selectionMass F A R a (weightP M c B (Real.log N) w wl)
    P X * wl e l ≤ N^(404/B) * P Y * wl e k := by
  intro P
  have he : e ∈ edgeFinset X.1 := mem_edgeFinset.mpr (StampedSubgraph.mem_edgeSet_of_stamp_eq_some hk)
  have eq : edgeFinset Y.1 = edgeFinset X.1 := by ext; rw [mem_edgeFinset,mem_edgeFinset,h]
  have prod : edgeWeightProd wl X.1 * wl e l = edgeWeightProd wl Y.1 * wl e k := by
    unfold edgeWeightProd
    rw [eq,← Finset.prod_erase_mul _ _ he,← Finset.prod_erase_mul _ _ he,hk,hl]
    rw [mul_right_comm]
    congr 2
    apply Finset.prod_congr rfl
    intro f hf
    rw [hs f (Finset.mem_erase.mp hf).1]
  have nn : 0 ≤ edgeWeightProd wl X.1 := by
    apply Finset.prod_nonneg
    intro f _
    split <;> first | exact zero_le_one | apply hw
  have t := change_penalty29 (c:=c) hb hn X Y e h hs hu
  unfold P selectionMass
  rw [stampedRank_congr_sub (F:=F) h,h]
  split
  · unfold weightP
    rw [h]
    have b := mul_le_mul_of_nonneg_right t (show 0 ≤ a (stampedRank F Y.1) * capFactor M w Y.1.sub *
        (edgeWeightProd wl X.1 * wl e l) / selectionZ F A R a (weightP M c B (Real.log N) w wl) from
      div_nonneg (mul_nonneg (mul_nonneg (ha _) (Real.exp_pos _).le) (mul_nonneg nn (hw _ _))) hz.le)
    unfold weightP at b
    refine le_trans (le_of_eq ?_) (b.trans_eq ?_)
    · ring
    · rw [prod]; ring
  · simp



noncomputable def bad29 (q : Sym2 V → Fin m → ℝ) (X : C) (e : Sym2 V) :=
  match X.1.stamp e with
  | none => (0:ℝ)
  | some k => q e k

theorem edge_bad29 (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) {B c N M d : ℝ} (hb : 1 ≤ B) (hn : 1 < N)
    (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ wl e l)
    (hs : ∀ e, ∑ l, wl e l = w e) (pos : ∀ e, 0 < w e)
    (hz : 0 < selectionZ F A R a (weightP M c B (Real.log N) w wl))
    (q : Sym2 V → Fin m → ℝ) (hq : ∀ e l, 0 ≤ q e l)
    (hbnd : ∀ e, ∑ l, wl e l * q e l ≤ N^(-d) * w e)
    (s : Finset C) (t : ℝ) (good : ∀ X ∈ s, stampVariation X.1 ≤ 100*B ∧ (edgeCount X.1:ℝ) ≤ t)
    (e : Sym2 V) :
    let P := selectionMass F A R a (weightP M c B (Real.log N) w wl)
    ∑ X ∈ s, P X * bad29 q X e ≤
      ∑ X : C, if (edgeCount X.1:ℝ) ≤ t ∧ e ∈ edgeFinset X.1 then N^(404/B-d)*P X else 0 := by
  intro P
  have hp : ∀ X, 0 ≤ P X := selectionMass_nonneg ha (weightP_nonneg _ _ _ _ _ _ hw) hz
  have np : 0 < N := by linarith
  let f := fun p : C × Fin m => if (edgeCount p.1.1:ℝ) ≤ t ∧ e ∈ edgeFinset p.1.1 then
    N^(404/B) * P p.1 * (wl e p.2 * q e p.2) else 0
  have nn (p : C × Fin m) : 0 ≤ f p := by
    unfold f; split
    · exact mul_nonneg (mul_nonneg (by positivity) (hp _)) (mul_nonneg (hw _ _) (hq _ _))
    · exact le_rfl
  have one (p : C × Fin m) :
      (if p.1 ∈ s then P p.1 * bad29 q p.1 e * wl e p.2 else 0) ≤ f (swapStamp29 e p) := by
    split
    next h =>
      by_cases he : e ∈ p.1.1.sub.edgeSet
      · obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp ((p.1.1.stamp_support e).mpr he)
        let Y := (swapStamp29 e p).1
        have eq : p.1.1.sub = Y.1.sub := by simp [Y,swapStamp29,he]
        have st : Y.1.stamp e = some p.2 := by simp [Y,swapStamp29,he]
        have eq' : (swapStamp29 e p).2 = k := by simp [swapStamp29,he,hk]
        have other : ∀ i, i ≠ e → p.1.1.stamp i = Y.1.stamp i := by
          intro i hi; simp [Y,swapStamp29,he,hi]
        have b := mass_swap29 F A R a ha hb hn w wl hw hz p.1 Y e k p.2 eq other hk st (good _ h).1
        have ht : (edgeCount Y.1:ℝ) ≤ t ∧ e ∈ edgeFinset Y.1 := by
          rw [edgeCount,mem_edgeFinset,← eq]; exact ⟨(good _ h).2,he⟩
        unfold f
        rw [if_pos ht,eq',bad29,hk]
        change P p.1 * q e k * wl e p.2 ≤ N^(404/B)*P Y*(wl e k*q e k)
        rw [mul_right_comm,← mul_assoc]
        exact mul_le_mul_of_nonneg_right b (hq _ _)
      · rw [bad29,p.1.1.stamp_eq_none_of_not_mem he]
        simpa using nn (swapStamp29 e p)
    next => exact nn _
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => one p)
  have eq : ∑ p : C × Fin m, f (swapStamp29 e p) = ∑ p, f p :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (swapStamp_inv29 e)) f
  rw [eq] at b
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at b
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,← Finset.mul_sum,hs,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at b
  apply le_of_mul_le_mul_right _ (pos e)
  rw [Finset.sum_mul,Finset.sum_mul]
  refine b.trans (Finset.sum_le_sum ?_)
  intro X _
  unfold f
  by_cases h : (edgeCount X.1:ℝ) ≤ t ∧ e ∈ edgeFinset X.1
  · simp only [h,and_self,↓reduceIte,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hbnd e) (mul_nonneg (Real.rpow_pos_of_pos np _).le (hp X))).trans_eq ?_
    rw [sub_eq_add_neg,Real.rpow_add np]
    ring
  · simp only [if_neg h,Finset.sum_const_zero,zero_mul,le_refl]

lemma union29 {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    1 - ∏ i ∈ s, (1-p i) ≤ ∑ i ∈ s, p i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp' i))
    nlinarith [mul_nonneg (hp i) (Finset.sum_nonneg (s:=s) fun j _ => hp j)]

noncomputable def clean29 (q : Sym2 V → Fin m → ℝ) (X : C) :=
  ∏ e : Sym2 V, (1 - bad29 q X e)


theorem assigned_bad29 (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) {B c N M d : ℝ} (hb : 1 ≤ B) (hn : 1 < N)
    (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ wl e l)
    (hs : ∀ e, ∑ l, wl e l = w e) (pos : ∀ e, 0 < w e)
    (hz : 0 < selectionZ F A R a (weightP M c B (Real.log N) w wl))
    (q : Sym2 V → Fin m → ℝ) (hq : ∀ e l, 0 ≤ q e l)
    (hbnd : ∀ e, ∑ l, wl e l * q e l ≤ N^(-d) * w e)

    (hq' : ∀ e l, q e l ≤ 1)
    (s : Finset C) (t : ℝ) (ht : 0 ≤ t)
    (good : ∀ X ∈ s, stampVariation X.1 ≤ 100*B ∧ (edgeCount X.1:ℝ) ≤ t) :
    let P := selectionMass F A R a (weightP M c B (Real.log N) w wl)
    ∑ X ∈ s, P X * (1-clean29 q X) ≤ t * N^(404/B-d) := by
  intro P
  let W : C → ℝ := weightP M c B (Real.log N) w wl
  let Z := selectionZ F A R a W
  have hsum_mass : ∑ H : ConnStampedSubgraph G (Fin m), selectionMass F A R a W H = 1 := by
    have hnum : ∑ H : ConnStampedSubgraph G (Fin m),
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R then
          a (stampedRank F (H : StampedSubgraph G (Fin m))) * W H else 0) = Z := by
      unfold Z selectionZ specifiedRankSum
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro H _
      by_cases hA : A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
      · simp only [hA, and_self, ↓reduceIte]
        have hmem : stampedRank F (H : StampedSubgraph G (Fin m)) ∈ Finset.range (R + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hA.2)
        rw [Finset.sum_eq_single (stampedRank F (H : StampedSubgraph G (Fin m)))]
        · simp
        · intro g _ hne; simp [hne.symm]
        · intro hnot; exact absurd hmem hnot
      · simp only [hA, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro g hg
        have hgR : g ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
        split_ifs with h
        · exfalso; exact hA ⟨h.1, h.2 ▸ hgR⟩
        · simp
    unfold selectionMass
    change (∑ H : ConnStampedSubgraph G (Fin m),
      if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R then
        a (stampedRank F (H : StampedSubgraph G (Fin m))) * W H / Z
      else 0) = 1
    have hdiv : ∀ H : ConnStampedSubgraph G (Fin m),
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R then
          a (stampedRank F (H : StampedSubgraph G (Fin m))) * W H / Z else 0) =
        (if A ≤ H.1.sub ∧ stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R then
          a (stampedRank F (H : StampedSubgraph G (Fin m))) * W H else 0) / Z := fun H => by
      split_ifs <;> simp
    simp_rw [hdiv]
    rw [← Finset.sum_div, hnum, div_self hz.ne']

  have hp : ∀ X, 0 ≤ P X := selectionMass_nonneg ha (weightP_nonneg _ _ _ _ _ _ hw) hz
  have np : 0 < N := by linarith
  calc
    _ ≤ ∑ X ∈ s, ∑ e, P X * bad29 q X e := by
      apply Finset.sum_le_sum
      intro X _
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hp X)
      exact union29 _ (bad29 q X) (by intro e; unfold bad29; split <;> simp [hq])
        (by intro e; unfold bad29; split <;> simp [hq'])
    _ ≤ ∑ e, ∑ X : C, if (edgeCount X.1:ℝ) ≤ t ∧ e ∈ edgeFinset X.1 then
        N^(404/B-d)*P X else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun e _ => edge_bad29 F A R a ha hb hn w wl hw hs pos hz q hq hbnd s t good e
    _ ≤ ∑ X : C, t * N^(404/B-d) * P X := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro X _
      rw [mul_assoc]
      have nn := mul_nonneg (Real.rpow_pos_of_pos np (404/B-d)).le (hp X)
      by_cases hX : (edgeCount X.1:ℝ) ≤ t
      · simp only [hX,true_and,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
          Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ nn
        rwa [← show edgeCount X.1 = (edgeFinset X.1).card from
          Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      · simp only [hX,false_and,↓reduceIte,Finset.sum_const_zero]
        exact mul_nonneg ht nn
    _ = _ := by rw [← Finset.mul_sum,show ∑ X, P X = 1 from hsum_mass,mul_one]

theorem selection_time29
    [DecidableEq V] [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (A : G.Subgraph) (G_rank R : ℕ)
    {M c B N : ℝ} (hM : 0 < M) (hc : 0 < c) (hb : 2 ≤ B) (hN : 1 < N)
    (hc1 : 1 ≤ c * Real.log N)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (hsum : ∀ e, ∑ l : Fin m, wl e l = w e)
    (a : ℕ → ℝ) (ha0 : ∀ g, 0 ≤ a g) (ha_max : ∀ g ≤ R, a g ≤ N)
    (T : ℕ → ℕ → ℝ) (hT : ∀ g j, 0 < T g j)
    (s : ℕ → ℝ) (hs : ∀ g, 0 ≤ s g)
    (d : ℝ) (q : Sym2 V → Fin m → ℝ) (hq : ∀ e l, 0 ≤ q e l) (hq' : ∀ e l, q e l ≤ 1)
    (hbnd : ∀ e, ∑ l, wl e l * q e l ≤ N^(-d) * w e)
    (hZpos : 0 < selectionZ F A R a (weightP (G := G) M c B (Real.log N) w wl))
    (hZ2 : ∀ j ≤ R,
      rankSum F (weightP (G := G) M c B (Real.log N) w wl) j ≤ N ^ (2 : ℝ))
    :
    let n := ⌊300*c*Real.log N⌋₊
    let W := weightP (G := G) M c B (Real.log N) w wl
    let Z := selectionZ F A R a W
    let Good : ConnStampedSubgraph G (Fin m) → Prop := fun H =>
      A ≤ H.1.sub ∧
      stampedRank F (H : StampedSubgraph G (Fin m)) < G_rank ∧
      graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m)) ≤ 100 ∧
      (∀ j ≤ R - stampedRank F (H : StampedSubgraph G (Fin m)),
        extensionWeight F W n H j ≤ T (stampedRank F (H : StampedSubgraph G (Fin m))) j) ∧
      (∀ e ∈ cyclicEdgesOutside A H, s (stampedRank F (H : StampedSubgraph G (Fin m))) ≤ w e)
    1 - (∑ H : ConnStampedSubgraph G (Fin m),
          if Good H then selectionMass F A R a W H * clean29 q H else 0)
      ≤ (∑ g ∈ Finset.Icc G_rank R, a g * specifiedRankSum F A W g) / Z +
        (N * (((R : ℝ) + 1) ^ 2 * N ^ (4 - (100 : ℝ) ^ 2 / 100))) / Z +
        selectionBound F A R n a W T s +
        100*c*Real.log N * N^(404/B-d) := by

  intro n W Z Good
  have lp := Real.log_pos hN
  have bp : 0 < B := by linarith
  have hn : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have sz (X : ConnStampedSubgraph G (Fin m)) (h : graphSizeD c B (Real.log N) X.1 ≤ 100) :
      stampVariation X.1 ≤ 100*B ∧ (edgeCount X.1:ℝ) ≤ 100*c*Real.log N := by
    obtain ⟨x,y⟩ := max_le_iff.mp h
    exact ⟨(div_le_iff₀ bp).mp y,by rw [mul_assoc]; exact (div_le_iff₀ (mul_pos hc lp)).mp x⟩
  have nn (X : ConnStampedSubgraph G (Fin m)) : 0 ≤ 1-clean29 q X := by
    apply sub_nonneg.mpr
    apply Finset.prod_le_one₀
    · intro e _
      apply sub_nonneg.mpr
      unfold bad29
      split <;> simp [hq']
    · intro e _
      apply sub_le_self
      unfold bad29
      split <;> simp [hq]
  have h := proposition_2_9_selection F hF A G_rank R n hn hM hc bp hN
    ((div_le_one (by linarith)).mpr hc1) ((div_le_one bp).mpr hb)
    w hw wl hwl hsum a ha0 ha_max T hT s hs (fun X => 1-clean29 q X) nn hZpos hZ2
    (fun X hx => Nat.le_floor ((sz X hx).2.trans (by linarith)))
  simp only [sub_sub_cancel] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_filter]
  exact assigned_bad29 F A R a ha0 (by linarith : 1 ≤ B) hN w wl hwl hsum hw hZpos q hq hbnd hq'
    _ _ (by positivity) (fun X hx => sz X (Finset.mem_filter.mp hx).2.2.2.1)

end CoulombR3.Section2







