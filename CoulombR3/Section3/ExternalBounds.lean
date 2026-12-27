import CoulombR3.Section3.WordsFinal
import CoulombR3.Section3.External

open Filter SimpleGraph
open scoped Classical
namespace CoulombR3.Section3
open Section2
noncomputable section

theorem exterior_factorials (R : ℕ) {C₈ C₉ A c T ε : ℝ}
    (h8 : 0 ≤ C₈) (h9 : 0 ≤ C₉) (ha : 0 ≤ A) (hc : 0 < c) (ht : 0 ≤ T)
    (he : 0 < ε) (he1 : ε ≤ 1) (hs : C₉*T*C₈*A*Real.exp (244/c) ≤ ε/2) :
    ∀ᶠ N : ℝ in atTop,
    let n := ⌈c * Real.log N⌉₊
    let W := extWeightB R C₈ C₉ A (Real.log N) c T
    (∑ i ∈ Finset.Icc 1 n, Real.exp (41 * (i:ℝ) / c) * W i) ≤ N ^ ε ∧
    (∑ i ∈ Finset.Icc 1 n, W i) ≤ N ^ ε ∧ W n ≤ N ^ (-40:ℝ) := by
  let a := C₈*A*Real.exp (244/c)
  have a0 : 0 ≤ a := by unfold a; positivity
  let K := ((R:ℝ)+1)*(1+a)^(R+1)
  have k0 : 0 < K := by unfold K; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), (isLittleO_log_rpow_rpow_atTop ((R+1:ℕ):ℝ)
    (half_pos he)).bound (inv_pos.mpr k0)] with N hn hl h
  have hn0 : 0 < N := by linarith
  have lp : 0 < Real.log N := by linarith
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos lp _),
    abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at h
  have hh := (le_inv_mul_iff₀ k0).mp h
  apply factorial_weights_summable R _ (Nat.ceil_pos.mpr (mul_pos hc lp)) h8 h9 ha hc ht hn he1
    (Nat.le_ceil _)
  let x := C₈*A*Real.log N*Real.exp (244/c)
  have hx : x = a*Real.log N := by unfold x a; ring
  have h1 : ((R:ℝ)+1)*(1+x)^(R+1) ≤ N^(ε/2) := by
    apply le_trans _ hh
    unfold K
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by rw [hx]; positivity)
      (by rw [hx]; nlinarith) _) (by positivity)
  have h2 : Real.exp (C₉*T*x) ≤ N^(ε/2) := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hs lp.le]
  simpa only [← Real.rpow_add hn0, add_halves] using
    mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hn0.le _)


variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem supportF_le_connected {m : ℕ} (hm : 0 < m) (D : G.Subgraph) (hd : D.Connected)
    (M C : ℝ) (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ wl e l) :
    supportF hm D (capFactor M w D) wl C ≤ supportSumF M C w wl D := by
  let E := (Set.toFinite D.edgeSet).toFinset
  let f : (E → Fin m) → ConnStampedSubgraph G (Fin m) :=
    fun l => ⟨stampedOfEdgeFun hm D l, hd⟩
  have st (l : E → Fin m) (e : E) : (f l).1.stamp e = some (l e) := by
    have he : e.val ∈ D.edgeSet := by simpa [E] using e.property
    simp [f, stampedOfEdgeFun, stampedOfFun, he, E]
  have inj : Function.Injective f := by
    intro l r h
    funext e
    exact Option.some.inj (by rw [← st l e, ← st r e, h])
  let S := Finset.univ.filter fun l : E → Fin m => stampVariation (f l).1 ≤ C
  let W := fun H : ConnStampedSubgraph G (Fin m) =>
    if H.1.sub = D ∧ stampVariation H.1 ≤ C then edgeWeightProd wl H.1 else 0
  apply mul_le_mul_of_nonneg_left _ (capFactor_pos M w D).le
  apply le_trans (b := ∑ H ∈ S.image f, W H)
  · rw [Finset.sum_image inj.injOn]
    apply Finset.sum_le_sum
    intro l hl
    unfold W
    rw [ite_eq_left (show (f l).1.sub = D ∧ stampVariation (f l).1 ≤ C from
      ⟨rfl, (Finset.mem_filter.mp hl).2⟩)]
    unfold edgeWeightProd
    conv_rhs => rw [← Finset.prod_attach]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro e _
    rw [st l e]
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro H _ _
    unfold W
    split
    · exact edgeWeightProd_nonneg wl hw _
    · exact le_rfl


theorem exterior_sqrt_sum {ι : Type*} (S : Finset ι) (f g : ι → ℝ) {U : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (a : ∑ i ∈ S, f i ≤ U) (b : ∑ i ∈ S, g i ≤ U) :
    ∑ i ∈ S, Real.sqrt (f i * g i) ≤ U := by
  have hu := le_trans (Finset.sum_nonneg fun i _ => hf i) a
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i))
  simp only [Real.sq_sqrt (hf _), Real.sq_sqrt (hg _)] at h
  simp_rw [Real.sqrt_mul (hf _)]
  exact le_of_sq_le_sq (h.trans (by rw [sq]; exact mul_le_mul a b (Finset.sum_nonneg fun i _ => hg i) hu)) hu

theorem exterior_power {a b : ℝ} (hab : a < b) :
    ∀ᶠ N : ℝ in atTop, N^a ≤ N^b / 4 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with N hn h
  have q : N^(-(b-a)) < 1/4 := h
  rw [neg_sub, Real.rpow_sub hn, div_lt_iff₀ (Real.rpow_pos_of_pos hn _)] at q
  linarith

theorem exterior_absorption {δ ε α σ : ℝ} (hd : δ < 1/10) (he : 0 < ε)
    (hs : ε < min α σ / 100) (hu : min α σ < 1) :
    ∀ᶠ N : ℝ in atTop, ∀ Y Q : ℝ, 0 ≤ Y →
      Y ≤ 1 + N ^ (1 + δ + 3 * ε) + N ^ (-15 : ℝ) * Y →
      Q ≤ N ^ (4 * ε - min α σ) + N ^ (-15 : ℝ) * Y →
      Y ≤ N ^ (2:ℝ) ∧ Q ≤ N ^ (-min α σ / 2) := by
  filter_upwards [eventually_ge_atTop (2:ℝ), exterior_power (show (0:ℝ) < 2 by norm_num),
    exterior_power (show 1+δ+3*ε < 2 by linarith),
    exterior_power (show 4*ε-min α σ < -min α σ/2 by linarith),
    exterior_power (show (-13:ℝ) < -min α σ/2 by linarith)] with N hn h0 h1 h2 h3
  rw [Real.rpow_zero] at h0
  intro Y Q hy hp hr
  exact proposition_3_2_outside_absorption hn hy hp hr (by linarith) (by linarith [Real.rpow_pos_of_pos (show 0 < N by linarith) (-min α σ/2)])

def exteriorRank (F : Finset (Sym2 V)) (D : G.Subgraph) :=
  D.edgeSet.ncard + 1 + (D.edgeSet ∩ (F : Set (Sym2 V))).ncard - D.verts.ncard

theorem exterior_absolute [DecidableEq V] [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) {M c B N C ε t : ℝ} (hc : 0 < c) (hb : 0 < B)
    (hn : 1 < N) (hC : 0 ≤ C) (w : Sym2 V → ℝ) {m : ℕ} (hm : 0 < m)
    (wl : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ wl e l)
    (n j : ℕ) (S : Finset G.Subgraph)
    (hd : ∀ D ∈ S, D.Connected ∧ D.edgeSet.ncard = n ∧ exteriorRank F D = j)
    (hs : (n:ℝ) ≤ 2*c*Real.log N) (hz : C^2/B^2 ≤ ε)
    (hr : rankSum F (weightP (G := G) M c B (Real.log N) w wl) j ≤ N^t) :
    ∑ D ∈ S, supportF hm D (capFactor M w D) wl C ≤ Real.exp (2*(n:ℝ)/c)*N^(ε+t) := by
  apply le_trans (Finset.sum_le_sum fun D h => supportF_le_connected hm D (hd D h).1 M C w wl hw)
  apply support_sum_abswords F hc hb hn hC w wl hw n j S (fun D h => (hd D h).2.1) _ hs hz hr
  intro D h H e
  subst D
  exact (hd _ h).2.2

theorem exterior_rank_union (F : Finset (Sym2 V)) (H D : G.Subgraph)
    (hc : H.Connected) (dc : D.Connected) (dis : Disjoint H.edgeSet D.edgeSet)
    (meet : (H.verts ∩ D.verts).Nonempty) :
    exteriorRank F (H ⊔ D) = exteriorRank F H + (exteriorRank F D +
      (H.verts ∩ D.verts).ncard - 1) := by
  have bound (A : G.Subgraph) (ha : A.Connected) : A.verts.ncard ≤ A.edgeSet.ncard+1 := by
    simpa only [Nat.card_coe_set_eq, coe_edgeSet_ncard] using
      ha.coe.card_vert_le_card_edgeSet_add_one
  have u := bound H hc
  have v := bound D dc
  have p := (Set.ncard_pos (s := H.verts ∩ D.verts)).mpr meet
  have q := Set.ncard_union_add_ncard_inter H.verts D.verts
  unfold exteriorRank
  rw [Subgraph.edgeSet_sup, Subgraph.verts_sup, Set.union_inter_distrib_right,
    Set.ncard_union_eq dis, Set.ncard_union_eq (dis.mono Set.inter_subset_left Set.inter_subset_left)]
  omega

theorem exterior_penalty {m : ℕ} {c B L ε U : ℝ} (hc : 0 < c) (hb : 0 < B)
    (hl : 0 < L) (hu : 0 ≤ U) (big : 200*B*U + U^2 ≤ ε*B^2)
    (H J : StampedSubgraph G (Fin m)) (n : ℕ)
    (he : edgeCount J = edgeCount H + n) (hs : (edgeCount H:ℝ) ≤ 100*c*L)
    (hn : (n:ℝ) ≤ 2*c*L) (hv : stampVariation H ≤ 100*B)
    (hj : stampVariation J ≤ stampVariation H + U) :
    penaltyS c B L J - penaltyS c B L H ≤ 203*(n:ℝ)/c + ε*L := by
  unfold penaltyS
  rw [he, Nat.cast_add, add_sub_add_comm]
  apply add_le_add
  · rw [← sub_div, div_le_div_iff₀ (by positivity) hc]
    have h : 2*(edgeCount H:ℝ) + n ≤ 203*c*L := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)*c by positivity)]
  · rw [← sub_div, div_le_iff₀ (by positivity)]
    have h : stampVariation J ^ 2 - stampVariation H ^ 2 ≤ ε*B^2 := by
      nlinarith [pow_le_pow_left₀ (stampVariation_nonneg J) hj 2,
        mul_le_mul_of_nonneg_right hv hu]
    nlinarith only [mul_le_mul_of_nonneg_left h hl.le]

theorem exterior_join_cost {m : ℕ} {c B L ε C : ℝ} (hc : 0 < c) (hb : 0 < B)
    (hl : 0 < L) (R : ℕ)
    (big : 200*B*(C+68*(R+1:ℝ)) + (C+68*(R+1:ℝ))^2 ≤ ε*B^2)
    (H D J : StampedSubgraph G (Fin m))
    (h1 : H ≤ J) (h2 : D ≤ J)
    (dis : Disjoint (Section2.edgeFinset H) (Section2.edgeFinset D))
    (un : Section2.edgeFinset J = Section2.edgeFinset H ∪ Section2.edgeFinset D)
    (shared : (H.sub.verts ∩ D.sub.verts).ncard ≤ R+1)
    (hs : (edgeCount H:ℝ) ≤ 100*c*L) (hn : (edgeCount D:ℝ) ≤ 2*c*L)
    (hv : stampVariation H ≤ 100*B) (hd : stampVariation D ≤ C) :
    penaltyS c B L J - penaltyS c B L H ≤ 203*(edgeCount D:ℝ)/c + ε*L := by
  have card (A : StampedSubgraph G (Fin m)) : (Section2.edgeFinset A).card = edgeCount A := by
    rw [edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    rfl
  have inc : edgeCount J = edgeCount H + edgeCount D := by
    rw [← card, ← card, ← card, un, Finset.card_union_of_disjoint dis]
  have hC := (stampVariation_nonneg D).trans hd
  apply exterior_penalty hc hb hl (by positivity) big H J _ inc hs hn hv
  obtain ⟨_,_,_,_,_,_,h⟩ := lemma_2_8_join J H D (R+1) h1 h2 dis un
    (by simpa only [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] using shared)
  push_cast at h
  linarith [(abs_le.mp h).2]

end
end CoulombR3.Section3
