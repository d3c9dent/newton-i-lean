import NewtonI.Diagonal.CommonRange
import NewtonI.Diagonal.SplitFibre

open MeasureTheory Set SimpleGraph Filter
open scoped ENNReal Classical Topology
namespace NewtonI.Diagonal
noncomputable section
set_option maxHeartbeats 8000000
variable {V : Type} [Fintype V]

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open CoulombR3.Section3.Diagonal NewtonI.Words NewtonI.Outside

variable {r : Rules V} {J : Family V} {k : Kernel V} {R G : ℕ}
  {s T B Y L : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Sym2 V → ℝ → E →L[ℝ] E} {clock : ℝ → ℝ} {x v : E} {X W : ℝ → E}

/-- The diagonal impulse series restricted to the common permission set. -/
theorem impulse_series_common {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    (tr : Along r J P) (q : RangeData r R)
    (hg : r.g = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-30))
    (hG : G = r.g) (mk : ∀ e, Measurable (k e)) {X : ℝ → E}
    (hx : ∀ e ∈ J, ∀ t ∈ Icc 0 s, ‖X t‖ₑ ≤
      ⨆ d, bills J (atLimit r) k (ENNReal.ofReal B) (ENNReal.ofReal Y) d {e} t) :
    impulseWork J k s X ≤
      totalWords (· ∈ permittedCommon r J R G) (atLimit r) k
        (ENNReal.ofReal B) (ENNReal.ofReal Y) s := by
  let Z := fun e d t =>
    k e t * bills J (atLimit r) k (ENNReal.ofReal B) (ENNReal.ofReal Y) d {e} t
  have m (e d) : Measurable (Z e d) := (mk e).mul (bills_meas _ _ _ mk _ _ _ _)
  have mono (e) : Monotone (Z e) := fun _ _ le t => mul_le_mul_right
    (bills_mono J (atLimit r) k (ENNReal.ofReal B) (ENNReal.ofReal Y) {e} le t) _
  apply le_trans (b := ∫⁻ t in Icc (0 : ℝ) s, ∑ e ∈ J, ⨆ d, Z e d t)
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    apply Finset.sum_le_sum
    intro e he
    exact (mul_le_mul_right (hx e he t ht) _).trans_eq (ENNReal.mul_iSup _ _)
  rw [lintegral_finsetSum J (f := fun e t => ⨆ d, Z e d t)
    (fun e _ => Measurable.iSup (m e))]
  apply le_of_tendsto (f := fun d => ∑ e ∈ J, ∫⁻ t in Icc (0 : ℝ) s, Z e d t)
    (x := atTop) _ (Eventually.of_forall ?_)
  · apply tendsto_finsetSum
    intro e _
    rw [lintegral_iSup (m e) (mono e)]
    exact tendsto_atTop_iSup (fun a b ab => lintegral_mono (mono e ab))
  intro d
  rw [← lintegral_finsetSum J (f := fun e => Z e d) (fun e _ => m e d)]
  exact first_bills J (atLimit r) (· ∈ permittedCommon r J R G) k mk _ _ s
    (fun e he => seed_common tr q hg hG e he)
    (fun D hD live e he => grow_common tr q hg hG D hD live e he) d

lemma PhaseEquation.words_common {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    (p : PhaseEquation J s k M clock x v X W)
    (tr : Along r J P) (q : RangeData r R)
    (hg : r.g = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-30))
    (hG : G = r.g) (mk : ∀ e, Measurable (k e))
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (ht : s ≤ T)
    (hb : 1 + T ≤ B) (hy : 0 ≤ Y)
    (peak : ∀ t ∈ Icc 0 s, ‖X t‖ ≤ Y)
    (hl : 0 ≤ L) (rate : ∀ e ∈ J, ∀ u ∈ Icc 0 s, k e u ≤ ENNReal.ofReal L) :
    impulseWork J k s X ≤
      totalWords (· ∈ permittedCommon r J R G) (atLimit r) k
        (ENNReal.ofReal B) (ENNReal.ofReal Y) s := by
  apply impulse_series_common tr q hg hG mk
  intro e _ t h
  exact transfer_sup J (atLimit r) M (fun t u => clock t - clock u)
    (fun t => x + clock t • v) X k p.position p.gap p.norm
    (fun r hr => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((p.free hx hv ht r hr).trans hb))
    hy hl rate (fun r hr => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (peak r hr)) {e} t h

/-- Bag bound restricted to grades that both histories can afford. -/
def RestrictedBagBound (r : Rules V) (J : Family V) (R G : ℕ) (N c ε α : ℝ)
    (w : Sym2 V → ℝ) : Prop :=
  ∀ n ≤ r.n, ∀ j, j + G ≤ R →
    ∑ D ∈ bags r J n j, ∏ e ∈ D, w e ≤
      Real.exp (203 * (n : ℝ) / c) * N ^ rate r true ε α j

lemma rate_le_reference {rRef rOther : Rules V} {ε α : ℝ} {R j : ℕ}
    (hK : rRef.K = rOther.K) (hδ : rRef.δ = rOther.δ)
    (hle : exteriorRank rRef.F rRef.H ≤ exteriorRank rOther.F rOther.H)
    (hj : j ≤ R) (hαR : α * (R : ℝ) < 1) (ha : 0 < α) (he : 0 ≤ ε)
    (hk : 10 ≤ rRef.K) (hd : 0 < rRef.δ) (hu : rRef.δ < 1 / 10) :
    rate rOther true ε α j ≤ rate rRef true ε α j := by
  have anti : StrictAnti (rankThreshold rRef.K rRef.δ) :=
    rankThreshold_strictAnti hk hd hu
  have hstop_other :
      rankStop rRef true j → rankStop rOther true j := by
    intro hs
    unfold rankStop base at hs ⊢
    simp only [↓reduceIte] at hs ⊢
    have hmono : rankThreshold rOther.K rOther.δ
        (exteriorRank rOther.F rOther.H + j) ≤
        rankThreshold rRef.K rRef.δ (exteriorRank rRef.F rRef.H + j) := by
      rw [← hK, ← hδ]
      exact anti.antitone (Nat.add_le_add_right hle _)
    exact hmono.trans hs
  unfold rate
  simp only [↓reduceIte]
  by_cases href : rankStop rRef true j
  · have hother := hstop_other href
    simp [href, hother]
  · by_cases hother : rankStop rOther true j
    · simp [href, hother]
      have hαj : α * (j : ℝ) ≤ α * (R : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.2 hj) ha.le
      linarith
    · simp [href, hother]

lemma restricted_of_bagBound {N c ε α : ℝ} {w : Sym2 V → ℝ}
    (hG : exteriorRank r.F r.H < G)
    (bag : BagBound r J R N c ε α w) :
    RestrictedBagBound r J R G N c ε α w := by
  intro n hn j hj
  have : j ≤ R - exteriorRank r.F r.H := by omega
  exact bag n hn j this

def channelCommon (r : Rules V) (J : Family V) (R G n j : ℕ) :=
  (permittedCommon r J R G).filter fun D => band r D = (n, j)

lemma channelCommon_empty {n j : ℕ} (hj : ¬ j + G ≤ R) :
    channelCommon r J R G n j = ∅ := by
  ext D
  simp only [channelCommon, Finset.mem_filter, Finset.notMem_empty, iff_false]
  intro h
  have hg : grade r D + G ≤ R := (Finset.mem_filter.1 h.1).2
  have : grade r D = j := congrArg Prod.snd h.2
  exact hj (by simpa [this] using hg)

lemma channelCommon_subset_channel {n j : ℕ} :
    channelCommon r J R G n j ⊆ channel r J R n j := by
  intro D hD
  obtain ⟨hmem, hband⟩ := Finset.mem_filter.1 hD
  exact Finset.mem_filter.2 ⟨permittedCommon_subset hmem, hband⟩

lemma channelCommon_eq_channel {n j : ℕ} (hj : j + G ≤ R) :
    channelCommon r J R G n j = channel r J R n j := by
  apply Finset.Subset.antisymm channelCommon_subset_channel
  intro D hD
  obtain ⟨hmem, hband⟩ := Finset.mem_filter.1 hD
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hmem, ?_⟩, hband⟩
  have : grade r D = j := congrArg Prod.snd hband
  simpa [this] using hj

variable {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
variable {Cext A c L U N ε α : ℝ} {w : Sym2 V → ℝ} {Rnk : ℕ}

theorem one_band_split_common (tr : Along r J P)
    (hk : ∀ e, Measurable (k e)) (C : Centers (Sym2 V))
    (hw : ∀ e, 0 ≤ w e) (bag : RestrictedBagBound r J Rnk G N c ε α w)
    (fact : Factorials r.n Rnk A c T Cext L N ε)
    (hC : 0 ≤ Cext) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y)
    (n : ℕ) (le : n ≤ r.n) (j : ℕ)
    (finite : ∀ e ∈ J, moment k C s e ≠ ⊤)
    (hext : ∀ e ∈ J, e ∉ edges r.H →
      surcharge k C s 1 ∅ e ≤ ENNReal.ofReal (Real.exp (4 * Cext)))
    (hmass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal ((2 * (L * A * Real.log N)) * w e))
    (hjoint : ∀ e ∈ J, e ∈ edges r.H →
      surcharge k C s 1 ∅ e * (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal U) :
    ∑ D ∈ channelCommon r J Rnk G n j, fibreWeight D k s *
      price (atLimit r) (ENNReal.ofReal B) (ENNReal.ofReal Y) D ≤
        ENNReal.ofReal (2 * front Cext U T Rnk * tranche B Y N ε) := by
  by_cases hjG : j + G ≤ Rnk
  · rw [channelCommon_eq_channel hjG]
    have np : 0 < N := by linarith
    have lp := Real.log_pos hn
    let W := 2 * (L * A * Real.log N)
    have wp : 0 ≤ W := by unfold W; positivity
    have g0 : 0 ≤ chargeFactor Cext W U T Rnk n :=
      mul_nonneg (mul_nonneg (front_nn _ _ _ hu)
        (pow_nonneg (by unfold perEdge; positivity) _))
        (walkLn_nonneg _ _ (hs.trans ht))
    have nn : 0 ≤ ∑ D ∈ bags r J n j, ∏ e ∈ D, w e :=
      Finset.sum_nonneg fun D _ => Finset.prod_nonneg fun e _ => hw e
    let z := if limitHit r true n j then Y else B
    have z0 : 0 ≤ z := by unfold z; split <;> assumption
    have eq : (if limitHit r true n j then ENNReal.ofReal Y else ENNReal.ofReal B) =
        ENNReal.ofReal z := by unfold z; split <;> rfl
    apply (channel_cost_split (L := W) tr hk C hC wp hu hw hs ht Rnk n j _ _
      finite hext hmass hjoint).trans
    rw [eq, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg g0 nn))]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (bag n le j hjG) g0) (by norm_num : (0 : ℝ) ≤ 2)) z0)
    calc
      _ = 2 * front Cext U T Rnk *
          ((perEdge Cext W ^ n * Real.exp (203 * (n : ℝ) / c) * walkLn Rnk n T) *
            N ^ rate r true ε α j * z) := by unfold chargeFactor; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by
          have := front_nn Cext T Rnk hu
          positivity)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fact n le)
          (Real.rpow_nonneg np.le _)) z0).trans (branch_charge r hb hy hn he he1 ha n j)
  · rw [channelCommon_empty hjG, Finset.sum_empty]
    exact bot_le

theorem series_cost_split_common (tr : Along r J P)
    (hk : ∀ e, Measurable (k e)) (C : Centers (Sym2 V))
    (hw : ∀ e, 0 ≤ w e) (bag : RestrictedBagBound r J Rnk G N c ε α w)
    (fact : Factorials r.n Rnk A c T Cext L N ε)
    (hC : 0 ≤ Cext) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y)
    (finite : ∀ e ∈ J, moment k C s e ≠ ⊤)
    (hext : ∀ e ∈ J, e ∉ edges r.H →
      surcharge k C s 1 ∅ e ≤ ENNReal.ofReal (Real.exp (4 * Cext)))
    (hmass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal ((2 * (L * A * Real.log N)) * w e))
    (hjoint : ∀ e ∈ J, e ∈ edges r.H →
      surcharge k C s 1 ∅ e * (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal U) :
    totalWords (· ∈ permittedCommon r J Rnk G) (atLimit r) (twice k)
      (ENNReal.ofReal B) (ENNReal.ofReal Y) s ≤
        ENNReal.ofReal (overhead r.n Rnk Cext U T * tranche B Y N ε) := by
  have hsub : permittedCommon r J Rnk G ⊆ permitted r J Rnk := permittedCommon_subset
  have hmaps : ∀ D ∈ permittedCommon r J Rnk G, band r D ∈ bands r Rnk :=
    fun D hD => tr.band_mem (hsub hD)
  apply (by_support (permittedCommon r J Rnk G) (atLimit r) k
    (ENNReal.ofReal B) (ENNReal.ofReal Y) s).trans
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  let M := 2 * front Cext U T Rnk * tranche B Y N ε
  apply le_trans (b := ∑ _i ∈ bands r Rnk, ENNReal.ofReal M)
  · apply Finset.sum_le_sum
    rintro ⟨n, j⟩ m
    obtain ⟨x, y⟩ := Finset.mem_product.mp m
    exact one_band_split_common tr hk C hw bag fact hC hl hA hu hs ht hn he he1 ha hb hy n
      (Nat.le_of_lt_succ (Finset.mem_range.mp x)) j
      finite hext hmass hjoint
  have np : 0 < N := by linarith
  have nn : 0 ≤ M := by unfold M tranche; positivity [front_nn Cext T Rnk hu]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => nn)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const, nsmul_eq_mul, bands, Finset.card_product, Finset.card_range,
    Finset.card_range]
  have count : (((r.n + 1) * (Rnk - exteriorRank r.F r.H + 1) : ℕ) : ℝ) ≤
      ((r.n : ℝ) + 1) * ((Rnk : ℝ) + 1) := by
    push_cast
    gcongr
    exact Nat.sub_le _ _
  exact (mul_le_mul_of_nonneg_right count nn).trans_eq (by unfold M overhead; ring)

theorem elapsed_bound_split_common
    {ν : ℝ}
    (tr : Along r J P) (q : RangeData r Rnk)
    (hg : r.g = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-30))
    (hG : G = r.g)
    (hk : ∀ e, Measurable (k e)) (C : Centers (Sym2 V))
    (hw : ∀ e, 0 ≤ w e) (bag : RestrictedBagBound r J Rnk G N c ε α w)
    (fact : Factorials r.n Rnk A c T Cext L N ε)
    (hC : 0 ≤ Cext) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (ht : s ≤ T) (hn : 2 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ N ^ ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T) ^ 2 * (1 + overhead r.n Rnk Cext U T) ≤ N ^ ε)
    (finite : ∀ e ∈ J, moment k C s e ≠ ⊤)
    (hext : ∀ e ∈ J, e ∉ edges r.H →
      surcharge k C s 1 ∅ e ≤ ENNReal.ofReal (Real.exp (4 * Cext)))
    (hmass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤
        ENNReal.ofReal ((2 * (L * A * Real.log N)) * w e))
    (hjoint : ∀ e ∈ J, e ∈ edges r.H →
      surcharge k C s 1 ∅ e * (∫⁻ t in Icc 0 s, k e t) ≤
        ENNReal.ofReal (U * N ^ (3 * ν)))
    (p : PhaseEquation J s (twice k) M clock x v X W)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (bounded : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e ∈ J, ∀ u ∈ Icc 0 s,
      twice k e u ≤ ENNReal.ofReal L') :
    ∀ t ∈ Icc 0 s, 2 * (‖X t‖ + ‖W t‖) ≤ N ^ (6 * ε + 3 * ν) := by
  have np : 1 < N := by linarith
  let F := N ^ (3 * ν)
  have f1 : 1 ≤ F := Real.one_le_rpow np.le (by positivity)
  have up : 0 ≤ U * F := mul_nonneg hu (zero_le_one.trans f1)
  have tn := p.pos.trans ht
  let Bnd := freeCost T
  have bb : 1 + T ≤ Bnd := by unfold Bnd freeCost; linarith
  have bp : 1 ≤ Bnd := by linarith
  have b0 := zero_le_one.trans bp
  let y := fun t => 2 * (‖X t‖ + ‖W t‖)
  have cy : ContinuousOn y (Icc 0 s) := continuousOn_const.mul (p.xc.norm.add p.wc.norm)
  obtain ⟨z, hz, top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.pos) cy
  have yp : 0 ≤ y z := by unfold y; positivity
  have peak (t) (h : t ∈ Icc 0 s) : ‖X t‖ ≤ y z := by
    exact le_trans (show ‖X t‖ ≤ y t by
      unfold y; linarith [norm_nonneg (X t), norm_nonneg (W t)]) (top h)
  have mk (e) : Measurable (twice k e) := measurable_const.mul (hk _)
  obtain ⟨L', lp, rate⟩ := bounded
  have h := (PhaseEquation.words_common p tr q hg hG mk hx hv ht bb yp peak lp rate).trans
    (series_cost_split_common (U := U * F) tr hk C hw bag fact hC hl hA up p.pos ht
      np he he1 ha b0 yp finite hext hmass hjoint)
  have tr0 : 0 ≤ tranche Bnd (y z) N ε := by unfold tranche; positivity
  have nn := mul_nonneg (overhead_nn r.n Rnk Cext T up) tr0
  have bill := p.phase_le hx hv ht nn h z hz
  intro t ht'
  apply le_trans (show y t ≤ y z from top ht')
  apply absorb_joint hn hnε hν1 yp
  apply bill.trans
  apply le_trans _ (absorb_size bp f1 (overhead_nn r.n Rnk Cext T hu) yp np he he1 count)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (overhead_scale _ _ Cext T hu f1) tr0) b0)

theorem one_band_common (tr : Along r J P)
    (env : Envelope r J k s Cext (2 * (L * A * Real.log N)) U w)
    (hw : ∀ e, 0 ≤ w e) (bag : RestrictedBagBound r J Rnk G N c ε α w)
    (fact : Factorials r.n Rnk A c T Cext L N ε)
    (hc : 0 ≤ Cext) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y)
    (n : ℕ) (le : n ≤ r.n) (j : ℕ) :
    ∑ D ∈ channelCommon r J Rnk G n j, fibreWeight D k s *
      price (atLimit r) (ENNReal.ofReal B) (ENNReal.ofReal Y) D ≤
        ENNReal.ofReal (2 * front Cext U T Rnk * tranche B Y N ε) := by
  by_cases hjG : j + G ≤ Rnk
  · rw [channelCommon_eq_channel hjG]
    have np : 0 < N := by linarith
    have lp := Real.log_pos hn
    let W := 2 * (L * A * Real.log N)
    have wp : 0 ≤ W := by unfold W; positivity
    have g0 : 0 ≤ chargeFactor Cext W U T Rnk n :=
      mul_nonneg (mul_nonneg (front_nn _ _ _ hu)
        (pow_nonneg (by unfold perEdge; positivity) _))
        (walkLn_nonneg _ _ (hs.trans ht))
    have nn : 0 ≤ ∑ D ∈ bags r J n j, ∏ e ∈ D, w e :=
      Finset.sum_nonneg fun D _ => Finset.prod_nonneg fun e _ => hw e
    let z := if limitHit r true n j then Y else B
    have z0 : 0 ≤ z := by unfold z; split <;> assumption
    have eq : (if limitHit r true n j then ENNReal.ofReal Y else ENNReal.ofReal B) =
        ENNReal.ofReal z := by unfold z; split <;> rfl
    apply (channel_cost tr env hc wp hu hw hs ht Rnk n j _ _).trans
    rw [eq, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg g0 nn))]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (bag n le j hjG) g0) (by norm_num : (0 : ℝ) ≤ 2)) z0)
    calc
      _ = 2 * front Cext U T Rnk *
          ((perEdge Cext W ^ n * Real.exp (203 * (n : ℝ) / c) * walkLn Rnk n T) *
            N ^ rate r true ε α j * z) := by unfold chargeFactor; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by
          have := front_nn Cext T Rnk hu
          positivity)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fact n le)
          (Real.rpow_nonneg np.le _)) z0).trans (branch_charge r hb hy hn he he1 ha n j)
  · rw [channelCommon_empty hjG, Finset.sum_empty]
    exact bot_le

theorem series_cost_common (tr : Along r J P)
    (env : Envelope r J k s Cext (2 * (L * A * Real.log N)) U w)
    (hw : ∀ e, 0 ≤ w e) (bag : RestrictedBagBound r J Rnk G N c ε α w)
    (fact : Factorials r.n Rnk A c T Cext L N ε)
    (hc : 0 ≤ Cext) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y) :
    totalWords (· ∈ permittedCommon r J Rnk G) (atLimit r) (twice k)
      (ENNReal.ofReal B) (ENNReal.ofReal Y) s ≤
        ENNReal.ofReal (overhead r.n Rnk Cext U T * tranche B Y N ε) := by
  have hmaps : ∀ D ∈ permittedCommon r J Rnk G, band r D ∈ bands r Rnk :=
    fun D hD => tr.band_mem (permittedCommon_subset hD)
  apply (by_support (permittedCommon r J Rnk G) (atLimit r) k
    (ENNReal.ofReal B) (ENNReal.ofReal Y) s).trans
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  let M := 2 * front Cext U T Rnk * tranche B Y N ε
  apply le_trans (b := ∑ _i ∈ bands r Rnk, ENNReal.ofReal M)
  · apply Finset.sum_le_sum
    rintro ⟨n, j⟩ m
    obtain ⟨x, y⟩ := Finset.mem_product.mp m
    exact one_band_common tr env hw bag fact hc hl hA hu hs ht hn he he1 ha hb hy n
      (Nat.le_of_lt_succ (Finset.mem_range.mp x)) j
  have np : 0 < N := by linarith
  have nn : 0 ≤ M := by unfold M tranche; positivity [front_nn Cext T Rnk hu]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => nn)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const, nsmul_eq_mul, bands, Finset.card_product, Finset.card_range,
    Finset.card_range]
  have count : (((r.n + 1) * (Rnk - exteriorRank r.F r.H + 1) : ℕ) : ℝ) ≤
      ((r.n : ℝ) + 1) * ((Rnk : ℝ) + 1) := by
    push_cast
    gcongr
    exact Nat.sub_le _ _
  exact (mul_le_mul_of_nonneg_right count nn).trans_eq (by unfold M overhead; ring)

theorem elapsed_bound_common {ν : ℝ}
    (tr : Along r J P) (q : RangeData r Rnk)
    (hg : r.g = firstRank (K := r.K) (by have := q.hk; omega) r.δ (-30))
    (hG : G = r.g)
    (env : Envelope r J k s Cext (2 * (L * A * Real.log N)) (U * N ^ (3 * ν)) w)
    (hw : ∀ e, 0 ≤ w e) (bag : RestrictedBagBound r J Rnk G N c ε α w)
    (fact : Factorials r.n Rnk A c T Cext L N ε)
    (hc : 0 ≤ Cext) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (ht : s ≤ T) (hn : 2 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ N ^ ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T) ^ 2 * (1 + overhead r.n Rnk Cext U T) ≤ N ^ ε)
    (p : PhaseEquation J s (twice k) M clock x v X W)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (bounded : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e ∈ J, ∀ u ∈ Icc 0 s,
      twice k e u ≤ ENNReal.ofReal L') :
    ∀ t ∈ Icc 0 s, 2 * (‖X t‖ + ‖W t‖) ≤ N ^ (6 * ε + 3 * ν) := by
  have np : 1 < N := by linarith
  let F := N ^ (3 * ν)
  have f1 : 1 ≤ F := Real.one_le_rpow np.le (by positivity)
  have up : 0 ≤ U * F := mul_nonneg hu (zero_le_one.trans f1)
  have tn := p.pos.trans ht
  let Bnd := freeCost T
  have bb : 1 + T ≤ Bnd := by unfold Bnd freeCost; linarith
  have bp : 1 ≤ Bnd := by linarith
  have b0 := zero_le_one.trans bp
  let y := fun t => 2 * (‖X t‖ + ‖W t‖)
  have cy : ContinuousOn y (Icc 0 s) := continuousOn_const.mul (p.xc.norm.add p.wc.norm)
  obtain ⟨z, hz, top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.pos) cy
  have yp : 0 ≤ y z := by unfold y; positivity
  have peak (t) (h : t ∈ Icc 0 s) : ‖X t‖ ≤ y z := by
    exact le_trans (show ‖X t‖ ≤ y t by
      unfold y; linarith [norm_nonneg (X t), norm_nonneg (W t)]) (top h)
  have mk (e) : Measurable (twice k e) := measurable_const.mul (env.1 _)
  obtain ⟨L', lp, rate⟩ := bounded
  have h := (PhaseEquation.words_common p tr q hg hG mk hx hv ht bb yp peak lp rate).trans
    (series_cost_common tr env hw bag fact hc hl hA up p.pos ht np he he1 ha b0 yp)
  have tr0 : 0 ≤ tranche Bnd (y z) N ε := by unfold tranche; positivity
  have nn := mul_nonneg (overhead_nn r.n Rnk Cext T up) tr0
  have bill := p.phase_le hx hv ht nn h z hz
  intro t ht'
  apply le_trans (show y t ≤ y z from top ht')
  apply absorb_joint hn hnε hν1 yp
  apply bill.trans
  apply le_trans _ (absorb_size bp f1 (overhead_nn r.n Rnk Cext T hu) yp np he he1 count)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (overhead_scale _ _ Cext T hu f1) tr0) b0)

end
end NewtonI.Diagonal
