import NewtonI.Diagonal.TwoCenter
import NewtonI.Words.Paid
import CoulombR3.Section3.DiagonalFibre
import CoulombR3.Section3.DiagonalRepetition
import CoulombR3.Section3.DiagonalImpulse
import CoulombR3.Section3.DiagonalRates
import CoulombR3.Section3.DiagonalChannels

open MeasureTheory Set SimpleGraph
open scoped ENNReal Classical
namespace NewtonI.Diagonal
noncomputable section
set_option maxHeartbeats 4000000
variable {V : Type} [Fintype V]

open CoulombR3.Section3 CoulombR3.Section3.Diagonal NewtonI.Words

/-- Two-centre fixed-support bound at `z = 1`. The exponential and `U²`
charges are absorbed into the surcharge of each distinct edge. -/
theorem fixed_support_two_center (D : Finset (Sym2 V)) (Rnk : ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (C : Centers (Sym2 V)) {s T : ℝ} (hs : 0 ≤ s) (ht : s ≤ T)
    (finite : ∀ e ∈ D, moment k C s e ≠ ⊤) :
    fibreWeight D k s ≤
      2 * (2 : ℝ≥0∞)^D.card *
        (∏ e ∈ D, surcharge k C s 1 ∅ e) *
        ((∏ e : D, ∫⁻ u in Icc 0 s, k e.val u) *
          ENNReal.ofReal ((max 1 T)^Rnk * walkLn Rnk D.card T)) := by
  have hsum := summation D (∅ : Set (Sym2 V)) 0 (fun _ => True) (fun _ => True)
    (fun _ _ => by simp) k hk C s 1 (by simp) (by simp) finite
    (fun _ => True) (by simp) (by intros; trivial)
  simp only [Set.mem_empty_iff_false, ite_false, one_mul, mul_one, pow_zero, and_true] at hsum
  have hrep := repetition_bound D k hk s
  refine (hrep.trans hsum).trans ?_
  have hcharge := shift_charge D k C s 1 ∅ {t : D → ℝ | ∀ e, t e ∈ Icc 0 s}
  simp only [Set.mem_empty_iff_false, ite_false, one_mul] at hcharge
  rw [mul_assoc]
  conv_lhs => arg 2; rw [hcharge]
  let f := fun e : D => (Icc 0 s).indicator (charged k C s 1 ∅ e.val)
  have hf (e : D) : Measurable (f e) :=
    (measurable_charged hk C s 1 ∅ e.val).indicator measurableSet_Icc
  have hp : (∏ e : D, ∫⁻ u in Icc 0 s, charged k C s 1 ∅ e.val u) =
      ∫⁻ t : D → ℝ, ∏ e : D, f e (t e) := by
    rw [lintegral_pi_prod f hf]
    exact Finset.prod_congr rfl fun e _ => (lintegral_indicator measurableSet_Icc _).symm
  have hmass :
      (∏ e : D, ∫⁻ u in Icc 0 s, charged k C s 1 ∅ e.val u) =
        (∏ e ∈ D, surcharge k C s 1 ∅ e) *
          ∏ e : D, ∫⁻ u in Icc 0 s, k e.val u := by
    have hsurch (e : D) :
        (∫⁻ u in Icc 0 s, charged k C s 1 ∅ e.val u) =
          surcharge k C s 1 ∅ e.val * ∫⁻ u in Icc 0 s, k e.val u := by
      unfold charged
      rw [lintegral_const_mul _ (hk _)]
    simp_rw [hsurch]
    rw [Finset.prod_mul_distrib, ← Finset.prod_coe_sort D]
  have mset : MeasurableSet {t : D → ℝ | ∀ e, t e ∈ Icc 0 s} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun e => (measurable_pi_apply e) measurableSet_Icc
  have hgap :
      (∫⁻ t in {t : D → ℝ | ∀ e, t e ∈ Icc 0 s},
          (∏ e : D, charged k C s 1 ∅ e.val (t e)) *
            ENNReal.ofReal (sortedKeptGapProd D t)) ≤
        (∏ e : D, ∫⁻ u in Icc 0 s, charged k C s 1 ∅ e.val u) *
          ENNReal.ofReal ((max 1 T)^Rnk * walkLn Rnk D.card T) := by
    rw [hp, ← lintegral_mul_const' _
      (fun t : D → ℝ => ∏ e : D, f e (t e)) ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' mset ?_) (lintegral_mono' Measure.restrict_le_self le_rfl)
    intro t htm
    have ht' : ∀ e, t e ∈ Icc 0 s := htm
    simp only [f, indicator_of_mem (ht' _)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (elapsed_gaps D t Rnk hs ht ht'))
  refine (mul_le_mul' le_rfl hgap).trans ?_
  rw [hmass]
  simp [mul_comm, mul_left_comm, mul_assoc, max_comm]

open CoulombR3.Section3.Exterior

/-- Split raw envelope: the two-centre surcharge product replaces the
uniform `exp(4C)` charge of `envelope_raw`. -/
lemma envelope_raw_split (D : Finset (Sym2 V)) (Rnk : ℕ)
    (k : Kernel V) (hk : ∀ e, Measurable (k e))
    (C : Centers (Sym2 V)) {s T : ℝ} (hs : 0 ≤ s) (ht : s ≤ T)
    (finite : ∀ e ∈ D, moment k C s e ≠ ⊤) :
    fibreWeight D k s ≤
      2 * (2 : ℝ≥0∞)^D.card *
        (∏ e ∈ D, surcharge k C s 1 ∅ e) *
        ((∏ e : D, ∫⁻ u in Icc 0 s, k e.val u) *
          ENNReal.ofReal ((max 1 T)^Rnk * walkLn Rnk D.card T)) :=
  fixed_support_two_center D Rnk k hk C hs ht finite

/-- Split fibre cost: exterior edges pay a fixed surcharge, and the unique
internal edge pays `U` once. -/
theorem fibre_cost_split {r : Rules V} {J D : Family V} {a b : V}
    {P : (⊤ : SimpleGraph V).Walk a b}
    (tr : Along r J P) (sub : D ⊆ J)
    (k : Kernel V) (hk : ∀ e, Measurable (k e))
    (C : Centers (Sym2 V)) {s T Cext L U : ℝ} {w : Sym2 V → ℝ}
    (hC : 0 ≤ Cext) (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e)
    (hs : 0 ≤ s) (ht : s ≤ T) (Rnk : ℕ)
    (finite : ∀ e ∈ D, moment k C s e ≠ ⊤)
    (hext : ∀ e ∈ D, e ∉ edges r.H →
      surcharge k C s 1 ∅ e ≤ ENNReal.ofReal (Real.exp (4 * Cext)))
    (hmass : ∀ e ∈ D, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (L * w e))
    (hjoint : ∀ e ∈ D, e ∈ edges r.H →
      surcharge k C s 1 ∅ e * (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal U) :
    fibreWeight D k s ≤ ENNReal.ofReal
      (front Cext U T Rnk * perEdge Cext L ^ (outer r D).card *
        walkLn Rnk (outer r D).card T * ∏ e ∈ outer r D, w e) := by
  have hfinD : ∀ e ∈ D, moment k C s e ≠ ⊤ := finite
  have hraw := envelope_raw_split D (Rnk + (D ∩ edges r.H).card) k hk C hs ht hfinD
  have hi := (Finset.card_le_card (Finset.inter_subset_inter sub
    (Finset.Subset.refl (edges r.H)))).trans tr.oneInternal
  have eq : D.card = (outer r D).card + (D ∩ edges r.H).card :=
    (Finset.card_sdiff_add_card_inter D (edges r.H)).symm
  -- Bound the product of charged masses by the split coin.
  have hprod :
      (∏ e ∈ D, surcharge k C s 1 ∅ e) *
        (∏ e : D, ∫⁻ u in Icc 0 s, k e.val u) ≤
      ENNReal.ofReal
        ((Real.exp (4 * Cext))^D.card *
          (U^(D ∩ edges r.H).card *
            (L^(outer r D).card * ∏ e ∈ outer r D, w e))) := by
    -- Use a coarser but sufficient bound: each exterior factor is
    -- exp(4 Cext) * L * w, and each internal factor is U.
    have hpt (e : D) :
        surcharge k C s 1 ∅ e.val * (∫⁻ u in Icc 0 s, k e.val u) ≤
          if e.val ∈ edges r.H then ENNReal.ofReal U
          else ENNReal.ofReal (Real.exp (4 * Cext) * (L * w e.val)) := by
      split_ifs with hin
      · exact hjoint e.val e.2 hin
      · have hs := hext e.val e.2 hin
        have hm := hmass e.val e.2 hin
        have := mul_le_mul' hs hm
        refine this.trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hmul :
        (∏ e ∈ D, surcharge k C s 1 ∅ e) *
          (∏ e : D, ∫⁻ u in Icc 0 s, k e.val u) =
        ∏ e : D, surcharge k C s 1 ∅ e.val * (∫⁻ u in Icc 0 s, k e.val u) := by
      rw [← Finset.prod_coe_sort D, ← Finset.prod_mul_distrib]
    rw [hmul]
    refine (Finset.prod_le_prod (fun e _ => hpt e)).trans ?_
    have hnn (e : Sym2 V) :
        0 ≤ if e ∈ edges r.H then U else Real.exp (4 * Cext) * (L * w e) := by
      split_ifs
      · exact hu
      · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hl (hw e))
    have hite (e : D) :
        (if e.val ∈ edges r.H then ENNReal.ofReal U
          else ENNReal.ofReal (Real.exp (4 * Cext) * (L * w e.val))) =
        ENNReal.ofReal (if e.val ∈ edges r.H then U
          else Real.exp (4 * Cext) * (L * w e.val)) := by
      split_ifs <;> rfl
    simp_rw [hite]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => hnn e.val)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Compare with exp^card * coin product after absorbing exp into every edge,
    -- then use oneInternal to keep U outside the n-th power via price_algebra later.
    have hsplit :
        (∏ e ∈ D, if e ∈ edges r.H then U else Real.exp (4 * Cext) * (L * w e)) ≤
          (Real.exp (4 * Cext))^D.card *
            (U^(D ∩ edges r.H).card *
              (L^(outer r D).card * ∏ e ∈ outer r D, w e)) := by
      have hLexp : ∀ e ∈ D,
          (if e ∈ edges r.H then U else Real.exp (4 * Cext) * (L * w e)) ≤
            Real.exp (4 * Cext) * (if e ∈ edges r.H then U else L * w e) := by
        intro e _
        split_ifs
        · exact le_mul_of_one_le_left hu (Real.one_le_exp (by linarith))
        · exact le_rfl
      refine (Finset.prod_le_prod₀ (fun e _ => hnn e) hLexp).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
      -- The remaining product is the Coulomb coin with L replaced by L, U by U.
      have := coin_prod r D w L U
      -- coin = if internal then U else L*w
      have hcoin : (∏ e ∈ D, if e ∈ edges r.H then U else L * w e) =
          U^(D ∩ edges r.H).card * (L^(outer r D).card * ∏ e ∈ outer r D, w e) := by
        simpa [coin] using this
      exact le_of_eq hcoin
    have hcoe :
        (∏ i : D, if (i : Sym2 V) ∈ edges r.H then U
            else Real.exp (4 * Cext) * (L * w i)) =
          ∏ e ∈ D, if e ∈ edges r.H then U
            else Real.exp (4 * Cext) * (L * w e) :=
      Finset.prod_coe_sort D (fun e => if e ∈ edges r.H then U
        else Real.exp (4 * Cext) * (L * w e))
    rwa [hcoe]
  refine hraw.trans ?_
  let gaps := ENNReal.ofReal ((max 1 T)^(Rnk+(D ∩ edges r.H).card) *
    walkLn (Rnk+(D ∩ edges r.H).card) D.card T)
  have hassoc :
      (2 * (2:ℝ≥0∞)^D.card * ∏ e ∈ D, surcharge k C s 1 ∅ e) *
        ((∏ e : D, ∫⁻ u in Icc 0 s, k e.val u) * gaps) =
      (2 * (2:ℝ≥0∞)^D.card) *
        (((∏ e ∈ D, surcharge k C s 1 ∅ e) *
          ∏ e : D, ∫⁻ u in Icc 0 s, k e.val u) * gaps) := by
    ac_rfl
  rw [hassoc]
  refine (mul_le_mul' le_rfl (mul_le_mul' hprod le_rfl)).trans ?_
  have hnnc : 0 ≤ (Real.exp (4 * Cext))^D.card *
      (U^(D ∩ edges r.H).card * (L^(outer r D).card * ∏ e ∈ outer r D, w e)) := by
    have : 0 ≤ ∏ e ∈ outer r D, w e := Finset.prod_nonneg fun e _ => hw e
    positivity
  have hmul :
      (2 * (2:ℝ≥0∞)^D.card) *
        (ENNReal.ofReal ((Real.exp (4 * Cext))^D.card *
          (U^(D ∩ edges r.H).card * (L^(outer r D).card * ∏ e ∈ outer r D, w e))) *
          gaps) =
      ENNReal.ofReal
        (2 * 2^D.card * (Real.exp (4 * Cext))^D.card *
          ((U^(D ∩ edges r.H).card * (L^(outer r D).card * ∏ e ∈ outer r D, w e)) *
            ((max 1 T)^(Rnk+(D ∩ edges r.H).card) *
              walkLn (Rnk+(D ∩ edges r.H).card) D.card T))) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by simp
    have h2p : (2 : ℝ≥0∞) ^ D.card = ENNReal.ofReal ((2 : ℝ) ^ D.card) := by
      rw [h2]
      exact (ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2) _).symm
    rw [h2p, h2]
    simp only [gaps]
    have hnn2 : 0 ≤ (2 : ℝ) := by norm_num
    have hnn2p : 0 ≤ (2 : ℝ) ^ D.card := pow_nonneg hnn2 _
    have hnne : 0 ≤ (Real.exp (4 * Cext)) ^ D.card *
        (U ^ (D ∩ edges r.H).card * (L ^ (outer r D).card * ∏ e ∈ outer r D, w e)) := hnnc
    have hnng : 0 ≤ (max 1 T) ^ (Rnk + (D ∩ edges r.H).card) *
        walkLn (Rnk + (D ∩ edges r.H).card) D.card T := by
      have := walkLn_nonneg (Rnk + (D ∩ edges r.H).card) D.card (hs.trans ht)
      positivity
    rw [← ENNReal.ofReal_mul hnne]
    rw [show ENNReal.ofReal 2 * ENNReal.ofReal ((2 : ℝ) ^ D.card) *
        ENNReal.ofReal
          ((Real.exp (4 * Cext)) ^ D.card *
              (U ^ (D ∩ edges r.H).card *
                (L ^ (outer r D).card * ∏ e ∈ outer r D, w e)) *
            ((max 1 T) ^ (Rnk + (D ∩ edges r.H).card) *
              walkLn (Rnk + (D ∩ edges r.H).card) D.card T)) =
        ENNReal.ofReal 2 *
          (ENNReal.ofReal ((2 : ℝ) ^ D.card) *
            ENNReal.ofReal
              ((Real.exp (4 * Cext)) ^ D.card *
                  (U ^ (D ∩ edges r.H).card *
                    (L ^ (outer r D).card * ∏ e ∈ outer r D, w e)) *
                ((max 1 T) ^ (Rnk + (D ∩ edges r.H).card) *
                  walkLn (Rnk + (D ∩ edges r.H).card) D.card T))) by
      ac_rfl]
    rw [← ENNReal.ofReal_mul hnn2p, ← ENNReal.ofReal_mul hnn2]
    congr 1
    ring
  rw [hmul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [eq]
  exact price_algebra (hs.trans ht) hl hu (Finset.prod_nonneg fun e _ => hw e) hi

variable {r : Rules V} {J : Family V} {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
  {k : Kernel V} {s T Cext A c L U N ε α B Y : ℝ} {w : Sym2 V → ℝ} {Rnk : ℕ}

lemma channel_cost_split (tr : Along r J P)
    (hk : ∀ e, Measurable (k e)) (C : Centers (Sym2 V))
    (hC : 0 ≤ Cext) (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e)
    (hs : 0 ≤ s) (ht : s ≤ T) (R n j : ℕ) (Bnd Yb : ℝ≥0∞)
    (finite : ∀ e ∈ J, moment k C s e ≠ ⊤)
    (hext : ∀ e ∈ J, e ∉ edges r.H →
      surcharge k C s 1 ∅ e ≤ ENNReal.ofReal (Real.exp (4 * Cext)))
    (hmass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (L * w e))
    (hjoint : ∀ e ∈ J, e ∈ edges r.H →
      surcharge k C s 1 ∅ e * (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal U) :
    ∑ D ∈ channel r J R n j, fibreWeight D k s * price (atLimit r) Bnd Yb D ≤
      2 * ENNReal.ofReal (chargeFactor Cext L U T R n *
        (∑ D ∈ bags r J n j, ∏ e ∈ D, w e)) *
        (if limitHit r true n j then Yb else Bnd) := by
  have nn : 0 ≤ chargeFactor Cext L U T R n :=
    mul_nonneg (mul_nonneg (front_nn _ _ _ hu) (pow_nonneg (by unfold perEdge; positivity) _))
      (walkLn_nonneg _ _ (hs.trans ht))
  let f := fun D : Family V => ENNReal.ofReal (chargeFactor Cext L U T R n * ∏ e ∈ D, w e)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun D _ => mul_nonneg nn
    (Finset.prod_nonneg fun e _ => hw e))]
  apply le_trans _ (mul_le_mul' (tr.channel_sum R n j f) le_rfl)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro D m
  rw [tr.terminal_price Bnd Yb m]
  apply mul_le_mul' _ le_rfl
  obtain ⟨mem, q⟩ := Finset.mem_filter.mp m
  have x : (outer r D).card = n := congrArg Prod.fst q
  have sub := allowed_subset mem
  have cost := fibre_cost_split tr sub k hk C hC hl hu hw hs ht R
    (fun e he => finite e (sub he))
    (fun e he hout => hext e (sub he) hout)
    (fun e he hout => hmass e (sub he) hout)
    (fun e he hin => hjoint e (sub he) hin)
  rw [x] at cost
  exact cost

theorem one_band_split (tr : Along r J P)
    (hk : ∀ e, Measurable (k e)) (C : Centers (Sym2 V))
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J Rnk N c ε α w)
    (fact : Factorials r.n Rnk A c T Cext L N ε)
    (hC : 0 ≤ Cext) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y)
    (n : ℕ) (le : n ≤ r.n) (j : ℕ) (rj : j ≤ Rnk - exteriorRank r.F r.H)
    (finite : ∀ e ∈ J, moment k C s e ≠ ⊤)
    (hext : ∀ e ∈ J, e ∉ edges r.H →
      surcharge k C s 1 ∅ e ≤ ENNReal.ofReal (Real.exp (4 * Cext)))
    (hmass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal ((2 * (L * A * Real.log N)) * w e))
    (hjoint : ∀ e ∈ J, e ∈ edges r.H →
      surcharge k C s 1 ∅ e * (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal U) :
    ∑ D ∈ channel r J Rnk n j, fibreWeight D k s *
      price (atLimit r) (ENNReal.ofReal B) (ENNReal.ofReal Y) D ≤
        ENNReal.ofReal (2 * front Cext U T Rnk * tranche B Y N ε) := by
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  let W := 2 * (L * A * Real.log N)
  have wp : 0 ≤ W := by unfold W; positivity
  have f0 := front_nn Cext T Rnk hu
  have g0 : 0 ≤ chargeFactor Cext W U T Rnk n := by
    unfold chargeFactor perEdge
    positivity [walkLn_nonneg Rnk n (hs.trans ht)]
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
    (mul_le_mul_of_nonneg_left (bag n le j rj) g0) (by norm_num : (0 : ℝ) ≤ 2)) z0)
  calc
    _ = 2 * front Cext U T Rnk *
        ((perEdge Cext W ^ n * Real.exp (203 * (n : ℝ) / c) * walkLn Rnk n T) *
          N ^ rate r true ε α j * z) := by unfold chargeFactor; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fact n le)
        (Real.rpow_nonneg np.le _)) z0).trans (branch_charge r hb hy hn he he1 ha n j)

theorem series_cost_split (tr : Along r J P)
    (hk : ∀ e, Measurable (k e)) (C : Centers (Sym2 V))
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J Rnk N c ε α w)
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
    totalWords (· ∈ permitted r J Rnk) (atLimit r) (twice k) (ENNReal.ofReal B)
      (ENNReal.ofReal Y) s ≤ ENNReal.ofReal (overhead r.n Rnk Cext U T * tranche B Y N ε) := by
  apply (by_support ..).trans
  rw [← Finset.sum_fiberwise_of_maps_to (s := permitted r J Rnk) (g := band r) (t := bands r Rnk)
    (fun _ h => tr.band_mem h)]
  let M := 2 * front Cext U T Rnk * tranche B Y N ε
  apply le_trans (b := ∑ _i ∈ bands r Rnk, ENNReal.ofReal M)
  · apply Finset.sum_le_sum
    rintro ⟨n, j⟩ m
    obtain ⟨x, y⟩ := Finset.mem_product.mp m
    exact one_band_split tr hk C hw bag fact hC hl hA hu hs ht hn he he1 ha hb hy n
      (Nat.le_of_lt_succ (Finset.mem_range.mp x)) j (Nat.le_of_lt_succ (Finset.mem_range.mp y))
      finite hext hmass hjoint
  have np : 0 < N := by linarith
  have nn : 0 ≤ M := by unfold M tranche; positivity [front_nn Cext T Rnk hu]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => nn)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const, nsmul_eq_mul, bands, Finset.card_product, Finset.card_range, Finset.card_range]
  have count : (((r.n + 1) * (Rnk - exteriorRank r.F r.H + 1) : ℕ) : ℝ) ≤
      ((r.n : ℝ) + 1) * ((Rnk : ℝ) + 1) := by
    push_cast
    gcongr
    exact Nat.sub_le _ _
  exact (mul_le_mul_of_nonneg_right count nn).trans_eq (by unfold M overhead; ring)

/-- Elapsed-time bound with a split two-centre charge. The joint surcharge
is paid once in `U`, and exterior edges use the fixed constant `Cext`. -/
theorem elapsed_bound_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Sym2 V → ℝ → E →L[ℝ] E} {clock : ℝ → ℝ} {x v : E} {X W : ℝ → E}
    {ν : ℝ}
    (tr : Along r J P) (q : RangeData r Rnk)
    (hk : ∀ e, Measurable (k e)) (C : Centers (Sym2 V))
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J Rnk N c ε α w)
    (fact : Factorials r.n Rnk A c T Cext L N ε)
    (hC : 0 ≤ Cext) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (ht : s ≤ T) (hn : 2 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T)^2 * (1 + overhead r.n Rnk Cext U T) ≤ N^ε)
    (finite : ∀ e ∈ J, moment k C s e ≠ ⊤)
    (hext : ∀ e ∈ J, e ∉ edges r.H →
      surcharge k C s 1 ∅ e ≤ ENNReal.ofReal (Real.exp (4 * Cext)))
    (hmass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤
        ENNReal.ofReal ((2 * (L * A * Real.log N)) * w e))
    (hjoint : ∀ e ∈ J, e ∈ edges r.H →
      surcharge k C s 1 ∅ e * (∫⁻ t in Icc 0 s, k e t) ≤
        ENNReal.ofReal (U * N^(3 * ν)))
    (p : PhaseEquation J s (twice k) M clock x v X W)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (bounded : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e ∈ J, ∀ u ∈ Icc 0 s, twice k e u ≤ ENNReal.ofReal L') :
    ∀ t ∈ Icc 0 s, 2 * (‖X t‖ + ‖W t‖) ≤ N^(6 * ε + 3 * ν) := by
  have np : 1 < N := by linarith
  have n0 : 0 < N := by linarith
  let F := N^(3 * ν)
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
    exact le_trans (show ‖X t‖ ≤ y t by unfold y; linarith [norm_nonneg (X t), norm_nonneg (W t)]) (top h)
  have mk (e) : Measurable (twice k e) := measurable_const.mul (hk _)
  obtain ⟨L', lp, rate⟩ := bounded
  have h := (p.words q mk hx hv ht bb yp peak lp rate).trans
    (series_cost_split (U := U * F) tr hk C hw bag fact hC hl hA up p.pos ht np he he1 ha b0 yp
      finite hext hmass hjoint)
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

