import CoulombR3.Section3.DiagonalRates
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : Rules V} {J : Family V} {k : Kernel V} {R : ℕ}
  {s T B Y L : ℝ}

omit [Fintype V] in
lemma bills_mono (J : Family V) (stop : Family V → Prop) (k : Kernel V)
    (B Y : ℝ≥0∞) (D : Family V) : Monotone (fun d => bills J stop k B Y d D) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing D with
  | zero => intro t; exact bot_le
  | succ d ih =>
    intro t
    rw [bills.eq_2 J stop k B Y D t d,bills.eq_2 J stop k B Y D t (d+1)]
    split
    · exact le_rfl
    apply add_le_add le_rfl
    apply lintegral_mono
    intro u
    apply mul_le_mul_right
    exact Finset.sum_le_sum fun e _ => mul_le_mul_right (ih _ u) _

def impulseWork (J : Family V) (k : Kernel V) (s : ℝ) (X : ℝ → E) :=
  ∫⁻ t in Icc (0:ℝ) s, ∑ e ∈ J, k e t * ‖X t‖ₑ

omit [NormedSpace ℝ E] in
theorem impulse_series (q : RangeData r R) (mk : ∀ e, Measurable (k e))
    {X : ℝ → E}
    (hx : ∀ e ∈ J, ∀ t ∈ Icc 0 s, ‖X t‖ₑ ≤
      ⨆ d, bills J (atLimit r) k (ENNReal.ofReal B) (ENNReal.ofReal Y) d {e} t) :
    impulseWork J k s X ≤
    totalWords (· ∈ permitted r J R) (atLimit r) k (ENNReal.ofReal B) (ENNReal.ofReal Y) s := by
  let Z := fun e d t => k e t * bills J (atLimit r) k (ENNReal.ofReal B) (ENNReal.ofReal Y) d {e} t
  have m (e d) : Measurable (Z e d) := (mk e).mul (bills_meas _ _ _ mk _ _ _ _)
  have mono (e) : Monotone (Z e) := fun _ _ le t => mul_le_mul_right
    (bills_mono J (atLimit r) k (ENNReal.ofReal B) (ENNReal.ofReal Y) {e} le t) _
  apply le_trans (b:=∫⁻ t in Icc (0:ℝ) s, ∑ e ∈ J, ⨆ d, Z e d t)
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    apply Finset.sum_le_sum
    intro e he
    exact (mul_le_mul_right (hx e he t ht) _).trans_eq (ENNReal.mul_iSup _ _)
  rw [lintegral_finsetSum J (f:=fun e t => ⨆ d, Z e d t) (fun e _ => Measurable.iSup (m e))]
  apply le_of_tendsto (f:=fun d => ∑ e ∈ J, ∫⁻ t in Icc (0:ℝ) s, Z e d t)
    (x:=atTop) _ (Eventually.of_forall ?_)
  · apply tendsto_finsetSum
    intro e _
    rw [lintegral_iSup (m e) (mono e)]
    exact tendsto_atTop_iSup (fun a b ab => lintegral_mono (mono e ab))
  intro d
  rw [← lintegral_finsetSum J (f:=fun e => Z e d) (fun e _ => m e d)]
  exact first_bills J (atLimit r) (· ∈ permitted r J R) k mk _ _ s (q.seed J) (q.grow J) d

/-- Elapsed-time equations. The sign of acceleration is included in M. -/
structure PhaseEquation (J : Family V) (s : ℝ) (k : Kernel V)
    (M : Sym2 V → ℝ → E →L[ℝ] E) (clock : ℝ → ℝ) (x v : E) (X W : ℝ → E) : Prop where
  pos : 0 ≤ s
  init : clock 0 = 0
  gap : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 t, |clock t-clock u| ≤ t-u
  norm : ∀ e ∈ J, ∀ t ∈ Icc 0 s, ‖M e t‖ₑ ≤ k e t
  xc : ContinuousOn X (Icc 0 s)
  wc : ContinuousOn W (Icc 0 s)
  position : ∀ t ∈ Icc 0 s, X t = x + clock t • v +
    ∫ u in Icc 0 t, (clock t-clock u) • ∑ e ∈ J, M e u (X u)
  velocity : ∀ t ∈ Icc 0 s, W t = v + ∫ u in Icc 0 t, ∑ e ∈ J, M e u (X u)

variable {M : Sym2 V → ℝ → E →L[ℝ] E} {clock : ℝ → ℝ} {x v : E} {X W : ℝ → E}

omit [Fintype V] in
lemma PhaseEquation.clock_le (p : PhaseEquation J s k M clock x v X W)
    {t : ℝ} (ht : t ∈ Icc 0 s) : |clock t| ≤ t := by
  simpa only [p.init,sub_zero] using p.gap t ht 0 (left_mem_Icc.mpr ht.1)

omit [Fintype V] in
lemma PhaseEquation.free (p : PhaseEquation J s k M clock x v X W)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (ht : s ≤ T) (t : ℝ) (h : t ∈ Icc 0 s) :
    ‖x + clock t • v‖ ≤ 1+T := by
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add hx ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans
    (by rw [mul_one]; exact (p.clock_le h).trans (h.2.trans ht)))

lemma PhaseEquation.words (p : PhaseEquation J s k M clock x v X W)
    (q : RangeData r R) (mk : ∀ e, Measurable (k e))
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (ht : s ≤ T)
    (hb : 1+T ≤ B) (hy : 0 ≤ Y)
    (peak : ∀ t ∈ Icc 0 s, ‖X t‖ ≤ Y)
    (hl : 0 ≤ L) (rate : ∀ e ∈ J, ∀ u ∈ Icc 0 s, k e u ≤ ENNReal.ofReal L) :
    impulseWork J k s X ≤
      totalWords (· ∈ permitted r J R) (atLimit r) k (ENNReal.ofReal B) (ENNReal.ofReal Y) s := by
  apply impulse_series q mk
  intro e _ t h
  exact transfer_sup J (atLimit r) M (fun t u => clock t-clock u) (fun t => x+clock t • v)
    X k p.position p.gap p.norm
    (fun r hr => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ((p.free hx hv ht r hr).trans hb))
    hy hl rate (fun r hr => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (peak r hr)) {e} t h

omit [Fintype V] in
lemma PhaseEquation.integral (p : PhaseEquation J s k M clock x v X W)
    {t : ℝ} (ht : t ∈ Icc 0 s) (h : ℝ → ℝ) {a U : ℝ} (ha : 0 ≤ a)
    (hh : ∀ u ∈ Icc 0 t, |h u| ≤ a) (hu : 0 ≤ U)
    (work : impulseWork J k s X ≤ ENNReal.ofReal U) :
    ‖∫ u in Icc 0 t, h u • ∑ e ∈ J, M e u (X u)‖ ≤ a*U := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hu)).mp
  rw [ofReal_norm,ENNReal.ofReal_mul ha]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply le_trans _ (mul_le_mul' le_rfl work)
  unfold impulseWork
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (lintegral_mono_set (Icc_subset_Icc_right ht.2))
  apply setLIntegral_mono' measurableSet_Icc
  intro u m
  apply (eNorm_smul_le ..).trans
  apply mul_le_mul'
  · rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hh u m)
  apply (eNorm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro e he
  apply le_trans _ (mul_le_mul' (p.norm e he u ⟨m.1,m.2.trans ht.2⟩) le_rfl)
  simpa [ofReal_norm,ENNReal.ofReal_mul (norm_nonneg _)] using
    ENNReal.ofReal_le_ofReal ((M e u).le_opNorm (X u))

def freeCost (T : ℝ) := 4*(1+T)

omit [Fintype V] in
lemma PhaseEquation.phase_le (p : PhaseEquation J s k M clock x v X W)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (ht : s ≤ T)
    {U : ℝ} (hu : 0 ≤ U) (work : impulseWork J k s X ≤ ENNReal.ofReal U)
    (t : ℝ) (h : t ∈ Icc 0 s) : 2*(‖X t‖ + ‖W t‖) ≤ freeCost T + freeCost T*U := by
  have tn := p.pos.trans ht
  have i := p.integral h (fun u => clock t - clock u) tn
    (fun u m => (p.gap t h u m).trans (by linarith [m.1,h.2])) hu work
  have j := p.integral h (fun _ => 1) zero_le_one (fun _ _ => by norm_num) hu work
  simp only [one_smul,one_mul] at j
  have a := p.free hx hv ht t h
  rw [p.position t h,p.velocity t h]
  unfold freeCost
  linarith only [(norm_add_le ..).trans (add_le_add a i),
    (norm_add_le ..).trans (add_le_add hv j),tn,hu,mul_nonneg tn hu]

lemma overhead_nn (m R : ℕ) (C T : ℝ) {U : ℝ} (hu : 0 ≤ U) :
    0 ≤ overhead m R C U T := by unfold overhead; positivity [front_nn C T R hu]

theorem elapsed_bound {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    {C A c U N ε α ν : ℝ} {w : Sym2 V → ℝ}
    (tr : Along r J P) (q : RangeData r R)
    (env : Envelope r J k s C (2*(L*A*Real.log N)) (U*N^(3*ν)) w)
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (ht : s ≤ T) (hn : 2 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T)^2*(1 + overhead r.n R C U T) ≤ N^ε)
    (p : PhaseEquation J s (twice k) M clock x v X W)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (bounded : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e ∈ J, ∀ u ∈ Icc 0 s, twice k e u ≤ ENNReal.ofReal L') :
    ∀ t ∈ Icc 0 s, 2*(‖X t‖+‖W t‖) ≤ N^(6*ε+3*ν) := by
  have np : 1 < N := by linarith
  have n0 : 0 < N := by linarith
  let F := N^(3*ν)
  have f1 : 1 ≤ F := Real.one_le_rpow np.le (by positivity)
  have up : 0 ≤ U*F := mul_nonneg hu (zero_le_one.trans f1)
  have tn := p.pos.trans ht
  let B := freeCost T
  have bb : 1+T ≤ B := by unfold B freeCost; linarith
  have bp : 1 ≤ B := by linarith
  have b0 := zero_le_one.trans bp
  let y := fun t => 2*(‖X t‖+‖W t‖)
  have cy : ContinuousOn y (Icc 0 s) := continuousOn_const.mul (p.xc.norm.add p.wc.norm)
  obtain ⟨z,hz,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.pos) cy
  have yp : 0 ≤ y z := by unfold y; positivity
  have peak (t) (h : t ∈ Icc 0 s) : ‖X t‖ ≤ y z := by
    exact le_trans (show ‖X t‖ ≤ y t by unfold y; linarith [norm_nonneg (X t),norm_nonneg (W t)]) (top h)
  have mk (e) : Measurable (twice k e) := measurable_const.mul (env.1 _)
  obtain ⟨L',lp,rate⟩ := bounded
  have h := (p.words q mk hx hv ht bb yp peak lp rate).trans
    (series_cost tr env hw bag fact hc hl hA up p.pos ht np he he1 ha b0 yp)
  have tr0 : 0 ≤ tranche B (y z) N ε := by unfold tranche; positivity
  have nn := mul_nonneg (overhead_nn r.n R C T up) tr0
  have bill := p.phase_le hx hv ht nn h z hz
  intro t ht'
  apply le_trans (show y t ≤ y z from top ht')
  apply absorb_joint hn hnε hν1 yp
  apply bill.trans
  apply le_trans _ (absorb_size bp f1 (overhead_nn r.n R C T hu) yp np he he1 count)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (overhead_scale _ _ C T hu f1) tr0) b0)

end
end CoulombR3.Section3.Diagonal
