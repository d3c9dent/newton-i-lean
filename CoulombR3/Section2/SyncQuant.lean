import CoulombR3.Section2.SyncGaps
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
variable {V : Type} [Fintype V] {D : SimpleGraph V}

open CoulombR3.Section1
noncomputable section

def cdf (μ : Measure ℝ) (x : ℝ) := μ.real (Iic x)
structure Law (μ : Measure ℝ) (a b : ℝ) : Prop where
  finite : IsFiniteMeasure μ
  null : NullSingletonClass μ
  lt : a < b
  left : cdf μ a = 0
  right : cdf μ b = μ.real univ
  strict : StrictMonoOn (cdf μ) (Icc a b)

variable {μ : Measure ℝ} {a b : ℝ}
def quant (μ : Measure ℝ) (a b s p : ℝ) :=
  if h : a ≤ b then
    letI : Nonempty (Icc a b) := nonempty_Icc.mpr h |>.to_subtype
    (Function.invFun (fun t : Icc a b => cdf μ t.val) ((max 0 (min p 1)) * cdf μ s)).val
  else 0

lemma Law.spec (h : Law μ a b) (s p : ℝ) :
    quant μ a b s p ∈ Icc a b ∧
    cdf μ (quant μ a b s p) = max 0 (min p 1) * cdf μ s := by
  letI := h.finite
  letI := h.null
  letI : Nonempty (Icc a b) := (nonempty_Icc.mpr h.lt.le).to_subtype
  rw [quant,dif_pos h.lt.le]
  have hp : max 0 (min p 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have hv : 0 ≤ cdf μ s := measureReal_nonneg
  have hi : max 0 (min p 1) * cdf μ s ∈ Icc (cdf μ a) (cdf μ b) := by
    rw [h.left,h.right]
    exact ⟨mul_nonneg (le_max_left _ _) hv,
      (mul_le_of_le_one_left hv hp).trans (measureReal_mono (subset_univ _))⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc h.lt.le (PrefixMass.cdf μ).continuousOn hi
  exact ⟨Subtype.property _,Function.invFun_eq (f:=fun t : Icc a b => cdf μ t.val)
    ⟨⟨t,ht⟩,eq⟩⟩

lemma Law.mono (h : Law μ a b) (s : ℝ) : Monotone (quant μ a b s) := by
  intro p q hp
  rw [← h.strict.le_iff_le (h.spec s p).1 (h.spec s q).1,(h.spec s p).2,(h.spec s q).2]
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (min_le_min hp le_rfl)) measureReal_nonneg

lemma Law.cont (h : Law μ a b) (p : ℝ) : Continuous (fun s => quant μ a b s p) := by
  letI := h.finite
  letI := h.null
  have c : Continuous (fun s => cdf μ (quant μ a b s p)) := by
    simp_rw [fun s => (h.spec s p).2]
    exact continuous_const.mul (PrefixMass.cdf μ)
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases ha : a ≤ x
    · have m : x ∈ Icc a b := ⟨ha,hx.le.trans (h.spec s p).1.2⟩
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds (h.strict m (h.spec s p).1 hx))] with t ht
      exact (h.strict.lt_iff_lt m (h.spec t p).1).mp ht
    exact Eventually.of_forall fun t => (not_le.mp ha).trans_le (h.spec t p).1.1
  · intro x hx
    by_cases hb : x ≤ b
    · have m : x ∈ Icc a b := ⟨(h.spec s p).1.1.trans hx.le,hb⟩
      filter_upwards [c.continuousAt.eventually (gt_mem_nhds (h.strict (h.spec s p).1 m hx))] with t ht
      exact (h.strict.lt_iff_lt (h.spec t p).1 m).mp ht
    exact Eventually.of_forall fun t => (h.spec t p).1.2.trans_lt (not_le.mp hb)

lemma Law.full (h : Law μ a b) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    cdf μ (quant μ a b b p) = p * μ.real univ := by
  rw [(h.spec b p).2,min_eq_left hp.2,max_eq_right hp.1,h.right]

lemma Law.pos (h : Law μ a b) : 0 < μ.real univ := by
  rw [← h.right,← h.left]
  exact h.strict (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt

lemma Law.central (h : Law μ a b) {z r : ℝ}
    (tail : μ.real {t | r < |t-z|} < μ.real univ / 10) :
    Icc (quant μ a b b (1/10)) (quant μ a b b (9/10)) ⊆ Icc (z-r) (z+r) := by
  letI := h.finite
  intro t ht
  have l := h.full (p:=1/10) (by constructor <;> norm_num)
  have u := h.full (p:=9/10) (by constructor <;> norm_num)
  unfold cdf at l u
  constructor
  · by_contra! he
    have sub : Iic (quant μ a b b (1/10)) ⊆ {x | r < |x-z|} := by
      intro x hx
      have := (mem_Iic.mp hx).trans ht.1
      change r < |x-z|
      exact lt_abs.mpr (Or.inr (by linarith))
    linarith [measureReal_mono (μ:=μ) sub]
  · by_contra! he
    have sub : (Iic (quant μ a b b (9/10)))ᶜ ⊆ {x | r < |x-z|} := by
      intro x hx
      have := ht.2.trans_lt (lt_of_not_ge (show ¬x ≤ _ from hx))
      change r < |x-z|
      exact lt_abs.mpr (Or.inl (by linarith))
    have := measureReal_mono (μ:=μ) sub
    rw [measureReal_compl measurableSet_Iic] at this
    linarith

lemma Law.width (h : Law μ a b) {K H : ℝ} (hk : 0 < K) (hh : 0 < H)
    (dens : μ ≤ ENNReal.ofReal (K*(μ.real univ/H)) • volume) :
    H ≤ 2*K*(quant μ a b b (3/4)-quant μ a b b (1/4)) := by
  letI := h.finite
  let x := quant μ a b b (1/4)
  let y := quant μ a b b (3/4)
  have xy : x ≤ y := h.mono b (by norm_num)
  have eq : μ.real (Ioc x y) = μ.real univ / 2 := by
    rw [show Ioc x y = Iic y \ Iic x by ext; simp,measureReal_sdiff (Iic_subset_Iic.mpr xy) measurableSet_Iic]
    change cdf μ y - cdf μ x = _
    rw [h.full (p:=3/4) (by constructor <;> norm_num),h.full (p:=1/4) (by constructor <;> norm_num)]
    ring
  have d := dens (Ioc x y)
  rw [Measure.smul_apply,smul_eq_mul] at d
  have w := h.pos
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by rw [Real.volume_Ioc]; finiteness)) d
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← measureReal_def,← measureReal_def,
    Real.volume_real_Ioc_of_le xy,eq] at r
  change H ≤ 2*K*(y-x)
  field_simp at r
  nlinarith


lemma pulse_law {s d I a₀ : ℝ} {f : ℝ → ℝ}
    (hs : 0 ≤ s) (hd : 0 < d) (hi : 0 < I) (ha : 0 < a₀)
    (hf : ContinuousOn f (Icc 0 s)) (hf' : ∀ t ∈ Icc 0 s, 0 < f t)
    (fin : IsFiniteMeasure (ENNReal.ofReal a₀ • pulseTimeMeasure s d I f)) :
    Law (ENNReal.ofReal a₀ • pulseTimeMeasure s d I f) (-d) s := by
  let ν := ENNReal.ofReal a₀ • pulseTimeMeasure s d I f
  have nu : NullSingletonClass ν := by
    constructor
    intro x
    unfold ν; rw [smul_apply,smul_eq_mul,(PrefixMass.null_pulse ..).measure_singleton,mul_zero]
  have eq (E : Set ℝ) (h : MeasurableSet E) :
      ν.real E = a₀ * ((I/d)*volume.real (E ∩ Icc (-d) 0) + ∫ t in E ∩ Ioc 0 s, f t) := by
    unfold ν
    rw [measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,
      ← measureReal_def,pulseTimeMeasure_real_apply h (fun t ht => (hf' t ht).le) hf,
      max_eq_left (by positivity)]
  refine ⟨fin,nu,by linarith,?_,?_,?_⟩
  · change ν.real (Iic (-d)) = 0
    rw [eq _ measurableSet_Iic,show Iic (-d) ∩ Icc (-d) 0 = {-d} by ext; simp; grind,
      show Iic (-d) ∩ Ioc 0 s = ∅ by ext; simp; grind]
    simp [measureReal_def]
  · have hz : ν (Iic s)ᶜ = 0 := by
      unfold ν; rw [smul_apply,smul_eq_mul,PrefixMass.pulse_end _ _ _ _ hs,mul_zero]
    have r := measureReal_compl (μ:=ν) (measurableSet_Iic (a:=s))
    rw [measureReal_def,hz,ENNReal.toReal_zero] at r
    exact (sub_eq_zero.mp r.symm).symm
  intro x hx y hy hxy
  have pos : 0 < ν.real (Ioc x y) := by
    rw [eq _ measurableSet_Ioc]
    apply mul_pos ha
    have sub : Ioc x y ∩ Ioc 0 s ⊆ Icc 0 s := inter_subset_right.trans Ioc_subset_Icc_self
    have ae : 0 ≤ᵐ[volume.restrict (Ioc x y ∩ Ioc 0 s)] f :=
      (ae_restrict_mem (measurableSet_Ioc.inter measurableSet_Ioc)).mono fun t ht => (hf' t (sub ht)).le
    by_cases h : x < 0
    · apply add_pos_of_pos_of_nonneg _ (integral_nonneg_of_ae ae)
      apply mul_pos (div_pos hi hd)
      have inc : Ioc x (min y 0) ⊆ Ioc x y ∩ Icc (-d) 0 := fun t ht =>
        ⟨⟨ht.1,ht.2.trans (min_le_left ..)⟩,hx.1.trans ht.1.le,ht.2.trans (min_le_right ..)⟩
      exact lt_of_lt_of_le (b:=volume.real (Ioc x (min y 0))) (by rw [Real.volume_real_Ioc_of_le (lt_min hxy h).le]; exact sub_pos.mpr (lt_min hxy h)) (measureReal_mono (μ:=volume) inc (ne_top_of_le_ne_top (by
          rw [Real.volume_Ioc]; finiteness) (measure_mono inter_subset_left)))
    apply add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) measureReal_nonneg)
    rw [setIntegral_pos_iff_support_of_nonneg_ae ae ((hf.integrableOn_compact isCompact_Icc).mono_set sub)]
    have inc : Ioc x y ⊆ Function.support f ∩ (Ioc x y ∩ Ioc 0 s) := by
      intro t ht
      have q : t ∈ Ioc 0 s := ⟨(not_lt.mp h).trans_lt ht.1,ht.2.trans hy.2⟩
      exact ⟨(hf' _ (Ioc_subset_Icc_self q)).ne',ht,q⟩
    exact lt_of_lt_of_le (b:=volume (Ioc x y)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))
      (measure_mono inc)
  rw [show Ioc x y = Iic y \ Iic x by ext; simp,measureReal_sdiff (Iic_subset_Iic.mpr hxy.le)
    measurableSet_Iic] at pos
  exact sub_pos.mp pos

theorem omega_law {k : ℕ} {P : GroupSystem k} (e : LocalEdge P)
    {T Tbar A₀ : ℝ} (h0 : P.t₀ = 0) (hT : 0 < T) (ht : 0 < Tbar)
    (ha : 0 < A₀) (hn : 3 ≤ P.N) :
    Law (e.omega T Tbar A₀) (-P.pulseInitialWindow e.left e.right Tbar) P.t₁ := by
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have sep (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [h0] using ht)
  have r := sep 0 (left_mem_Icc.mpr hs)
  have q := P.qScale_pos_of_r_pos r
  have n := P.hN
  have l := Real.log_pos (by linarith : 1 < P.N)
  refine pulse_law hs (lt_min ht (div_pos r q)) (by positivity) (by positivity)
    (P.pulseWeightDensity_continuousOn _ _ h0 e.property.2 sep T) ?_ ⟨lt_top_iff_ne_top.mpr (e.omega_finite (A₀:=A₀) (Tbar:=Tbar) h0 hT hn)⟩
  intro t h
  have r' := sep t h
  have q' := P.qScale_pos_of_r_pos r'
  have b := blockLen_pos hT hn
  unfold GroupSystem.pulseWeightDensity
  positivity

end
end CoulombR3.Section2.Sync



