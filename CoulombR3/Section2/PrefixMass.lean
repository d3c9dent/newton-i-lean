import CoulombR3.Section2.LocalTests
open MeasureTheory Set Filter
open scoped Topology Classical
namespace CoulombR3.Section2.PrefixMass
open CoulombR3.Section1
noncomputable section
variable (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]

def mass (E : Set ℝ) (s : ℝ) := μ.real (Iic s ∩ E)

theorem cdf : Continuous (fun s => μ.real (Iic s)) := by
  rw [continuous_iff_continuousAt]
  intro s
  have H := (integrableOn_const (μ:=μ) (s:=Iic (s+1)) (C:=(1:ℝ))).continuousOn_Iic_primitive_Iic
  have h := H.continuousAt (Iic_mem_nhds (by linarith : s < s+1))
  simpa [setIntegral_const] using h

theorem uniform (E : Set ℝ) {s t : ℝ} (h : s ≤ t) :
    mass μ E s ≤ mass μ E t ∧
    mass μ E t - mass μ E s ≤ μ.real (Iic t) - μ.real (Iic s) := by
  refine ⟨measureReal_mono (inter_subset_inter (Iic_subset_Iic.mpr h) (Subset.refl _)),?_⟩
  have sub : Iic t ∩ E ⊆ (Iic s ∩ E) ∪ (Iic t \ Iic s) := by grind
  have H := (measureReal_mono (μ:=μ) sub).trans (measureReal_union_le _ _)
  rw [measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic] at H
  unfold mass
  linarith

theorem cont (E : Set ℝ) : Continuous (mass μ E) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp ((cdf μ).tendsto t))
  intro s
  simp only [Real.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_sub_comm,abs_sub_comm (μ.real (Iic s)),abs_of_nonneg (sub_nonneg.mpr (uniform μ E h).1)]
    exact (uniform μ E h).2.trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr (uniform μ E h).1)]
  exact (uniform μ E h).2.trans (le_abs_self _)

def tailSet (d z : ℝ) := {t | d < |t-z|}
def spread (a T d s : ℝ) := sInf ((fun z => mass μ (tailSet d z) s) '' Icc (-a) T)

theorem tails {d : ℝ} (hd : 0 ≤ d) :
    Continuous (fun p : ℝ × ℝ => mass μ (tailSet d p.2) p.1) := by
  have eq (s z : ℝ) : mass μ (tailSet d z) s =
      μ.real (Iic (min s (z-d))) + (μ.real (Iic s) - μ.real (Iic (min s (z+d)))) := by
    have hu : Iic s ∩ tailSet d z =
        (Iic s ∩ Iio (z-d)) ∪ (Iic s \ Iic (min s (z+d))) := by
      ext t
      simp [tailSet,lt_abs,min_def]
      split <;> grind
    unfold mass
    rw [hu,measureReal_union (by rw [disjoint_left]; simp; grind) (measurableSet_Iic.diff measurableSet_Iic),
      measureReal_sdiff (Iic_subset_Iic.mpr (min_le_left ..)) measurableSet_Iic,
      measureReal_congr (show Iic s ∩ Iio (z-d) =ᵐ[μ] Iic s ∩ Iic (z-d) from EventuallyEqSet.inter .rfl Iio_ae_eq_Iic), Iic_inter_Iic]
  simp_rw [eq]
  exact ((cdf μ).comp (continuous_fst.min (continuous_snd.sub continuous_const))).add
    (((cdf μ).comp continuous_fst).sub ((cdf μ).comp (continuous_fst.min (continuous_snd.add continuous_const))))

theorem spread_cont {d : ℝ} (hd : 0 ≤ d) (a T : ℝ) : Continuous (spread μ a T d) :=
  isCompact_Icc.continuous_sInf (tails μ hd)


theorem attained {d a T : ℝ} (hd : 0 ≤ d) (ha : -a ≤ T) (s : ℝ) :
    ∃ z ∈ Icc (-a) T, spread μ a T d s = mass μ (tailSet d z) s :=
  isCompact_Icc.exists_sInf_image_eq (nonempty_Icc.mpr ha)
    (((tails μ hd).comp (continuous_const.prodMk continuous_id : Continuous (fun z : ℝ => (s,z)))).continuousOn)

theorem spread_mono {d a T : ℝ} (hd : 0 ≤ d) (ha : -a ≤ T) : Monotone (spread μ a T d) := by
  intro s t h
  obtain ⟨z,hz,eq⟩ := attained μ hd ha t
  rw [eq]
  apply le_trans _ (uniform μ (tailSet d z) h).1
  exact csInf_le ⟨0,by rintro _ ⟨_,_,rfl⟩; exact measureReal_nonneg⟩ ⟨z,hz,rfl⟩

theorem null_pulse (s d I : ℝ) (f : ℝ → ℝ) : NullSingletonClass (pulseTimeMeasure s d I f) := by
  constructor
  intro x
  simp [pulseTimeMeasure,smul_apply,smul_eq_mul,add_apply]

variable {k : ℕ} {P : GroupSystem k}
theorem omega_null (e : LocalEdge P) (T a A : ℝ) : NullSingletonClass (e.omega T a A) := by
  unfold LocalEdge.omega GroupSystem.pulseWeightMeasure
  constructor
  intro x
  rw [smul_apply,smul_eq_mul,(null_pulse ..).measure_singleton,mul_zero]

theorem pulse_end (s d I : ℝ) (f : ℝ → ℝ) (hs : 0 ≤ s) :
    pulseTimeMeasure s d I f (Iic s)ᶜ = 0 := by
  rw [pulseTimeMeasure,add_apply,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iic.compl,
    withDensity_apply _ measurableSet_Iic.compl,Measure.restrict_restrict measurableSet_Iic.compl]
  have h1 : (Iic s)ᶜ ∩ Icc (-d) 0 = ∅ := by ext; simp; grind
  have h2 : (Iic s)ᶜ ∩ Ioc 0 s = ∅ := by ext; simp; grind
  rw [h1,h2]
  simp

theorem at_end {ν : Measure ℝ} {s : ℝ} (h : ν (Iic s)ᶜ = 0) (E : Set ℝ) :
    mass ν E s = ν.real E := by
  apply measureReal_congr
  have ha : ∀ᵐ x ∂ν, x ∈ Iic s := by rw [ae_iff]; exact h
  filter_upwards [ha] with x hx
  exact and_iff_right hx

def Wt (e : LocalEdge P) (T a A : ℝ) (E : Set ℝ) := mass (e.omega T a A) E
def Dt (e : LocalEdge P) (a : ℝ) (E : Set ℝ) := mass (e.dStar a) E
def Rt (e : LocalEdge P) (T a A : ℝ) :=
  spread (e.omega T a A) a T (P.N ^ (-(3 / 100 : ℝ)))

theorem Wend (e : LocalEdge P) (T a A : ℝ) (hs : 0 ≤ P.t₁) (E : Set ℝ) :
    Wt e T a A E P.t₁ = (e.omega T a A).real E := by
  apply at_end
  rw [LocalEdge.omega,GroupSystem.pulseWeightMeasure,smul_apply,smul_eq_mul,pulse_end _ _ _ _ hs,mul_zero]

theorem Dend (e : LocalEdge P) (a : ℝ) (hs : 0 ≤ P.t₁) (E : Set ℝ) :
    Dt e a E P.t₁ = (e.dStar a).real E := at_end (pulse_end _ _ _ _ hs) E

theorem Rend (e : LocalEdge P) (T a A : ℝ) (hs : 0 ≤ P.t₁) :
    Rt e T a A P.t₁ = e.outsideMass T a A := by
  unfold Rt spread LocalEdge.outsideMass
  have eq := Wend e T a A hs
  unfold Wt at eq
  simp_rw [eq]
  rfl


theorem D_local (e : LocalEdge P) (a : ℝ) (h0 : P.t₀ = 0)
    (J : Set ℝ) (hJ : MeasurableSet J) :
    Dt e a (J ∩ Ioi 0) P.t₁ = e.localD J := by
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hsep (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [h0] using ht)
  let F (t : ℝ) := (P.N * P.r e.left e.right t ^ 3)⁻¹
  have hr : ContinuousOn (P.r e.left e.right) (Icc 0 P.t₁) :=
    ((P.hx_cont e.left).sub (P.hx_cont e.right)).norm.mono (by rw [h0])
  have hf : ContinuousOn F (Icc 0 P.t₁) :=
    (continuousOn_const.mul (hr.pow 3)).inv₀ fun t ht => (mul_pos P.hN (pow_pos (hsep t ht) 3)).ne'
  rw [Dend _ _ hs,LocalEdge.dStar,GroupSystem.pulseDStarMeasure,
    pulseTimeMeasure_real_apply (hJ.inter measurableSet_Ioi)
      (fun t ht => by positivity [P.hN,hsep t ht]) hf]
  have emp (d : ℝ) : J ∩ Ioi 0 ∩ Icc (-d) 0 = ∅ := by ext; simp; grind
  have eq : J ∩ Ioi 0 ∩ Ioc 0 P.t₁ = J ∩ Ioc 0 P.t₁ := by ext; simp; grind
  rw [emp,eq,measureReal_empty,mul_zero,zero_add,LocalEdge.localD,GroupSystem.D_int]
  rw [setIntegral_congr_set (show J ∩ Ioc 0 P.t₁ =ᵐ[volume] J ∩ Icc 0 P.t₁ from
    EventuallyEqSet.inter .rfl Ioc_ae_eq_Icc)]
  simp only [F,mul_inv,integral_const_mul]

theorem first_two {f g : ℝ → ℝ} {t X Y : ℝ} (ht : 0 < t)
    (hf : Continuous f) (hg : Continuous g)
    (safe : ∀ s ∈ Ico 0 t, X < f s → g s ≤ Y) (hx : X < f t) : g t ≤ Y := by
  have h : ∀ᶠ s in 𝓝[<] t, X < f s := (hf.continuousAt.eventually (lt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  exact le_of_tendsto (hg.continuousWithinAt (x:=t) (s:=Iio t)) (by
    filter_upwards [h,Ico_mem_nhdsLT ht] with s h1 h2
    exact safe s h2 h1)

structure Safe {k : ℕ} (P : GroupSystem k)
    (params : LocalTestParams) (T Tbar A₀ s : ℝ) : Prop where
  weight : ∀ e f : LocalEdge P, e.Adj f → ∀ n : ℕ,
    P.N ^ params.lam < Wt e T Tbar A₀ (e.scaleWindow n) s →
    Wt f T Tbar A₀ univ s ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2
  slow : ∀ e f : LocalEdge P, e.Adj f → ∀ n : ℕ,
    LocalEdge.dyadicScale n ≤ P.N ^ (-params.sigma) →
    P.N ^ (-params.a) < Dt e Tbar (e.scaleWindow n) s →
    Wt f T Tbar A₀ univ s ≤ P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2
  spread : ∀ e f : LocalEdge P, e.Adj f →
    P.N ^ (1 - 3 * params.sigma) < Wt f T Tbar A₀ univ s →
    P.N ^ (-params.a / 2) < Dt e Tbar univ s →
    Rt e T Tbar A₀ s ≤ P.N ^ (-(1 / 1000 : ℝ))
  deflection : ∀ e f : LocalEdge P, e.Adj f →
    P.N ^ (1 - params.rhoStar) * e.initialScale ^ 2 < Wt e T Tbar A₀ univ s →
    Wt f T Tbar A₀ univ s ≤ P.N ^ params.lamStar
  interval : ∀ e : LocalEdge P, ∀ a b : ℝ,
    -Tbar ≤ a → a ≤ b → b ≤ T → b - a ≤ P.N ^ (-params.nu) →
    P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
    P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 < Wt e T Tbar A₀ (Icc a b) s →
    (∑ f ∈ e.neighbors, Dt f Tbar (Icc a b ∩ Ioi 0) s) ≤ P.N ^ (-10 * params.chi)


theorem first_tests {p : LocalTestParams} {T a A : ℝ} (h0 : P.t₀ = 0) (hT : 0 < T)
    (hn : 3 ≤ P.N) (ht : 0 < P.t₁) (safe : ∀ s ∈ Ico 0 P.t₁, Safe P p T a A s) :
    NoStrictPhysicalLocalTests P p T a A := by
  have cw (e : LocalEdge P) (E : Set ℝ) : Continuous (Wt e T a A E) := by
    let : IsFiniteMeasure (e.omega T a A) := ⟨(e.omega_finite h0 hT hn).lt_top⟩
    let := omega_null e T a A
    exact cont _ _
  have cd (e : LocalEdge P) (E : Set ℝ) : Continuous (Dt e a E) := by
    let : IsFiniteMeasure (e.dStar a) := ⟨(e.dStar_finite h0).lt_top⟩
    let : NullSingletonClass (e.dStar a) := null_pulse .. 
    exact cont _ _
  have cr (e : LocalEdge P) : Continuous (Rt e T a A) := by
    let : IsFiniteMeasure (e.omega T a A) := ⟨(e.omega_finite h0 hT hn).lt_top⟩
    let := omega_null e T a A
    exact spread_cont _ (Real.rpow_nonneg P.hN.le _) _ _
  have endSafe : Safe P p T a A P.t₁ := by
    constructor
    · intro e f h n
      exact first_two ht (cw _ _) (cw _ _) (fun s hs => (safe s hs).weight e f h n)
    · intro e f h n hq
      exact first_two ht (cd _ _) (cw _ _) (fun s hs => (safe s hs).slow e f h n hq)
    · intro e f h h1 h2
      have h3 := ((cw f univ).continuousAt.eventually (lt_mem_nhds h1)).filter_mono
        (nhdsWithin_le_nhds (s:=Iio P.t₁))
      have h4 := ((cd e univ).continuousAt.eventually (lt_mem_nhds h2)).filter_mono
        (nhdsWithin_le_nhds (s:=Iio P.t₁))
      exact le_of_tendsto ((cr e).continuousWithinAt (x:=P.t₁) (s:=Iio P.t₁)) (by
        filter_upwards [h3,h4,Ico_mem_nhdsLT ht] with s h5 h6 hs
        exact (safe s hs).spread e f h h5 h6)
    · intro e f h
      exact first_two ht (cw _ _) (cw _ _) (fun s hs => (safe s hs).deflection e f h)
    · intro e l r h1 h2 h3 h4 h5
      have cs : Continuous (fun s => ∑ f ∈ e.neighbors, Dt f a (Icc l r ∩ Ioi 0) s) :=
        continuous_finsetSum _ fun f _ => cd _ _
      exact first_two ht (cw _ _) cs (fun s hs => (safe s hs).interval e l r h1 h2 h3 h4 h5)
  constructor
  · intro e f h n
    simpa only [Wend _ _ _ _ ht.le] using endSafe.weight e f h n
  · intro e f h n hq
    simpa only [Wend _ _ _ _ ht.le,Dend _ _ ht.le] using endSafe.slow e f h n hq
  · intro e f h
    simpa only [Wend _ _ _ _ ht.le,Dend _ _ ht.le,Rend _ _ _ _ ht.le] using endSafe.spread e f h
  · intro e f h
    simpa only [Wend _ _ _ _ ht.le] using endSafe.deflection e f h
  · intro e l r h1 h2 h3 h4 h5
    simpa only [Wend _ _ _ _ ht.le,D_local _ _ h0 _ measurableSet_Icc] using
      endSafe.interval e l r h1 h2 h3 h4 h5
end
end CoulombR3.Section2.PrefixMass
