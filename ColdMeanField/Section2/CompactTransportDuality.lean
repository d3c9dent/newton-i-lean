import ColdMeanField.Section2.TransportCost
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Kantorovich–Rubinstein duality on compact metric spaces -/

open MeasureTheory Set CompactlySupportedContinuousMap
open scoped CompactlySupported

namespace ColdMeanField

section Compact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def liftFirst : C_c(X, ℝ) →ₗ[ℝ] C_c(X × X, ℝ) where
  toFun f := CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun p => f p.1, f.continuous.comp continuous_fst⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private noncomputable def liftSecond : C_c(X, ℝ) →ₗ[ℝ] C_c(X × X, ℝ) where
  toFun f := CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun p => f p.2, f.continuous.comp continuous_snd⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private noncomputable def distanceTest : C_c(X × X, ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun p => dist p.1 p.2, continuous_fst.dist continuous_snd⟩

private theorem compactFirstMoment (z : X) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x => dist x z) μ :=
  (continuous_id.dist continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Two continuous Kantorovich potentials bounded above by the distance give a dual lower bound. -/
private theorem twoPotentials_le_dual {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z : X)
    {f g : C_c(X, ℝ)} (hfg : ∀ x y, f x + g y ≤ dist x y) :
    (∫ x, f x ∂μ) + ∫ y, g y ∂ν ≤ wasserstein1 μ ν := by
  have h (x : X) : ∃ y, ∀ t, dist x y - g y ≤ dist x t - g t := by
    obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn ⟨z, mem_univ z⟩
      (((continuous_const.dist continuous_id).sub g.continuous).continuousOn :
        ContinuousOn (fun y => dist x y - g y) univ)
    exact ⟨y, fun t => hy (mem_univ t)⟩
  choose y hy using h
  let φ (x : X) := dist x (y x) - g (y x)
  have hφ (x t : X) : φ x ≤ dist x (y t) - g (y t) := hy x (y t)
  have hLip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x t => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    constructor
    · have h₁ := hφ t x
      have h₂ := dist_triangle t x (y x)
      rw [dist_comm t x] at h₂
      dsimp [φ] at *
      linarith only [h₁, h₂]
    · have h₁ := hφ x t
      have h₂ := dist_triangle x t (y t)
      dsimp [φ] at *
      linarith only [h₁, h₂]
  have hμ := compactFirstMoment z μ
  have hν := compactFirstMoment z ν
  have hφμ : Integrable φ μ :=
    hLip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφν : Integrable φ ν :=
    hLip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : (∫ x, f x ∂μ) ≤ ∫ x, φ x ∂μ :=
    integral_mono f.integrable hφμ fun x => by
      dsimp [φ]
      linarith only [hfg x (y x)]
  have hg : (∫ y, g y ∂ν) ≤ -(∫ y, φ y ∂ν) := by
    rw [← integral_neg]
    refine integral_mono g.integrable hφν.neg fun t => ?_
    have := hy t t
    simp only [dist_self, zero_sub] at this
    linarith
  exact (add_le_add hf hg).trans (by
    rw [← sub_eq_add_neg]
    exact le_wasserstein1 z hμ hν hLip hφμ hφν)

set_option maxHeartbeats 1400000 in
/-- On a compact metric space the dual value is attained as the cost of a coupling. -/
theorem exists_coupling_cost_eq_wasserstein1_compact {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z : X) :
    ∃ γ ∈ transportCouplings μ ν, (∫ p : X × X, dist p.1 p.2 ∂γ) = wasserstein1 μ ν := by
  let P := C_c(X, ℝ) × C_c(X, ℝ) × ℝ
  let E := C_c(X × X, ℝ)
  let W := wasserstein1 μ ν
  let L : P →ₗ[ℝ] E :=
    { toFun := fun p => liftFirst p.1 + liftSecond p.2.1 + p.2.2 • distanceTest
      map_add' := fun p q => by
        change liftFirst (p.1 + q.1) + liftSecond (p.2.1 + q.2.1) + (p.2.2 + q.2.2) • distanceTest =
          liftFirst p.1 + liftSecond p.2.1 + p.2.2 • distanceTest +
            (liftFirst q.1 + liftSecond q.2.1 + q.2.2 • distanceTest)
        simp only [map_add, add_smul p.2.2 q.2.2 (distanceTest (X := X))]
        abel
      map_smul' := fun r p => by
        change liftFirst (r • p.1) + liftSecond (r • p.2.1) + (r * p.2.2) • distanceTest =
          r • (liftFirst p.1 + liftSecond p.2.1 + p.2.2 • distanceTest)
        simp only [map_smul, smul_add, smul_smul] }
  let Jμ := integralPositiveLinearMap μ
  let Jν := integralPositiveLinearMap ν
  let J : P →ₗ[ℝ] ℝ :=
    { toFun := fun p => Jμ p.1 + Jν p.2.1 + p.2.2 * W
      map_add' := fun p q => by
        change Jμ (p.1 + q.1) + Jν (p.2.1 + q.2.1) + (p.2.2 + q.2.2) * W =
          Jμ p.1 + Jν p.2.1 + p.2.2 * W + (Jμ q.1 + Jν q.2.1 + q.2.2 * W)
        simp only [map_add]
        ring
      map_smul' := fun r p => by
        change Jμ (r • p.1) + Jν (r • p.2.1) + (r * p.2.2) * W =
          r * (Jμ p.1 + Jν p.2.1 + p.2.2 * W)
        simp only [map_smul, smul_eq_mul]
        ring }
  have hL (p : P) (xy : X × X) : L p xy = p.1 xy.1 + p.2.1 xy.2 + p.2.2 * dist xy.1 xy.2 := rfl
  have hJ (p : P) : J p = (∫ x, p.1 x ∂μ) + (∫ y, p.2.1 y ∂ν) + p.2.2 * W := rfl
  have hμ := compactFirstMoment z μ
  have hν := compactFirstMoment z ν
  have hpos (p : P) (hp : 0 ≤ L p) : 0 ≤ J p := by
    have hx (x y : X) : 0 ≤ p.1 x + p.2.1 y + p.2.2 * dist x y :=
      (hL p (x, y)) ▸ hp (x, y)
    have hmono {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
        (h : ∀ x y, f x + g y ≤ p.1 x + p.2.1 y) :
        (∫ x, f x ∂μ) + ∫ y, g y ∂ν ≤ (∫ x, p.1 x ∂μ) + ∫ y, p.2.1 y ∂ν := by
      have hfirst (y : X) :
          (∫ x, f x ∂μ) + g y ≤ (∫ x, p.1 x ∂μ) + p.2.1 y := by
        have hh := integral_mono (hf.add (integrable_const (g y)))
          (p.1.integrable.add (integrable_const (p.2.1 y))) fun x => h x y
        rw [integral_add' hf (integrable_const (g y)),
          integral_add' p.1.integrable (integrable_const (p.2.1 y)), integral_const, integral_const] at hh
        simpa using hh
      have hh := integral_mono ((integrable_const (∫ x, f x ∂μ)).add hg)
        ((integrable_const (∫ x, p.1 x ∂μ)).add p.2.1.integrable) hfirst
      rw [integral_add' (integrable_const _) hg, integral_add' (integrable_const _) p.2.1.integrable,
        integral_const, integral_const] at hh
      simpa using hh
    rw [hJ]
    rcases lt_trichotomy p.2.2 0 with hneg | hzero | hpositive
    · have hq := neg_pos.mpr hneg
      have hW : W ≤ ((∫ x, p.1 x ∂μ) + ∫ y, p.2.1 y ∂ν) / (-p.2.2) := by
        apply csSup_le (wasserstein1_set_nonempty μ ν)
        rintro _ ⟨φ, hφ, hφμ, hφν, rfl⟩
        have hi := hmono (hφμ.const_mul (-p.2.2)) (hφν.const_mul p.2.2) fun x y => by
          have hd : φ x - φ y ≤ dist x y := (le_abs_self _).trans (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hφ.dist_le_mul x y)
          linarith only [hx x y, mul_le_mul_of_nonneg_left hd hq.le]
        rw [integral_const_mul, integral_const_mul] at hi
        exact (le_div_iff₀ hq).mpr (by linarith only [hi])
      have h := (le_div_iff₀ hq).mp hW
      linarith only [h]
    · have h := hmono (f := fun _ => 0) (g := fun _ => 0) (integrable_const 0)
        (integrable_const 0) fun x y => by simpa [hzero] using hx x y
      simpa [hzero] using h
    · let f : C_c(X, ℝ) := (-p.2.2)⁻¹ • p.1
      let g : C_c(X, ℝ) := (-p.2.2)⁻¹ • p.2.1
      have hf (x : X) : f x = -(p.1 x / p.2.2) := by dsimp [f]; simp [div_eq_mul_inv, mul_comm]
      have hg (y : X) : g y = -(p.2.1 y / p.2.2) := by dsimp [g]; simp [div_eq_mul_inv, mul_comm]
      have hdual := twoPotentials_le_dual (μ := μ) (ν := ν) z (f := f) (g := g) fun x y => by
        rw [hf, hg, ← neg_add, ← add_div, ← neg_div, div_le_iff₀ hpositive]
        linarith only [hx x y]
      simp_rw [hf, hg, integral_neg, integral_div] at hdual
      rw [← neg_add, ← add_div, ← neg_div] at hdual
      have h := (div_le_iff₀ hpositive).mp hdual
      linarith only [h]
  have hker : LinearMap.ker L ≤ LinearMap.ker J := by
    intro p hp
    have hp' : L p = 0 := LinearMap.mem_ker.mp hp
    apply LinearMap.mem_ker.mpr
    have h₁ := hpos p (by rw [hp'])
    have h₂ := hpos (-p) (by rw [map_neg, hp', neg_zero])
    rw [map_neg] at h₂
    linarith
  let d : E →ₗ.[ℝ] ℝ := ⟨LinearMap.range L,
    ((LinearMap.ker L).liftQ J hker).comp L.quotKerEquivRange.symm.toLinearMap⟩
  have hd (p : P) (hp : L p ∈ LinearMap.range L) : d ⟨L p, hp⟩ = J p := by
    change ((LinearMap.ker L).liftQ J hker) (L.quotKerEquivRange.symm ⟨L p, hp⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact congrArg (fun q : P →ₗ[ℝ] ℝ => q p) (Submodule.liftQ_mkQ L.ker J hker)
  have : PosSMulMono ℝ E :=
    ⟨fun r hr f g hfg xy => mul_le_mul_of_nonneg_left (hfg xy) hr⟩
  have hdpos (x : d.domain) (hx : (x : E) ∈ PointedCone.positive ℝ E) : 0 ≤ d x := by
    obtain ⟨p, hp⟩ := x.2
    have hx' : 0 ≤ L p := hp ▸ hx
    have he : (⟨L p, ⟨p, rfl⟩⟩ : d.domain) = x := Subtype.ext hp
    exact (he ▸ (hd p ⟨p, rfl⟩).symm ▸ hpos p hx')
  have hdcofinal (f : E) : ∃ x : d.domain, (x : E) + f ∈ PointedCone.positive ℝ E := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    let p : P := (CompactlySupportedContinuousMap.continuousMapEquiv ⟨fun _ => M, continuous_const⟩, 0, 0)
    refine ⟨⟨L p, ⟨p, rfl⟩⟩, ?_⟩
    intro xy
    change 0 ≤ L p xy + f xy
    rw [hL]
    have hh := hM xy (mem_univ xy)
    change ‖f xy‖ ≤ M at hh
    rw [Real.norm_eq_abs] at hh
    change 0 ≤ M + 0 + 0 * dist xy.1 xy.2 + f xy
    linarith [(abs_le.mp hh).1]
  obtain ⟨F, hFd, hF₀⟩ := riesz_extension (PointedCone.positive ℝ E) d hdpos hdcofinal
  let Λ := PositiveLinearMap.mk₀ F hF₀
  let γ := RealRMK.rieszMeasure Λ
  have hpair (p : P) : (∫ xy, L p xy ∂γ) = J p := by
    rw [RealRMK.integral_rieszMeasure]
    change F (L p) = J p
    exact (hFd (⟨L p, ⟨p, rfl⟩⟩ : d.domain)).trans (hd p ⟨p, rfl⟩)
  have hfirst : Measure.map Prod.fst γ = μ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_map (f := (f : X → ℝ)) measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    have hh := hpair (f, 0, 0)
    simp_rw [hL, hJ] at hh
    simpa only [Prod.fst, Prod.snd, coe_zero, Pi.zero_apply, add_zero, zero_mul, integral_zero] using hh
  have hsecond : Measure.map Prod.snd γ = ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_map (f := (f : X → ℝ)) measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    have hh := hpair (0, f, 0)
    simp_rw [hL, hJ] at hh
    simpa only [Prod.fst, Prod.snd, coe_zero, Pi.zero_apply, zero_add, add_zero, zero_mul, integral_zero] using hh
  refine ⟨γ, ⟨hfirst, hsecond⟩, ?_⟩
  have hh := hpair (0, 0, 1)
  simp_rw [hL, hJ] at hh
  simpa only [Prod.fst, Prod.snd, coe_zero, Pi.zero_apply, zero_add, one_mul, integral_zero] using hh

/-- The primal and dual 1-Wasserstein distances coincide on compact metric spaces. -/
theorem wasserstein1_eq_transport_compact {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z : X) :
    wasserstein1 μ ν = wasserstein1Transport μ ν := by
  apply le_antisymm (wasserstein1_le_transport z (compactFirstMoment z μ) (compactFirstMoment z ν))
  obtain ⟨γ, hγ, hcost⟩ := exists_coupling_cost_eq_wasserstein1_compact (μ := μ) (ν := ν) z
  rw [← hcost]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨ρ, _, rfl⟩
    exact integral_nonneg fun _ => dist_nonneg
  · exact ⟨γ, hγ, rfl⟩

end Compact

/-- The dual value for compactly supported measures is realized by a coupling. -/
theorem exists_coupling_cost_eq_wasserstein1_of_compact_support {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K) :
    ∃ γ ∈ transportCouplings μ ν, (∫ p : X × X, dist p.1 p.2 ∂γ) = wasserstein1 μ ν := by
  classical
  let μK : Measure K := μ.comap Subtype.val
  let νK : Measure K := ν.comap Subtype.val
  have hμmap : Measure.map (Subtype.val : K → X) μK = μ := by
    dsimp only [μK]
    rw [map_comap_subtypeVal hK.measurableSet, Measure.restrict_eq_self_of_ae_mem hμ]
  have hνmap : Measure.map (Subtype.val : K → X) νK = ν := by
    dsimp only [νK]
    rw [map_comap_subtypeVal hK.measurableSet, Measure.restrict_eq_self_of_ae_mem hν]
  have hmeas : Measurable (Subtype.val : K → X) := measurable_subtypeVal
  have : IsProbabilityMeasure μK := ⟨by
    have h := congrArg (fun (m : Measure X) => m univ) hμmap
    simpa only [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ] using h⟩
  have : IsProbabilityMeasure νK := ⟨by
    have h := congrArg (fun (m : Measure X) => m univ) hνmap
    simpa only [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ] using h⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨z, hz⟩ := hμ.exists
  let zK : K := ⟨z, hz⟩
  have hμd : Integrable (fun x : X => dist x z) μ := by
    rw [← hμmap, integrable_map_measure (g := fun x : X => dist x z)
      (continuous_id.dist continuous_const).aestronglyMeasurable hmeas.aemeasurable]
    exact compactFirstMoment zK μK
  have hνd : Integrable (fun x : X => dist x z) ν := by
    rw [← hνmap, integrable_map_measure (g := fun x : X => dist x z)
      (continuous_id.dist continuous_const).aestronglyMeasurable hmeas.aemeasurable]
    exact compactFirstMoment zK νK
  have hdual : wasserstein1 μK νK ≤ wasserstein1 μ ν := by
    apply csSup_le (wasserstein1_set_nonempty μK νK)
    rintro _ ⟨φ, hφ, _, _, rfl⟩
    let ψ (x : X) := if hx : x ∈ K then φ ⟨x, hx⟩ else 0
    have hψ : LipschitzOnWith 1 ψ K := by
      intro x hx y hy
      simpa [ψ, hx, hy] using hφ ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨g, hg, heg⟩ := hψ.extend_real
    have he : (fun x : K => g x) = φ :=
      funext fun x => (heg x.2).symm.trans (dite_eq_left x.2)
    have hgμ : Integrable g μ := by
      rw [← hμmap, integrable_map_measure hg.continuous.aestronglyMeasurable hmeas.aemeasurable]
      rw [Function.comp_def, he]
      exact hφ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgν : Integrable g ν := by
      rw [← hνmap, integrable_map_measure hg.continuous.aestronglyMeasurable hmeas.aemeasurable]
      rw [Function.comp_def, he]
      exact hφ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hl := le_wasserstein1 z hμd hνd hg hgμ hgν
    rwa [← hμmap, ← hνmap,
      integral_map hmeas.aemeasurable hg.continuous.aestronglyMeasurable,
      integral_map hmeas.aemeasurable hg.continuous.aestronglyMeasurable, he, hμmap, hνmap] at hl
  obtain ⟨γ, ⟨hγ₁, hγ₂⟩, hcost⟩ := exists_coupling_cost_eq_wasserstein1_compact (μ := μK) (ν := νK) zK
  let embed (p : K × K) : X × X := (p.1, p.2)
  have hE : Measurable embed := (hmeas.comp measurable_fst).prodMk (hmeas.comp measurable_snd)
  have hplan : Measure.map embed γ ∈ transportCouplings μ ν := by
    constructor
    · rw [Measure.map_map measurable_fst hE,
        show Prod.fst ∘ embed = (Subtype.val : K → X) ∘ Prod.fst from rfl,
        ← Measure.map_map hmeas measurable_fst, hγ₁, hμmap]
    · rw [Measure.map_map measurable_snd hE,
        show Prod.snd ∘ embed = (Subtype.val : K → X) ∘ Prod.snd from rfl,
        ← Measure.map_map hmeas measurable_snd, hγ₂, hνmap]
  have hC : (∫ p : X × X, dist p.1 p.2 ∂Measure.map embed γ) = wasserstein1 μK νK := by
    rw [integral_map hE.aemeasurable (continuous_fst.dist continuous_snd).aestronglyMeasurable]
    exact hcost
  refine ⟨Measure.map embed γ, hplan, le_antisymm (hC.le.trans hdual) ?_⟩
  apply (wasserstein1_le_transport z hμd hνd).trans
  exact csInf_le ⟨0, fun _ ⟨ρ, _, hρ⟩ => hρ ▸ integral_nonneg fun _ => dist_nonneg⟩
    ⟨Measure.map embed γ, hplan, rfl⟩

/-- The primal and dual costs agree for measures supported on a common compact set. -/
theorem wasserstein1_eq_transport_of_compact_support {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K) :
    wasserstein1 μ ν = wasserstein1Transport μ ν := by
  obtain ⟨z, _⟩ := hμ.exists
  have htest {ρ : Measure X} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ K) :
      Integrable (fun x => dist x z) ρ :=
    (Measure.restrict_eq_self_of_ae_mem hρ) ▸
      (continuous_id.dist continuous_const).continuousOn.integrableOn_compact hK
  apply le_antisymm (wasserstein1_le_transport z (htest hμ) (htest hν))
  obtain ⟨γ, hγ, hcost⟩ := exists_coupling_cost_eq_wasserstein1_of_compact_support hK hμ hν
  exact csInf_le ⟨0, fun _ ⟨ρ, _, hρ⟩ => hρ ▸ integral_nonneg fun _ => dist_nonneg⟩
    ⟨γ, hγ, hcost⟩

end ColdMeanField
