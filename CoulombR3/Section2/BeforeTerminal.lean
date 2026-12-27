import CoulombR3.Section2.FanPacking
import CoulombR3.Section2.MixedJoined
open MeasureTheory Set Filter
open scoped ENNReal Interval
namespace CoulombR3.Section2
open CoulombR3.Section1

theorem lemma_2_1_separation_ae
    {Tbar T : ℝ} (hTbar : 0 < Tbar) (hTbar_le : Tbar ≤ T) (_hT1 : T ≤ 1)
    {D0 : ℝ → ℝ} (hD0_nn : ∀ t, 0 ≤ D0 t) (hD0_zero : ∀ t < 0, D0 t = 0)
    (hD0_int : IntegrableOn D0 (Icc (0 : ℝ) T) volume)
    (hfield : ∫ t in Icc (0 : ℝ) T, (t + Tbar) * D0 t ≤ 1 / 16)
    {a b : ℝ} (ha : a ∈ Icc (-Tbar) T) (hb : b ∈ Icc (-Tbar) T)
    {y y' y'' : ℝ → R3} {v : R3}
    (hy_cont : ContinuousOn y (uIcc a b))
    (hy'_cont : ContinuousOn y' (uIcc a b))
    (hy''_int : IntervalIntegrable y'' volume a b)
    (hya : y a = 0) (hy'a : y' a = v)
    (hy_ode : ∀ t ∈ uIcc a b, y t - y a = ∫ u in a..t, y' u)
    (hy'_ode : ∀ t ∈ uIcc a b, y' t - y' a = ∫ s in a..t, y'' s)
    (hbound : ∀ᵐ s ∂volume.restrict (uIcc a b), ‖y'' s‖ ≤ D0 s * ‖y s‖) :
    ‖y b - (b - a) • v‖ ≤ |b - a| * ‖v‖ / 15 := by
  classical
  let g (t : ℝ) := if ‖y'' t‖ ≤ D0 t * ‖y t‖ then y'' t else 0
  have eq : y'' =ᵐ[volume.restrict (uIcc a b)] g := by
    filter_upwards [hbound] with t ht
    exact (if_pos ht).symm
  have eq' (t) (ht : t ∈ uIcc a b) : y'' =ᵐ[volume.restrict (Ι a t)] g :=
    ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans
      (uIcc_subset_uIcc left_mem_uIcc ht)) eq
  refine lemma_2_1_separation hTbar hTbar_le _hT1 hD0_nn hD0_zero hD0_int hfield ha hb
    hy_cont hy'_cont (hy''_int.congr_ae (eq' b right_mem_uIcc)) hya hy'a hy_ode
    (fun t ht => (hy'_ode t ht).trans (intervalIntegral.integral_congr_ae_restrict (eq' t ht))) ?_
  intro t _
  unfold g
  split
  · assumption
  · rw [norm_zero]; exact mul_nonneg (hD0_nn t) (norm_nonneg _)

theorem WTest_unit_no_velocity {J : Set ℝ} {C p V : ℝ}
    (hJ : MeasurableSet J) (hp : 0 ≤ p) (X Y U W : ℝ → R3)
    (hv : ∀ t ∈ J, ‖U t - W t‖ ≤ V) :
    (∫⁻ t in J, if ‖X t - Y t‖ ≤ C*p then ENNReal.ofReal ((p^3)⁻¹) else 0) ≤
      WTest J (max C V) p 1 X U Y W := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hJ] with t ht
  unfold WIntegrand
  by_cases hh : ‖X t - Y t‖ ≤ C*p
  · simp [hh,hh.trans (mul_le_mul_of_nonneg_right (le_max_left C V) hp),
      (hv t ht).trans (le_max_right C V)]
  · simp [hh]
/-- One threshold for every entry in the finite parameter list. -/
theorem proposition_2_4_local_list (B : ExtendedBackground)
    {m : ℕ} (params : Fin m → LocalTestParams) {β γ Cstar A₀ Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hs : 0 < Cstar) (ha : 0 < A₀) (hp : 0 < Cprobe) :
    ∃ ε D d : Fin m → ℝ, (∀ i, 0 < ε i ∧ 0 < D i ∧ 0 < d i) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : Fin m,
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
        IsPhysicalSystem B.toVlasovBackground S ω s P →
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω →
        bulkTreeCondition P B.T A₀ (bulkK0 β) →
        bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega B.T B.Tbar A₀).real univ * (f.omega B.T B.Tbar A₀).real univ ≤
            P.N ^ (1 + (params i).deltaStar)) →
        NoStrictPhysicalLocalTests P (params i) B.T B.Tbar A₀ →
        Nonempty (PhysicalLocalConclusion P B (params i) A₀ (ε i) (D i) (d i)) := by
  choose ε D d h using fun i =>
    proposition_2_4_local_physical B (params i) hβ hβγ hγ hs ha hp
  choose n hn using fun i => (h i).2.2.2
  exact ⟨ε,D,d,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩,Finset.univ.sup n,
    fun _ hN i => hn i ((Finset.le_sup (Finset.mem_univ i)).trans hN)⟩
end CoulombR3.Section2
