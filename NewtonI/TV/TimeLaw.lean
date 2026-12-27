import NewtonI.TV.Marginal
import NewtonI.Laws.Weak

/-!
# Newton-I, one-time total variation
The only probabilistic error on the right is the unconditional mass
outside the symmetric event with L_N ≤ η² and lifetime greater than T.
No conditioning or independence at positive particle time occurs here.
-/
open MeasureTheory Set Filter Function
open scoped ENNReal Classical Topology
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
variable {n k : ℕ}

theorem live_product {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {A : Set (Fin k → Killed X)} (ha : MeasurableSet A) :
    (product (live P) k).real A = (product P k).real (intoLive ⁻¹' A) := by
  have he : (product P k).map intoLive = product (live P) k := product_map measurable_inl k
  rw [← he,measureReal_def,Measure.map_apply intoLive_measurable ha]
  rfl

lemma min_sqrt {x : ℝ} (hx : 0 ≤ x) : min 1 x ≤ Real.sqrt x := by
  rcases le_total x 1 with h|h
  · exact (min_le_right _ _).trans ((Real.le_sqrt hx hx).mpr (by nlinarith))
  · exact (min_le_left _ _).trans (Real.one_le_sqrt.mpr h)

namespace VP.Picard.Initial
variable (I : Initial) {t T η : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀)

def timeTarget (t : ℝ) (k : ℕ) := product (live (phaseDensity (I.full.f t))) k
include ht hT in
theorem timeTarget_prob (h : t ∈ Icc 0 T) (k : ℕ) : IsProbabilityMeasure (I.timeTarget t k) :=
  prob_product (live (I.atTime ht hT h).law) k

theorem surviving_mass (hn : 0 < n) (h : t ∈ Icc 0 T) (u : ℝ) :
    (I.surviving ht hT hn u t).real univ ≤ 1 := by
  rw [surviving,measureReal_def,Measure.map_apply (measurable_evolve hn h.1) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact prob_real_le (I.iid n) _

theorem remove_restriction (hn : 0 < n) (h : t ∈ Icc 0 T) (u : ℝ)
    (hkn : k ≤ n) {A : Set (Fin k → Killed PhasePoint)} (ha : MeasurableSet A) :
    (I.timeLaw hn h.1 hkn).real A ≤
      (I.surviving ht hT hn u t).real (Blocks.first hkn ⁻¹' (intoLive ⁻¹' A)) +
        (I.ref ht hT).loss I.μ u n := by
  let G := (I.ref ht hT).good hn u
  let E := observe t (evolve t) hkn ⁻¹' A
  let L := Blocks.first (X:=PhasePoint) hkn ⁻¹' (intoLive ⁻¹' A)
  have hm : MeasurableSet L := Blocks.first_measurable hkn (intoLive_measurable ha)
  have he : E ∩ G = evolve t ⁻¹' L ∩ G := by
    ext x
    by_cases hx : x ∈ G
    · have h' : observe t (evolve t) hkn x = intoLive (Blocks.first hkn (evolve t x)) := by
        funext i
        exact ite_eq_left (I.regular_prefix ht hT hn h u hx)
      simp only [E,L,mem_inter_iff,mem_preimage,h']
    · simp [hx]
  have hsplit := measureReal_inter_add_sdiff (μ:=I.iid n) (s:=E)
    ((I.ref ht hT).measurable_good hn u)
  have hs : (I.iid n).real E ≤ (I.iid n).real (E ∩ G) + (I.iid n).real Gᶜ :=
    hsplit.symm.le.trans (add_le_add le_rfl (measureReal_mono (fun _ hx => hx.2)))
  rw [he] at hs
  rw [timeLaw,surviving,NewtonBackground.loss,dite_eq_left hn,measureReal_def,
    Measure.map_apply (measurable_observe hn h.1 (measurable_evolve hn h.1) hkn) ha,
    measureReal_def,Measure.map_apply (measurable_evolve hn h.1) hm,
    Measure.restrict_apply (measurable_evolve hn h.1 hm)]
  exact hs

def tvConst := 1 + Real.sqrt (32 * I.costConst)
theorem tvConst_pos : 0 < I.tvConst := by unfold tvConst; positivity

theorem time_tv (hn : 0 < n) (h : t ∈ Icc 0 T)
    (hη : 0 < η) (hη' : η ≤ 1) (hnη : 1 ≤ (n:ℝ)*η)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    tv (I.timeLaw hn h.1 hkn) (I.timeTarget t k) ≤
      (I.ref ht hT).loss I.μ (η^2) n + I.tvConst * Real.sqrt (k*η) := by
  have := I.timeTarget_prob ht hT h k
  apply abs_le_of_events
  intro A ha
  let R := I.auxiliary ht hT h hη
  let D := I.atTime ht hT h
  let S := I.surviving ht hT hn (η^2) t
  let A' := intoLive ⁻¹' A
  have ha' : MeasurableSet A' := intoLive_measurable ha
  have hm := Blocks.marginal R.law (I.surviving_mass ht hT hn h _)
    I.one_le_costConst hη hnη (I.surviving_domination ht hT hn h hη hη')
    (I.surviving_symmetric ht hT hn h.1 _) hk hkn ha'
  have h1 : S.real (Blocks.first hkn ⁻¹' A') - S.real univ * (product R.law k).real A' ≤
      Real.sqrt (32*I.costConst*k*η) := (le_abs_self _).trans hm
  have h2 : S.real univ * (product R.law k).real A' ≤ (product R.law k).real A' :=
    mul_le_of_le_one_left measureReal_nonneg (I.surviving_mass ht hT hn h _)
  have h3 : (product R.law k).real A' - (product D.law k).real A' ≤ Real.sqrt (k*η) :=
    (abs_sub_le_iff.mp ((tv_ge (product D.law k) (product R.law k) ha').trans
      ((D.mix_tv Gaussian.G hη.le k).trans (min_sqrt (by positivity))))).2
  have he : (I.timeTarget t k).real A = (product D.law k).real A' := live_product D.law ha
  have h4 : (I.timeLaw hn h.1 hkn).real A ≤ S.real (Blocks.first hkn ⁻¹' A') +
      (I.ref ht hT).loss I.μ (η^2) n := I.remove_restriction ht hT hn h _ hkn ha
  have hc := I.costConst_pos
  rw [mul_assoc (32*I.costConst),Real.sqrt_mul (by positivity : 0 ≤ 32*I.costConst)] at h1
  rw [he,tvConst]
  linarith only [h1,h2,h3,h4]

end VP.Picard.Initial
end
end NewtonI
