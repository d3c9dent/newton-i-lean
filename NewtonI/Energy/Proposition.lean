import NewtonI.Energy.Powers

/-! Newton-I p:limits. The sole stochastic input from p:rates is
the labelled bound including failures. The event is explicit. -/
open Set Function MeasureTheory Filter
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.VP.Picard.Initial
open Transport Particles
noncomputable section
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4000
variable (I : Initial) {T ε d C : ℝ} {n : ℕ} (ht : 0 < T) (hT : T ≤ I.T₀)

lemma seed_eq : (I.ref ht hT).seedLaw = I.μ :=
  congrArg phaseDensity (I.background_zero ht hT)

def limitEvent (hn : 0 < n) (ε : ℝ) :=
  let B := I.ref ht hT
  B.good hn (errorLevel ε n) ∩ (I.transportEvent hn ∩ B.energyGood n (eta ε n))
def limitCost (C : ℝ) := |C| + (16 + (I.ref ht hT).extraCost)
lemma limitCost_pos (C : ℝ) : 0 < I.limitCost ht hT C :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (add_pos (by norm_num) (I.ref ht hT).extra_pos)

lemma limit_meas (hn : 0 < n) (ε : ℝ) : MeasurableSet (I.limitEvent ht hT hn ε) :=
  ((I.ref ht hT).measurable_good hn _).inter
    ((I.transport_meas hn).inter ((I.ref ht hT).energy_meas _ _))
lemma limit_symm (hn : 0 < n) (ε : ℝ) : SymmetricEvent (I.limitEvent ht hT hn ε) :=
  ((I.ref ht hT).symmetric_good hn _).inter
    ((I.transport_symm hn).inter ((I.ref ht hT).energy_symm _ _))

lemma limit_loss (hn : 0 < n) (he : 0 < ε) (hu : ε < 1/12)
    (hr : (I.ref ht hT).loss I.μ (errorLevel ε n) n ≤ polynomial C d n) :
    (I.iid n).real (I.limitEvent ht hT hn ε)ᶜ ≤ polynomial (I.limitCost ht hT C) (min d ε) n := by
  let B := I.ref ht hT
  have he' := B.energy_tail hn (eta_props he (by linarith) hn).1
  rw [I.seed_eq ht hT,eta_tail hn] at he'
  rw [NewtonBackground.loss,dite_eq_left hn] at hr
  have h₁ := hr.trans (polynomial_weaken hn (min_le_left d ε))
  have h₂ := (I.transport_prob hn).trans (polynomial_mono_rate hn (by norm_num)
    ((min_le_right d ε).trans (by linarith : ε ≤ 1/3)))
  have h₃ := he'.trans (polynomial_mono_rate hn B.extra_pos.le (min_le_right d ε))
  unfold limitEvent
  simp only [compl_inter]
  apply (measureReal_union_le _ _).trans
  apply (add_le_add h₁ ((measureReal_union_le _ _).trans (add_le_add h₂ h₃))).trans_eq
  rw [polynomial_add,polynomial_add]; rfl

lemma limit_estimates (hn : 0 < n) (he : 0 < ε) (hu : ε < 1/12)
    (hc : (I.ref ht hT).enConstant * eta ε n ≤ energyLevel ε n)
    {x : State n} (hx : x ∈ I.limitEvent ht hT hn ε) :
    let B := I.ref ht hT
    x ∈ B.good hn (errorLevel ε n) ∧ B.transportBounds hn I.supportBound x ∧
      ∀ t ∈ Icc 0 T, B.energyError t x ≤ energyLevel ε n := by
  intro B
  refine ⟨hx.1,I.empirical_bounds ht hT hn hu hx.2.1 hx.1,?_⟩
  obtain ⟨hp,hη,hl,hs⟩ := eta_props he (by linarith) hn
  have hg : x ∈ B.good hn (eta ε n ^ 2) := by rw [hs]; exact hx.1
  have hv (i) : B.f 0 (x i) ≠ 0 := by
    rw [show B.f 0 = I.p from I.background_zero ht hT]
    exact (hx.2.1.1.2 i).ne'
  exact fun _ h => (B.total_error hn hg hx.2.2 hv hp hη hl h).trans hc

theorem proposition_limits (he : 0 < ε) (hu : ε < 1/12) (hd : 0 < d)
    (hr : (I.ref ht hT).LabelRate I.μ ε C d) :
    let B := I.ref ht hT
    0 < min d ε ∧ 0 < I.limitCost ht hT C ∧ 0 < B.low ∧ 0 < B.high I.supportBound ∧
      ∀ᶠ n in atTop, ∀ hn : 0 < n,
      let A := I.limitEvent ht hT hn ε
      MeasurableSet A ∧ SymmetricEvent A ∧
      (I.iid n).real Aᶜ ≤ polynomial (I.limitCost ht hT C) (min d ε) n ∧
      ∀ x ∈ A, x ∈ B.good hn (errorLevel ε n) ∧ B.transportBounds hn I.supportBound x ∧
        ∀ t ∈ Icc 0 T, B.energyError t x ≤ energyLevel ε n := by
  intro B
  refine ⟨lt_min hd he,I.limitCost_pos ht hT C,B.low_pos,
    B.high_pos (le_add_of_nonneg_right (abs_nonneg _)),?_⟩
  filter_upwards [hr,eta_small B.enConstant he] with n h hc
  intro hn A
  exact ⟨I.limit_meas ht hT hn ε,I.limit_symm ht hT hn ε,I.limit_loss ht hT hn he hu h,
    fun _ hx => I.limit_estimates ht hT hn he hu hc hx⟩

end
end NewtonI.VP.Picard.Initial
