import NewtonI.Statement.Density

/-! The limiting equation and its characteristic flow, including the sign of the convolution. -/
open Set Filter Function MeasureTheory
open scoped Classical ContDiff ENNReal Topology
namespace NewtonI.Statement
open CoulombR3.Section1 Particles Transport VP.Picard
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3200
variable {T t ε c C d : ℝ} {n k : ℕ}

def ρ (g : PhasePoint → ℝ) (x : R3) := ∫ v : R3, g (x,v)
def force (g : PhasePoint → ℝ) (x : R3) :=
  -(∫ y : R3, ρ g y • coulombK (x-y))

lemma field (B : NewtonBackground) (ht : t ∈ Icc 0 B.T) (x : R3) :
    Integrable (fun y : R3 => ρ (B.f t) y • coulombK (x-y)) ∧
    B.E t x = force (B.f t) x := by
  let g (z : PhasePoint) := B.f t z • gravity (x-z.1)
  have hi : Integrable g (volume.prod volume) := (B.hE_self t ht x).1
  have e : (fun y : R3 => ρ (B.f t) y • coulombK (x-y)) =
      fun y => -(∫ v : R3, g (y,v)) := by
    funext y
    simp only [g,gravity,smul_neg,integral_neg,neg_neg,integral_smul_const,ρ]
  refine ⟨by rw [e]; exact hi.integral_prod_left.neg,?_⟩
  rw [force,e,integral_neg,neg_neg,(B.hE_self t ht x).2]
  exact integral_prod g hi

/-- Equation (B) on the whole observation window. The derivatives in the
characteristic system are one-sided at the two endpoints. -/
structure Continuum (f₀ : PhasePoint → ℝ) (T : ℝ)
    (f : ℝ → PhasePoint → ℝ) (Φ : ℝ → PhasePoint → PhasePoint)
    (χ : PhasePoint → NewtonI.Path T) : Prop where
  initial : f 0 = f₀
  smooth : ContDiffOn ℝ ∞ (uncurry f) (Icc 0 T ×ˢ univ)
  probability : ∀ t ∈ Icc 0 T, (∀ z, 0 ≤ f t z) ∧ (∫ z, f t z) = 1
  convolution : ∀ t ∈ Icc 0 T, ∀ x : R3, Integrable (fun y => ρ (f t) y • coulombK (x-y))
  vlasov : ∀ t ∈ Ioo 0 T, ∀ z, fderiv ℝ (uncurry f) (t,z) (1,z.2,force (f t) z.1) = 0
  start : ∀ z, Φ 0 z = z
  positions : ∀ t ∈ Icc 0 T, ∀ z,
    HasDerivWithinAt (fun s => (Φ s z).1) (Φ t z).2 (Icc 0 T) t
  velocities : ∀ t ∈ Icc 0 T, ∀ z,
    HasDerivWithinAt (fun s => (Φ s z).2) (force (f t) (Φ t z).1) (Icc 0 T) t
  marginal : ∀ t ∈ Icc 0 T, MeasurePreserving (Φ t) (phaseDensity f₀) (phaseDensity (f t))
  path : ∀ z, ∀ t : Icc 0 T, χ z t = euclidean (Φ t z)
  observable : Measurable χ

lemma continuum (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) :
    Continuum I.p T I.full.f (I.ref ht hT).Φ (I.ref ht hT).path := by
  let B := I.ref ht hT
  have eq (t) (h : t ∈ Icc 0 T) : B.f t = I.full.f t := I.background_eq ht hT t h
  refine ⟨I.full_initial,(Tower.from_data I I.full I.T_pos I.full_initial).1.mono
    (Set.prod_mono (Icc_subset_Icc_right hT) (Subset.refl _)),?_,?_,?_,B.Phi_zero,
    fun _ h => B.pos_deriv h,?_,fun t h => ⟨B.hΦ_meas t,I.reference_law ht hT t h⟩,
    fun _ _ => rfl,B.path_measurable⟩
  · intro t h
    rw [← eq t h]
    exact ⟨B.hf_nonneg t h,B.density_mean h⟩
  · intro t h x
    rw [← eq t h]
    exact (field B h x).1
  · intro t h z
    have s : t ∈ Ioo 0 I.T₀ := ⟨h.1,h.2.trans_le hT⟩
    have b : t ∈ Icc 0 T := Ioo_subset_Icc_self h
    have e : force (I.full.f t) z.1 = VP.selfField I.full.f t z.1 := by
      rw [← eq t b,← (field B b z.1).2]
      exact I.field_eq ht hT t b z.1
    rw [(I.full.derivative t s z).fderiv,e]
    exact I.full.vlasov t s z
  · intro t h z
    rw [← eq t h,← (field B h _).2]
    exact B.vel_deriv h z

end
end NewtonI.Statement

