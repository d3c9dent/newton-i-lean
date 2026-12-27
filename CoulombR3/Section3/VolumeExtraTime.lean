import CoulombR3.Section3.VolumeTime
import CoulombR3.Section2.DStarDensity
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {P : GroupSystem n} {τ : State n → ℝ}

def dTime (a : ℝ) (τ : State n → ℝ) (i j : Fin n) (y : State n) :=
  let z := y i-y j
  pulseTimeMeasure (τ y) (band n a z) ((n:ℝ)*‖z.1‖^2*scale n z)⁻¹
    (fun t => ((n:ℝ)*‖(samplePin i j (y,t)).2.1‖^3)⁻¹)

lemma dTime_eq (h : Physical P) (u : P.t₁ ≤ 1) (a : ℝ)
    (e : τ (history P 0) = P.t₁) (i j : Fin n) :
    dTime a τ i j (history P 0) = P.pulseDStarMeasure i j a := by
  simp only [dTime,pulseTimeMeasure,GroupSystem.pulseDStarMeasure,e,← h.size]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
  simp only [samplePin,motion_true h u t m.2,max_eq_left m.1.le]
  rfl

lemma star_le (h : Physical P) (a : ExtendedBackground) {A : ℝ} (ap : 0 < A)
    (p : 3 ≤ P.N) (e : LocalEdge P) :
    e.dStar a.Tbar ≤ ENNReal.ofReal (A*Real.log P.N) • e.omega a.T a.Tbar A := by
  refine (e.dStar_dom h.zero a.hT a.hTbar ap p).trans ?_
  have m : (e.omega a.T a.Tbar A).withDensity (fun t => ENNReal.ofReal (e.hatQ t)) ≤
      e.omega a.T a.Tbar A := by
    apply le_trans (b:=(e.omega a.T a.Tbar A).withDensity (fun _ => 1))
    · apply withDensity_mono
      filter_upwards with t
      exact ENNReal.ofReal_le_one.mpr (min_le_left ..)
    rw [withDensity_const,one_smul]
  intro U
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_right
  exact m U

lemma mass_swap (P : GroupSystem n) (i j : Fin n) (T a A : ℝ) :
    P.pulseWeightMeasure i j T a A = P.pulseWeightMeasure j i T a A := by
  have e : P.pulseWeightDensity i j T = P.pulseWeightDensity j i T := by
    funext t
    rw [GroupSystem.pulseWeightDensity,GroupSystem.pulseWeightDensity,
      P.r_symm i j,P.qScale_symm i j]
  rw [GroupSystem.pulseWeightMeasure,GroupSystem.pulseWeightMeasure,e,
    GroupSystem.pulseInitialWindow,GroupSystem.pulseInitialWindow,P.r_symm i j,P.qScale_symm i j]

lemma d_swap (P : GroupSystem n) (i j : Fin n) (a : ℝ) :
    P.pulseDStarMeasure i j a = P.pulseDStarMeasure j i a := by
  rw [GroupSystem.pulseDStarMeasure,GroupSystem.pulseDStarMeasure,
    GroupSystem.pulseInitialWindow,GroupSystem.pulseInitialWindow,P.r_symm i j,P.qScale_symm i j]

lemma star_pair (h : Physical P) (a : ExtendedBackground) {A : ℝ} (ap : 0 < A)
    (p : 3 ≤ P.N) {i j : Fin n} (ne : i ≠ j) :
    P.pulseDStarMeasure i j a.Tbar ≤
      ENNReal.ofReal (A*Real.log P.N) • P.pulseWeightMeasure i j a.T a.Tbar A ∧
    P.pulseDStarMeasure i j a.Tbar univ ≠ ⊤ ∧ P.pulseWeightMeasure i j a.T a.Tbar A univ ≠ ⊤ := by
  have go (i j : Fin n) (l : i < j) :
      P.pulseDStarMeasure i j a.Tbar ≤
        ENNReal.ofReal (A*Real.log P.N) • P.pulseWeightMeasure i j a.T a.Tbar A ∧
      P.pulseDStarMeasure i j a.Tbar univ ≠ ⊤ ∧ P.pulseWeightMeasure i j a.T a.Tbar A univ ≠ ⊤ := by
    let e : LocalEdge P := ⟨(i,j),l,by rw [h.one],l.ne⟩
    exact ⟨star_le h a ap p e,e.dStar_finite h.zero,e.omega_finite h.zero a.hT p⟩
  rcases lt_or_gt_of_ne ne with l|l
  · exact go i j l
  rw [d_swap P i j,mass_swap P i j]
  exact go j i l

end
end CoulombR3.Section3.TreeVolume
