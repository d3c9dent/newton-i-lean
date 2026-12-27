import CoulombR3.Section3.VolumeReference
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


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


theorem bridge_rough (hn : 3 ≤ N) (r : 1 ≤ R) (p : N⁻¹ ≤ boxScaleP0 N d) (a T : ℝ) :
    ∃ m : Measure R3, IsProbabilityMeasure m ∧ volume.withDensity (bridge N d R a T) ≤
      ENNReal.ofReal (FreePin.Z 1 (R+4)) • FreePin.ref a T (R+4) m := by
  have l := log_pos_of_three_le hn
  have h : 0 < N := by linarith
  have d₀ := boxScaleP0_pos (d:=d) h
  have r₁ : 1 ≤ R+4 := by linarith
  have g : volume.withDensity (bridge N d R a T) ≤ ENNReal.ofReal (Real.log N)⁻¹ •
      FreePin.ref a T (R+4) (FreePin.spatial (1/N) (FreePin.B (R+4))) := by
    have e := FreePin.compare (a:=a) (T:=T) (R:=R+4) (s:=1/N) (D:=(Real.log N)⁻¹)
      (E:=univ) MeasurableSet.univ id (MeasurePreserving.id volume) (bridge N d R a T)
    rw [Measure.restrict_univ,Measure.map_id] at e
    apply e
    intro j _ u
    by_cases b : j ∈ FreePin.box a T (R+4)
    · refine .inr ⟨b,?_⟩
      have z : max (1/N) ‖j.2.1‖ ≤ boxScaleP0 N d + ‖j.2.1‖ :=
        max_le (by rw [one_div]; linarith [norm_nonneg j.2.1]) (by linarith)
      have zn := reach_nn j
      have z := z.trans (add_le_add le_rfl (reach_pos j))
      simp only [id_eq,bridge,ite_eq_left b,FreePin.den,FreePin.rho]
      rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ (max (1/N) ‖j.2.1‖ ^ 3)⁻¹),
        ←ENNReal.ofReal_mul (by positivity),mul_inv,mul_inv,mul_assoc]
      have v := norm_pos_iff.mpr u
      apply ENNReal.ofReal_le_ofReal
      have w : ‖j.2.2‖ ≤ bridgeScale N d R j.2 := le_max_left ..
      have := bridgeScale_pos h d R j.2
      gcongr
    exact .inl (by simp [bridge,b])
  have s : 1/N ≤ R+4 := ((div_le_one h).mpr (by linarith)).trans r₁
  have x := normalize_ref (by linarith : 0 < R+4) (inv_nonneg.mpr l.le)
    (FreePin.spatial_bound hn zero_lt_one r₁ s) g
  rwa [mul_comm (FreePin.Z ..),inv_mul_cancel_left₀ l.ne'] at x

lemma bridge_mass (hn : 3 ≤ N) (r : 1 ≤ R) (p : N⁻¹ ≤ boxScaleP0 N d)
    (ap : 0 < a) (tp : 0 < T) :
    volume.withDensity (bridge N d R a T) univ ≤
      ENNReal.ofReal (FreePin.Z 1 (R+4) * refCost a T (R+4)) := by
  obtain ⟨m,h,g⟩ := bridge_rough hn r p a T
  refine (g univ).trans ?_
  have z : 0 ≤ FreePin.Z 1 (R+4) :=
    add_nonneg unitBallVolumeR3_nonneg (FreePin.K_nn ..)
  rw [smul_apply,smul_eq_mul,ENNReal.ofReal_mul z]
  apply mul_le_mul_right
  exact ref_mass (by linarith) ap tp m

end
end CoulombR3.Section3.TreeVolume
