import NewtonI.Laws.Errors

/-! Lipschitz transport of the whole characteristic in the Euclidean
path norm, uniformly on the closed observation interval. -/
open Set MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t : ℝ}

def pathLip := 2 * Real.exp (max 1 B.L0 * B.T)
lemma pathLip_pos : 0 < B.pathLip := by unfold pathLip; positivity

theorem phase_lip (ht : t ∈ Icc 0 B.T) (x y : PhasePoint) :
    ‖B.Φ t x - B.Φ t y‖ ≤ Real.exp (max 1 B.L0 * B.T) * ‖x-y‖ := by
  have ha : (0:ℝ) ≤ 0 := le_rfl
  have h₀ := VP.zero_mem B ha
  have ht' : t ∈ Icc (-(0:ℝ)) B.T := by simpa
  rw [← VP.forward B ha ht,← VP.forward B ha ht,VP.psi_eq B ha h₀ ht',VP.psi_eq B ha h₀ ht']
  have hh := (VP.flow B ha h₀).phase_lipschitz h₀ (zero_le_one.trans (le_max_left ..))
    (VP.integrable B ha) (fun t _ => VP.lip B t) x y t ht'
  rw [sub_zero,abs_of_nonneg ht.1,mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (zero_le_one.trans (le_max_left ..)))) (norm_nonneg _))

theorem phase_dist (ht : t ∈ Icc 0 B.T) (x y : PhasePoint) :
    dist (euclidean (B.Φ t x)) (euclidean (B.Φ t y)) ≤ B.pathLip*‖x-y‖ := by
  apply (euclidean_le_phaseError _ _).trans
  have hh := B.phase_lip ht x y
  rw [pathLip,mul_assoc,two_mul,phaseError]
  exact add_le_add ((norm_fst_le (B.Φ t x - B.Φ t y)).trans hh)
    ((norm_snd_le (B.Φ t x - B.Φ t y)).trans hh)

theorem path_dist (x y : PhasePoint) :
    dist (B.path x) (B.path y) ≤ B.pathLip*‖x-y‖ :=
  (ContinuousMap.dist_le (mul_nonneg B.pathLip_pos.le (norm_nonneg _))).mpr
    (fun t => B.phase_dist t.property x y)

theorem time_error {n : ℕ} (hn : 0 < n) {x : Particles.State n} (hx : x ∈ Particles.domain B.T)
    (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    dist (euclidean (Particles.evolve t x i)) (euclidean (B.Φ t (x i))) ≤ B.err hn x i := by
  let u : Icc 0 B.T := ⟨t,ht⟩
  have hh := (ContinuousMap.dist_le (B.err_nonneg hn x i)).mp (B.dist_le_error hn x i) u
  rw [Particles.paths,Particles.path_eval hn i hx u] at hh
  exact hh

end
end NewtonI.NewtonBackground
