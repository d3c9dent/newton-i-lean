import CoulombR3.Section3.CoordinatesFeedback
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {s t u : ℝ} {k : ℝ → ℝ} {X W F : ℝ → R3} {C Y : ℝ}

def gain (C : ℝ) := 1+C*Real.exp C

theorem arc_velocity
    (h : |t-s| ≤ 1) (c : 0 ≤ C) (b : 0 ≤ Y)
    (i : IntervalIntegrable W volume s t) (j : IntervalIntegrable F volume s t)
    (l : IntervalIntegrable k volume s t) (m : ∀ v ∈ uIcc s t, 0 ≤ k v)
    (wx : ∀ u ∈ uIcc s t, ∀ v ∈ uIcc s t, X v - X u = ∫ r in u..v, W r)
    (zero : X s = 0) (start : W s = 0)
    (force : ∀ v ∈ uIcc s t, ‖F v‖ ≤ k v * ‖X v‖)
    (rest : ∀ v ∈ uIcc s t, ‖W v - ∫ r in s..v, F r‖ ≤ Y)
    (mass : (∫ v in uIcc s t, |v-s| * k v) ≤ C) : ‖W t‖ ≤ gain C * Y := by
  let g := fun v => W v - ∫ r in s..v, F r
  have w (v) : W v = W s + (g v - g s) + ∫ r in s..v, F r := by
    unfold g; simp
  have e (v) (hv : v ∈ uIcc s t) : ‖W s‖ + ‖g v - g s‖ ≤ Y := by
    simpa [g,start] using rest v hv
  rcases le_total s t with d|d
  · rw [uIcc_of_le d] at m wx force e mass
    have len := (le_abs_self (t-s)).trans h
    have a := (first_moment_estimate_forward d len c b i j l m wx (fun v _ => w v)
      force e).1 (by rwa [intervalIntegral.integral_of_le d,← integral_Icc_eq_integral_Ioc])
    simpa [zero,gain] using a.1 t ⟨d,le_rfl⟩
  rw [uIcc_of_ge d] at m wx force e mass
  have len := (le_abs_self (s-t)).trans ((abs_sub_comm s t).trans_le h)
  have a := (first_moment_estimate_backward d len c b i.symm j.symm l.symm m wx
    (fun v _ => w v) force e).1 (by rwa [intervalIntegral.integral_of_le d,← integral_Icc_eq_integral_Ioc])
  simpa [zero,gain] using a.1 t ⟨le_rfl,d⟩

def between (s t u : ℝ) := min s t < u ∧ u < max s t

lemma nearer {v : ℝ} (hv : v ∈ Set.uIoc s t) (ne : v ≠ t) {r} (hr : r ∈ uIcc s v) :
    r = s ∨ between s t r := by
  simp only [Set.uIoc,uIcc,mem_Ioc,mem_Icc,between,min_def,max_def] at *
  split_ifs at * <;> grind

lemma arc_position
    (w : X t - X s = ∫ v in s..t, W v) (zero : X s = 0)
    (h : ∀ v ∈ Set.uIoc s t, v ≠ t → ‖W v‖ ≤ Y) :
    ‖X t‖ ≤ Y * |t-s| := by
  rw [zero,sub_zero] at w
  rw [w]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [show ∀ᵐ v : ℝ ∂volume, v ≠ t from ae_iff.mpr (by simp)] with v ne hv
  exact h v hv ne

end
end CoulombR3.Section3.Coordinates
