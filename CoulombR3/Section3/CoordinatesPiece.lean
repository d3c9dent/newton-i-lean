import CoulombR3.Section3.CoordinatesArc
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

lemma arc (a1 : a ≤ 1) (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) (c : 0 ≤ C) (b : 0 ≤ Y)
    (i : IntegrableOn W (Icc 0 a)) (j : IntegrableOn F (Icc 0 a))
    (l : ContinuousOn k (Icc 0 a)) (m : ∀ v ∈ Icc 0 a, 0 ≤ k v)
    (wx : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, X v - X u = ∫ r in u..v, W r)
    (zero : X s = 0) (start : W s = 0)
    (force : ∀ v ∈ Icc 0 a, ‖F v‖ ≤ k v * ‖X v‖)
    (rest : ∀ v, v = s ∨ between s t v → ‖W v - ∫ r in s..v, F r‖ ≤ Y)
    (mass : (∫ v in Icc 0 a, |v-s| * k v) ≤ C) :
    ‖X t‖ ≤ gain C * Y * |t-s| := by
  refine arc_position (wx _ hs _ ht) zero ?_
  intro v hv ne
  have hx := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hv)
  have part := uIcc_subset_Icc hs hx
  have len : |v-s| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hs.1,hs.2]
  refine arc_velocity len c b (i.mono_set part).intervalIntegrable (j.mono_set part).intervalIntegrable
    (l.integrableOn_Icc.mono_set part).intervalIntegrable (fun _ h => m _ (part h))
    (fun _ h _ g => wx _ (part h) _ (part g)) zero start (fun _ h => force _ (part h))
    (fun _ h => rest _ (nearer hv ne h)) ?_
  exact (setIntegral_mono_set (ContinuousOn.mul (by fun_prop) l |>.integrableOn_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc (fun v h => mul_nonneg (abs_nonneg _) (m v h)))
    (Eventually.of_forall part)).trans mass

lemma cost_on {S : Set ℝ} (h : uIcc s t ⊆ S) (ms : MeasurableSet S)
    {f : ℝ → E} (i : IntegrableOn f S) (j : IntegrableOn k S)
    (b : ∀ v ∈ S, ‖f v‖ ≤ k v) :
    ‖∫ v in s..t, f v‖ ≤ ∫ v in S, k v := by
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  exact (setIntegral_mono_set i.norm (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (uIoc_subset_uIcc.trans h))).trans
    (setIntegral_mono_on i.norm j ms b)

lemma within_window {p : LocalTestParams} {n : ℕ} (hs : s ∈ Icc 0 a)
    (ht : t ∈ PinMoment.window p n a s) : uIcc s t ⊆ PinMoment.window p n a s := by
  intro v hv
  refine ⟨uIcc_subset_Icc hs ht.1 hv,?_⟩
  have l : |t-s| ≤ PinMoment.hν p n / 8 := ht.2
  change |v-s| ≤ _
  rw [abs_le] at l ⊢
  rcases mem_uIcc.mp hv with c|c <;> constructor <;> linarith [c.1,c.2]

end
end CoulombR3.Section3.Coordinates
