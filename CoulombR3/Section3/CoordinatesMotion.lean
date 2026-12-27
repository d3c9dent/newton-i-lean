import CoulombR3.Section3.CoordinatesPair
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


variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

def Dynamic (A : Path a (Op (State n))) := ∀ t x i, pos i (A t x) = vel i x

lemma Dynamic.stage (d : Dynamic A) (g : Force a V) (r : ℝ) :
    Dynamic (stage A (boost g) r) := by
  intro t x i
  change pos i (A t x + r • (boost g t x)) = _
  rw [map_add,d,map_smul]
  have e : pos i (boost g t x) = 0 := by
    let val := ContinuousLinearMap.apply ℝ (State n) x
    change pos i (val (∑ j, rowForce j (g j t))) = 0
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    change (fire j (g j t x) i).1 = 0
    rw [fire_apply]
  rw [e,smul_zero,add_zero]

lemma Dynamic.system (W : Path a (Network n)) :
    Dynamic (⟨fun t => system (W t),system_cont.comp W.continuous⟩ : Path a (Op (State n))) :=
  fun _ _ _ => rfl

namespace Layout
variable {u : ℝ} {i : V} {x : R3}

lemma law (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (hu : u ∈ Icc 0 a)
    (i : V) (x : R3) {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) :
    L.column ha A u i x t - L.column ha A u i x s =
      (impulse (fire i x) t u - impulse (fire i x) s u) +
      ∫ v in s..t, curve ha A v (L.column ha A u i x v) := by
  have w := on_apply (cont_curve ha A).continuousOn (L.green_int_time ha A u (fire i x))
  have e (r) (h : r ∈ Icc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mpr
      (w.mono_set (Icc_subset_Icc_right h.2))
  unfold column
  rw [L.green_eq ha A _ ht hu,L.green_eq ha A _ hs hu,←
    intervalIntegral.integral_interval_sub_left (e t ht) (e s hs)]
  abel

lemma part (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (u : ℝ) (i : V) (x : R3)
    {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) :
    IntervalIntegrable (fun v => curve ha A v (L.column ha A u i x v)) volume s t := by
  have w := on_apply (cont_curve ha A).continuousOn (L.green_int_time ha A u (fire i x))
  exact (w.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable

lemma velocity_law (d : Dynamic A) (hu : L.off a u)
    (ha : 0 ≤ a) (i : V) (x : R3) (j : Fin n)
    {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) :
    pos j (L.column ha A u i x t) - pos j (L.column ha A u i x s) =
      ∫ v in s..t, vel j (L.column ha A u i x v) := by
  have p (v : ℝ) : pos j (impulse (fire i x) v u) = 0 := by
    unfold impulse
    split
    · change (fire i x j).1 = 0
      rw [fire_apply]
    · exact map_zero _
  rw [← map_sub,L.law ha A (Ioo_subset_Icc_self hu.1) i x hs ht,map_add,map_sub,p,p,
    sub_zero,zero_add,← (pos j).intervalIntegral_comp_comm (L.part ha A u i x hs ht)]
  exact intervalIntegral.integral_congr fun _ _ => d _ _ _

lemma Bound.travel (b : L.Bound ha A Y) (d : Dynamic A)
    (hu : L.off a u) (hx : ‖x‖ ≤ 1) (i j : V) {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) :
    ‖pos j (L.column ha A u i x t) - pos j (L.column ha A u i x s)‖ ≤ Y*|t-s| := by
  rw [velocity_law d hu ha i x j hs ht]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  exact (norm_snd_le _).trans (b.2 u hu i x hx r
    ((uIcc_subset_Icc hs ht) (uIoc_subset_uIcc hr)) j)
end Layout

end
end CoulombR3.Section3.Coordinates
