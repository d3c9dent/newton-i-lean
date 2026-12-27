import CoulombR3.Section3.CoordinatesControl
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


open Sync Exterior PinMoment
variable {P Q : GroupSystem n} {T : Twin P Q} {R : Rules (Fin n)}
    {D : Path (duration P Q) (Op (State n))} {L : Layout R.H.verts}
    {i : R.H.verts} {j : Fin n} {x : R3} {u t r Y α σ : ℝ} 

variable {ρ : ℝ}

def influx (R : Rules (Fin n)) (T : Twin P Q) (t : ℝ) :=
  ∑ i : R.H.verts, ∑ j ∈ Twin.outside R.H.verts, T.kE s(i.val,j) t * unitFlow R T j t

lemma influx_eq (R : Rules (Fin n)) (T : Twin P Q) :
    ∫⁻ t in common P Q, influx R T t = returned R T.kE (unitFlow R T) (duration P Q) := by
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  unfold influx Twin.outside
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ R.H.verts)) (p:=fun i => i ∈ R.H.verts)
    (fun i => by simp) (fun i => ∑ j ∈ Finset.univ.filter (fun j => j ∉ R.H.verts),
      T.kE s(i,j) t * unitFlow R T j t)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ R.H.verts
  · simp only [h,↓reduceIte,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j ∈ R.H.verts <;> simp [e]
  simp [h]

lemma kE_meas (T : Twin P Q) (e) : Measurable (T.kE e) :=
  (minimum_cost T.l.positive (by norm_num : (0:ℝ) ≤ 2) T.ha
    (Repeat.regular (labels T.size T.l.one e) T.l.zero (min_le_left ..))
    (Repeat.regular (labels T.size T.r.one e) T.r.zero (min_le_right ..))).1

variable (c : Control R T ρ)
include c

lemma Control.influx_meas : Measurable (influx R T) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact Finset.measurable_fun_sum _ (fun j _ => (kE_meas T s(i.val,j)).mul (c.meas j))

lemma Control.flux {i j : Fin n} (ht : t ∈ common P Q) :
    T.kE s(i,j) t * unitFlow R T j t ≠ ⊤ := by
  obtain ⟨_,_,b⟩ := T.limited
  exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b _ t ht)) (c.finite _ _ ht)

lemma Control.influx_int : IntegrableOn (fun t => (influx R T t).toReal) (common P Q) :=
  integrable_toReal_of_lintegral_ne_top c.influx_meas.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((influx_eq R T).trans_le c.paid))

lemma Control.influx_le : (∫ t in common P Q, (influx R T t).toReal) ≤ ρ := by
  rw [integral_toReal c.influx_meas.aemeasurable, influx_eq]
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top c.paid).trans_eq
      (ENNReal.toReal_ofReal c.nonneg)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ENNReal.sum_lt_top.mpr (fun i _ => ENNReal.sum_lt_top.mpr
    (fun j _ => lt_top_iff_ne_top.mpr (c.flux ht)))

end
end CoulombR3.Section3.Coordinates
