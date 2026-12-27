import CoulombR3.Section3.CoordinatesDuhamel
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


variable [CompleteSpace E] [FiniteDimensional ℝ E]

def step (ha : 0 ≤ a) (A : Path a (Op E)) (t u : ℝ) : Op E :=
  (evolution ha A t).comp (back ha A u)

def kick (ha : 0 ≤ a) (A : Path a (Op E)) (t u : ℝ) : Op E :=
  if u ≤ t then step ha A t u else 0

@[simp] lemma kick_diag (ha : 0 ≤ a) (A : Path a (Op E)) (u : ℝ) (x : E) :
    kick ha A u u x = x := by
  simp [kick,step]

theorem kick_int (ha : 0 ≤ a) (A : Path a (Op E)) {f : ℝ → E}
    (hi : IntegrableOn f (Icc 0 a)) (t : ℝ) :
    IntegrableOn (fun u => kick ha A t u (f u)) (Icc 0 a) := by
  have v := on_apply (back_cont ha A).continuousOn hi
  have z := ((evolution ha A t).integrable_comp v).indicator (measurableSet_Iic (a:=t))
  apply z.congr
  filter_upwards with u
  by_cases h : u ≤ t <;> simp [Set.indicator,kick,h,step]

theorem kick_integral (ha : 0 ≤ a) (A : Path a (Op E)) {f : ℝ → E}
    (hi : IntegrableOn f (Icc 0 a)) {t : ℝ} (ht : t ∈ Icc 0 a) :
    (∫ u in Icc 0 a, kick ha A t u (f u)) = driven ha A f t := by
  have eq : (fun u => kick ha A t u (f u)) =
      (Iic t).indicator (fun u => evolution ha A t (back ha A u (f u))) := by
    funext u
    by_cases h : u ≤ t <;> simp [Set.indicator,kick,h,step]
  have set : Icc 0 a ∩ Iic t = Icc 0 t :=
    Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩) fun _ h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩
  have v := on_apply (back_cont ha A).continuousOn hi
  rw [eq,setIntegral_indicator measurableSet_Iic,set,driven,intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc,(evolution ha A t).integral_comp_comm
      (v.mono_set (Icc_subset_Icc_right ht.2))]

variable {V : Set (Fin n)}

namespace Layout
variable (L : Layout V)

def source (ha : 0 ≤ a) (A : Path a (Op (State n))) (u : ℝ) :
    State n →L[ℝ] Phases V :=
  ContinuousLinearMap.pi fun i => (L.row i).comp (kick ha A (L.anchor i) u)

theorem source_int (ha : 0 ≤ a) (A : Path a (Op (State n))) {f : ℝ → State n}
    (h : IntegrableOn f (Icc 0 a)) :
    IntegrableOn (fun u => L.source ha A u (f u)) (Icc 0 a) := by
  rw [IntegrableOn,integrable_pi_iff]
  exact fun i => (L.row i).integrable_comp (kick_int ha A h (L.anchor i))

theorem source_integral (ha : 0 ≤ a) (A : Path a (Op (State n))) {f : ℝ → State n}
    (h : IntegrableOn f (Icc 0 a)) (fit : L.Fits a) (i : V) :
    (∫ u in Icc 0 a, L.source ha A u (f u)) i = L.row i (driven ha A f (L.anchor i)) := by
  let p : Phases V →L[ℝ] PhasePoint := ContinuousLinearMap.proj i
  have b := p.integral_comp_comm (L.source_int ha A h)
  exact b.symm.trans (((L.row i).integral_comp_comm (kick_int ha A h (L.anchor i))).trans
    (congrArg (L.row i) (kick_integral ha A h ⟨le_max_right _ _,fit i⟩)))
end Layout

end
end CoulombR3.Section3.Coordinates
