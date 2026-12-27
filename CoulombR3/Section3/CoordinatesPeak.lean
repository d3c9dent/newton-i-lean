import CoulombR3.Section3.CoordinatesColumns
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

def mass (ha : 0 ≤ a) (g : Force a V) (z : ℝ → State n) (t : ℝ) :=
  ∑ j, ‖curve ha (g j) t (z t)‖

lemma mass_int (ha : 0 ≤ a) (g : Force a V) {z : ℝ → State n}
    (i : IntegrableOn z (Icc 0 a)) : IntegrableOn (mass ha g z) (Icc 0 a) :=
  integrable_finsetSum _ (fun j _ => (on_apply (cont_curve ha (g j)).continuousOn i).norm)

namespace Layout
variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))} {Y : ℝ}

lemma Bound.mono (h : L.Bound ha A Y) {Z} (e : Y ≤ Z) : L.Bound ha A Z :=
  ⟨h.1.trans e,fun u hu i x hx t ht j => (h.2 u hu i x hx t ht j).trans e⟩

def peak (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) :=
  sInf {Y | L.Bound ha A Y}

lemma Bound.peak_le (h : L.Bound ha A Y) : L.peak ha A ≤ Y :=
  csInf_le ⟨0,fun _ hb => hb.1⟩ h

theorem peak_bound (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (fit : L.Fits a) :
    L.Bound ha A (L.peak ha A) := by
  have e : {Y | L.Bound ha A Y}.Nonempty := L.any_bound ha A fit
  exact ⟨le_csInf e (fun _ hb => hb.1),
    fun u hu i x hx t ht j => le_csInf e (fun _ h => h.2 u hu i x hx t ht j)⟩

lemma Bound.unit (h : L.Bound ha A Y) {u t : ℝ} (hu : L.off a u) (ht : t ∈ Icc 0 a)
    (i : V) (x : R3) (j : V) :
    ‖L.column ha A u i x t j‖ ≤ Y*‖x‖ := by
  let p : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj j.val
  let D := p.comp ((L.green ha A t u).comp (fire i))
  have k : ‖D‖ ≤ Y := ContinuousLinearMap.opNorm_le_of_unit_norm h.1
    (fun v hv => h.2 u hu i v hv.le t ht j)
  exact D.le_of_opNorm_le k x

lemma Bound.point (h : L.Bound ha A Y) {v t : ℝ} (hv : L.off a v) (ht : t ∈ Icc 0 a)
    (g : Force a V) (z : ℝ → State n) (j : V) {r : ℝ} (hr : |r| ≤ 1) :
    ‖L.green ha A t v (r • curve ha (boost g) v (z v)) j‖ ≤ Y * mass ha g z v := by
  rw [boost_apply,map_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hr).trans
  let p : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj j.val
  let Q := p.comp (L.green ha A t v)
  change ‖Q _‖ ≤ _
  rw [map_sum,mass,Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => h.unit hv ht i _ j))

theorem Bound.superposition (h : L.Bound ha A Y) (g : Force a V) {z : ℝ → State n}
    (i : IntegrableOn z (Icc 0 a)) {t : ℝ} (ht : t ∈ Icc 0 a) (j : V) {r : ℝ} (hr : |r| ≤ 1) :
    ‖(∫ v in Icc 0 a, L.green ha A t v (r • curve ha (boost g) v (z v))) j‖ ≤
      Y * ∫ v in Icc 0 a, mass ha g z v := by
  let p : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj j.val
  have m := L.green_int ha A ((on_apply (cont_curve ha (boost g)).continuousOn i).smul r) t
  have eq := p.integral_comp_comm m
  rw [← integral_const_mul]
  refine (le_of_eq (congrArg norm eq.symm)).trans ?_
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (p.integrable_comp m).norm ((mass_int ha g i).const_mul Y)
  filter_upwards [L.off_ae] with v hv
  exact h.point hv ht g z j hr
end Layout

end
end CoulombR3.Section3.Coordinates
