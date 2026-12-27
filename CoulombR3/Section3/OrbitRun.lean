import CoulombR3.Section3.OrbitRhs
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable {n : ℕ} {x y : State n} {a : ℝ}

/-- The same orbit is used for every prefix, including the degenerate one. -/
def run (x : State n) : ℝ → State n :=
  if h : 0 < (n:ℝ) ∧ x ∈ safe 0 then (global_classical h.1 x h.2).choose else fun _ => x

theorem run_spec (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) :
    run x 0 = x ∧ ContinuousOn (run x) (Ici 0) ∧
      ContinuousOn (fun t => rhs (run x t)) (Ici 0) ∧
      ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (run x) (rhs (run x t)) (Ici 0) t ∧
        energy (run x t) = energy x ∧ run x t ∈ safe (radius x) := by
  rw [run,dite_eq_left (show 0 < (n:ℝ) ∧ x ∈ safe 0 from ⟨hn,hx⟩)]
  exact (global_classical hn x hx).choose_spec

lemma safe_run (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) {t : ℝ} (ht : 0 ≤ t) :
    run x t ∈ safe 0 := by
  have h : 0 < radius x := div_pos (by positivity) (by linarith [en_nonneg x])
  exact fun i j ne => h.trans (((run_spec hn hx).2.2.2 t ht).2.2 i j ne)

theorem equation (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) {t : ℝ} (ht : 0 ≤ t) :
    run x t - x = ∫ u in (0:ℝ)..t, rhs (run x u) := by
  obtain ⟨z,c,r,d⟩ := run_spec hn hx
  have h : Icc 0 t ⊆ Ici (0:ℝ) := Icc_subset_Ici_self
  have e := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (c.mono h)
    (fun u hu => (d u hu.1.le).1.hasDerivAt (Ici_mem_nhds hu.1))
    (ContinuousOn.intervalIntegrable_of_Icc ht (r.mono h))).symm
  rw [z] at e
  exact e

def track (a : ℝ) (x : State n) : Path a (State n) :=
  if h : 0 < (n:ℝ) ∧ x ∈ safe 0 then
    ⟨_,continuousOn_iff_continuous_domRestrict.mp
      ((run_spec h.1 h.2).2.1.mono (show Icc 0 a ⊆ Ici (0:ℝ) from Icc_subset_Ici_self))⟩ else const _ x

lemma track_apply (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) (t : Seg a) :
    track a x t = run x t := by
  rw [track,dite_eq_left (show 0 < (n:ℝ) ∧ x ∈ safe 0 from ⟨hn,hx⟩)]
  rfl

lemma track_mem (a : ℝ) (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) :
    track a x ∈ tube (Seg a) (safe 0) := by
  intro t _
  rw [track_apply hn hx]
  exact safe_run hn hx t.property.1

theorem track_eq (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) :
    defect ha rhs (track a x) = const (Seg a) x := by
  apply ContinuousMap.ext
  intro t
  rw [defect,sub_apply,track_apply hn hx,vol_apply,const_at,sub_eq_iff_eq_add']
  rw [← sub_eq_iff_eq_add,equation hn hx t.property.1]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro r hr
  rw [at_curve ha _ (show r ∈ Icc 0 a from ⟨hr.1.le,hr.2.le.trans t.property.2⟩),
    act_apply rhs_smooth.continuousOn (track_mem a hn hx),track_apply hn hx]

end
end CoulombR3.Section3.Orbit
