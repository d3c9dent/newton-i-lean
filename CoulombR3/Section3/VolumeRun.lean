import CoulombR3.Section3.CoordinatesLayout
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


variable {P : GroupSystem n}

def clip (t : ℝ) : Seg 1 := ⟨min (max t 0) 1, le_min (le_max_right ..) zero_le_one,min_le_right ..⟩

def motion (a : State n × ℝ) :=
  (Prod.fst ⁻¹' (safe 0 : Set (State n))).piecewise
    (fun z : State n × ℝ => track 1 z.1 (clip z.2)) (fun _ => 0) a

lemma motion_meas (p : 0 < (n:ℝ)) : Measurable (motion (n:=n)) := by
  have m : Continuous clip := Continuous.subtype_mk (by fun_prop) _
  have t : ContinuousOn (track 1) (safe 0 : Set (State n)) :=
    fun _ h => (smooth_track zero_le_one p h).1.continuousAt.continuousWithinAt
  exact ((t.comp continuousOn_fst (mapsTo_preimage _ _)).eval
    (m.comp continuous_snd).continuousOn).measurable_piecewise continuousOn_const
      ((open_safe 0).measurableSet.preimage measurable_fst)

lemma motion_true (h : Physical P) (u : P.t₁ ≤ 1) (t : ℝ) (a : t ≤ P.t₁) :
    motion (history P 0,t) = history P (max t 0) := by
  have m : max t 0 ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le a h.nn⟩
  rw [motion,piecewise_eq_of_mem _ _ _ (show (history P 0,t) ∈ Prod.fst ⁻¹' (safe 0 : Set (State n))
    from h.initial),track_apply h.positive h.initial,h.realized m]
  change run _ (min (max t 0) 1) = _
  rw [min_eq_left (m.2.trans u)]

end
end CoulombR3.Section3.TreeVolume
