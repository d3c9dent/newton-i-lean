import NewtonI.Descent.Batch

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t : ℝ}
open Timing SimpleGraph CoulombR3.Section3.Coordinates
open NewtonI.Coordinates
variable {S : Finset (Edge A.n)} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {Q D T : S → ℝ} {I : NewtonBackground}

/-- An event for a fixed list of clocks, integrated against the original
i.i.d. law. The determinant is charged once for the whole set. -/
theorem visit_law (I : NewtonBackground) (s : Separate S)
    (u : Tuned bg ch Mp C₀ A.n) (hm : Matches bg A A.n)
    (hd : 0 ≤ d) (window : SparseWindow bg d (pinParam bg 0).chi A.n)
    (sz : (S.card:ℝ) ≤ d * Real.log A.n)
    {U : Set (State A.n)} (meas : MeasurableSet U)
    (realize : ∀ x ∈ U, ∃ R : Trial A, ∃ a : PrefixOK R ch C₀,
      R.P.x = x ∧ Visit R a.stop S Q D T) :
    product I.seedLaw A.n U ≤ cap I ^ (2*S.card) *
      (2 * ∏ e : S, volume (tile bg (A.n:ℝ)⁻¹ (Q e) (D e))) := by
  have size : ((graph S).edgeSet.ncard:ℝ) ≤ d*Real.log A.n := by rwa [graph_size]
  rw [← vertex_count s]
  apply sample_chart I meas (fun b => Coordinates.observe b (clocks s T))
    (fun b => face b (graph S) fun R => NewtonI.Coordinates.Descent R ch C₀ (graph S) (clocks s T))
    (fun b => p_deep_observe u hm hd window size b (clocks s T))
  · intro b x hx
    obtain ⟨R,a,eq,v⟩ := realize _ hx
    exact ⟨R,visit_descent s a v,eq⟩
  intro b
  let Z := fun e : S => tile bg (A.n:ℝ)⁻¹ (Q e) (D e)
  have z : MeasurableSet (Set.pi univ Z) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => target_meas ..)
  rw [← volume_pi_pi Z,← (read_preserves s).measure_preimage z.nullMeasurableSet]
  apply measure_mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨R,a,eq,v⟩ := realize _ hx
  exact visit_hit s hm a.stop v b x eq

end
end NewtonI.Descent
