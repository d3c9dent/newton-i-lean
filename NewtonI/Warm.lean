import NewtonI.Warm.Symmetries
import NewtonI.Independent

/-!
# Theorem A on the triaxial datum

The conclusion applies at the upper endpoint of the explicit time interval.
In particular the joint event has positive mass for all sufficiently large
particle counts.
-/
open Set Filter Function MeasureTheory Metric
open scoped Classical ContDiff ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Warm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Particles Statement
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3200

theorem full_window :
    let T := window datum
    0 < T ∧
    ∃ f : ℝ → PhasePoint → ℝ, ∃ Φ : ℝ → PhasePoint → PhasePoint,
    ∃ χ : PhasePoint → NewtonI.Path T,
      Continuum datum T f Φ χ ∧ FiniteObservables datum T f ∧
      (∀ k : ℕ, 1 ≤ k → FixedPaths datum χ k) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/12 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
          ∃ hn : 0 < n, ∃ G : Set (State n), MeasurableSet G ∧ SymmetricEvent G ∧
            G.Nonempty ∧ 1 - η < (sample datum n).real G ∧
            ∀ x ∈ G, OneSample datum f Φ χ c C ε hn x := by
  obtain ⟨ht,f,flow⟩ := independent_physical_phases datum compact_datum smooth
    (Eventually.of_forall nonnegative) mass
  obtain ⟨Φ,χ,h,facts,p⟩ := flow (window datum) ht le_rfl
  have fixed : ∀ k : ℕ, 1 ≤ k → FixedPaths datum χ k := by
    obtain ⟨_,_,_,_,_,_,_,u⟩ := p (1/24) (by norm_num) (by norm_num)
    exact u
  refine ⟨ht,f,Φ,χ,h,facts,fixed,?_⟩
  intro ε he hu
  obtain ⟨c,d,C,hc,hd,hC,⟨N,hN,q⟩,_⟩ := p ε he hu
  refine ⟨c,C,hc,hC,?_⟩
  intro η hη
  have cost := (polynomial_limit C hd).eventually
    (gt_mem_nhds (show (0:ℝ) < min η 1 from lt_min hη zero_lt_one))
  filter_upwards [eventually_ge_atTop N,cost] with n hn u
  obtain ⟨⟨G,g,s,m,a⟩,_⟩ := q n hn
  obtain ⟨r,t⟩ := lt_min_iff.mp u
  unfold polynomial at r t
  refine ⟨by omega,G,g,s,?_,(sub_lt_sub_left r 1).trans_le m,a⟩
  by_contra! k
  rw [k,measureReal_empty] at m
  linarith

end
end NewtonI.Warm
