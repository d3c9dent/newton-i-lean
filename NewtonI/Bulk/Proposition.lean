import NewtonI.Bulk.Uniform

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

open Bulk
lemma distance_min (s : R.Stopped) (a : R.traceSize) (hij : i ≠ j) (ht : t ∈ R.P.J) :
    R.N^(-1-R.q.df) ≤ R.P.r i j t := by
  have h := R.inverse_bound s a (Edge.make hij) ht
  change ((R.G.path (Edge.make hij)).r t)⁻¹ ≤ _ at h
  rw [R.ordered_r hij] at h
  rw [show -1-R.q.df = -(R.q.df+1) by ring,Real.rpow_neg R.nn.le,
    Real.rpow_add_one R.nn.ne',mul_comm]
  exact (inv_anti₀ (inv_pos.mpr (R.P.rr hij ht)) h).trans_eq (inv_inv _)

lemma v_bound (x : R.Tested G C D) (i : Fin A.n) :
    bulkSupOn (fun t => ‖R.P.V i t‖) R.P.s +
      bulkTotalVariation (R.P.V i) R.P.s + R.allMass i ≤
        velocityLimit R.q.K A.H A.M G C * R.N^(R.q.df/2) := by
  have h : bulkSupOn (fun t => ‖R.P.V i t‖) R.P.s ≤ A.M + R.allMass i := by
    apply csSup_le (Set.Nonempty.image _ (show R.P.J.Nonempty from ⟨0,R.P.zero⟩))
    rintro _ ⟨t,ht,rfl⟩
    exact R.v_total i ht
  have hm : A.M ≤ A.M*R.powerMass :=
    le_mul_of_one_le_right (by linarith [A.mass]) R.powerMass_one
  change _ ≤ velocityLimit _ _ _ _ _ * R.powerMass
  unfold velocityLimit
  linarith only [h,hm,(R.total_variation i).2,R.all_mass x i]

/-- Conclusions of §3.3 for the Newtonian prefix and its frozen weights. -/
structure BulkBounds (G C : ℝ) : Prop where
  strict : ∀ i, ∀ t ∈ R.P.J, ‖R.P.smooth i (R.maskAt i) t‖ < allowance A.n R.q.γ R.q.C₁ t
  remainder : ∀ i B, R.omitSet i B → ∀ t ∈ R.P.J,
    ‖R.remainder i B t‖ ≤ allowance A.n R.q.γ R.q.C₁ t/2
  ordinary : ∀ i, ∑ j ∈ live i (R.strongSet i), R.P.I i j ≤ 2*R.absoluteCost G C
  position : ∀ i, ∀ t ∈ R.P.J,
    ‖R.P.X i t‖ ≤ positionLimit R.q.K A.H A.M A.D.B.Emax
  variation : ∀ i, BoundedVariationOn (R.P.V i) R.P.J
  velocity : ∀ i, bulkSupOn (fun t => ‖R.P.V i t‖) R.P.s +
      bulkTotalVariation (R.P.V i) R.P.s + R.allMass i ≤
        velocityLimit R.q.K A.H A.M G C * R.N^(R.q.df/2)
  distance : ∀ i j, i ≠ j → ∀ t ∈ R.P.J, R.N^(-1-R.q.df) ≤ R.P.r i j t

theorem bulk_bounds (x : R.Tested G C D) : R.BulkBounds G C :=
  ⟨fun i _ ht => R.strict_mask x i ht,fun _ _ h _ ht => R.half_remainder x h ht,
    fun i => R.weak_total x (R.strong_admissible x.s i),
    fun i _ ht => R.position x.s x.trace.1.1 i ht,fun i => (R.total_variation i).1,
    R.v_bound x,fun _ _ hij _ ht => R.distance_min x.s x.trace hij ht⟩

/-- p:bulk. All test scales refer to this same sample. The lower threshold
on n is supplied by Bulk.size_eventual and trace_eventual, and C₁ is chosen
after the probe constants by large_eventual. -/
theorem proposition_bulk (a : R.Control G) (hx : ∀ i, R.P.x i = S.Z i ω)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hp : ∀ z, Probe.Passes S R.q R.q.K (dyadicScaleList A.n R.q.γ z) C ω)
    (hs : ∀ r, Probe.Listed A.n R.q.γ r → Probe.Singles S R.q R.q.K r D)
    (hl : Large R.q.K A.H A.M G C D R.q.C₁) :
    R.BulkBounds G C :=
  R.bulk_bounds ⟨a,hc,hd,R.windows a hx hp hs,hl⟩


end
end NewtonI.Physical.Trial
