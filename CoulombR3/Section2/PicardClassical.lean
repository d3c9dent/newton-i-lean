import CoulombR3.Section2.PicardTransport
import CoulombR3.Section2.DensityWindow
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}

theorem derivative_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → PhasePoint → E} {d : ℝ → PhasePoint → PhasePoint →L[ℝ] E}
    (h : CompactJet R L T g) (hd : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (g t) (d t z) z)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ)) : ∃ M, CompactJet R M T d := by
  obtain ⟨C,hc'⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:PhasePoint) R)).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  have supp (t) (ht : t ∈ Icc 0 T) (z) (hz : d t z ≠ 0) : ‖z‖ ≤ R := by
    by_contra! hn
    have he : g t =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hn)] with y hy
      exact by_contra fun ne => (not_le.mpr hy) (h.supp t ht y ne)
    exact hz ((hd t ht z).unique ((hasFDerivAt_const (𝕜 := ℝ) (0:E) z).congr_of_eventuallyEq he))
  refine ⟨max C 0,le_max_right ..,hc,?_,supp⟩
  intro t ht z
  by_cases hz : d t z = 0
  · rw [hz,norm_zero]; exact le_max_right ..
  exact (hc' (t,z) ⟨ht,mem_closedBall_zero_iff.mpr (supp t ht z hz)⟩).trans (le_max_left ..)

structure PhaseRegular (T : ℝ) (f : ℝ → PhasePoint → ℝ) : Prop where
  diff : ∀ t ∈ Icc 0 T, ∀ z, DifferentiableAt ℝ (f t) z
  cont : ContinuousOn (fun q : ℝ × PhasePoint => fderiv ℝ (f q.1) q.2) (Icc 0 T ×ˢ univ)
  diff2 : ∀ t ∈ Icc 0 T, ∀ z, DifferentiableAt ℝ (fderiv ℝ (f t)) z
  cont2 : ContinuousOn (fun q : ℝ × PhasePoint => fderiv ℝ (fderiv ℝ (f q.1)) q.2) (Icc 0 T ×ˢ univ)

theorem Mild.classical (H : Mild p R L T f) (ht : 0 < T)
    (hn : ∀ z, 0 ≤ p z) (hp : IsProbabilityMeasure (phaseDensity p))
    (hr : PhaseRegular T f) : ∃ P : ClassicalDensity T, P.f = f := by
  let d := fun t => fderiv ℝ (f t)
  let dd := fun t => fderiv ℝ (d t)
  have hd (t) (h : t ∈ Icc 0 T) (z) : HasFDerivAt (f t) (d t z) z :=
    (hr.diff t h z).hasFDerivAt
  have hdd (t) (h : t ∈ Icc 0 T) (z) : HasFDerivAt (d t) (dd t z) z :=
    (hr.diff2 t h z).hasFDerivAt
  obtain ⟨A,hA⟩ := derivative_box H.toCompactJet hd hr.cont
  obtain ⟨B,hB⟩ := derivative_box hA hdd hr.cont2
  refine ⟨{
    f := f
    c₀ := max 1 (2*R)
    cf := max 1 (max L (max A B))
    hc₀ := le_max_left ..
    hcf := zero_lt_one.trans_le (le_max_left ..)
    fc := H.cont
    df := fun t z => (d t z).comp (transverse (vector f t z))
    derivative := fun t h => H.total h hd hr.cont
    vlasov := ?_
    phaseD := d
    phaseDeriv := hd
    derivBound := fun t h z => (hA.bd t h z).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
    nonneg := ?_
    bounded := fun t h z => (le_abs_self _).trans ((H.bd t h z).trans
      (le_max_of_le_right (le_max_left ..)))
    support := ?_
    prob := by rwa [H.initial ht.le]
    phaseC := hr.cont
    phaseDD := dd
    phaseDeriv2 := hdd
    phaseC2 := hr.cont2
    derivBound2 := fun t h z => (hB.bd t h z).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))
    },rfl⟩
  · intro t h z
    simp [transverse,vector]
  · intro t h z
    rw [H.fixed t h]
    exact hn _
  · intro t h z hz
    have he := H.supp t h z hz
    rw [Prod.norm_def,max_le_iff] at he
    exact le_max_of_le_right (by linarith [he.1,he.2])

theorem Mild.window (H : Mild p R L T f) (ht : 0 < T)
    (hn : ∀ z, 0 ≤ p z) (hp : IsProbabilityMeasure (phaseDensity p))
    (hr : PhaseRegular T f) :
    ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : PositiveData s s, B.f = f ∧ B.E = selfField f := by
  obtain ⟨P,rfl⟩ := H.classical ht hn hp hr
  exact P.has_background ht
end Picard
end
end CoulombR3.Section2.Background
