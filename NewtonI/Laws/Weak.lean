import NewtonI.Laws.WeakTest

/-! Newton-I, §9.3. The path part of p:tv from convergence of the symmetric
label error. This implication needs no quantitative rate and is separate
from the finite-N singularity theorem. -/
open MeasureTheory Set Filter Function
open scoped Classical ENNReal Topology BoundedContinuousFunction
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

namespace NewtonBackground
variable (B : NewtonBackground) (P : Measure PhasePoint) [IsProbabilityMeasure P]

def loss (u : ℝ) (n : ℕ) :=
  if hn : 0 < n then (product P n).real (B.good hn u)ᶜ else 1

def pathFailure (k : ℕ) (r : ℝ) (n : ℕ) :=
  if h : 0 < n ∧ k ≤ n then (product P n).real (B.badPaths h.1 h.2 r) else 1

theorem fixed_paths {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hu0 : Tendsto u atTop (𝓝 0)) (he : Tendsto (fun n => B.loss P (u n) n) atTop (𝓝 0))
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (B.pathFailure P k r) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => B.loss P (u n) n + (k:ℝ) * u n / r^2) atTop (𝓝 0) := by
    simpa using he.add ((hu0.const_mul (k:ℝ)).div_const (r^2))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop k] with n hn hk
    rw [pathFailure,dite_eq_left (show 0 < n ∧ k ≤ n from ⟨hn,hk⟩)]
    exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop k,hu] with n hn hk h
    rw [pathFailure,dite_eq_left (show 0 < n ∧ k ≤ n from ⟨hn,hk⟩),
      loss,dite_eq_left (show 0 < n from hn)]
    exact B.badPaths_bound hn P h hr hk

def independentPaths {k n : ℕ} (hk : k ≤ n) (x : State n) (i : Fin k) :=
  B.path (x (i.castLE hk))

lemma independentPaths_measurable {k n : ℕ} (hk : k ≤ n) :
    Measurable (B.independentPaths hk) :=
  Measurable.of_eval fun i => B.path_measurable.comp (measurable_pi_apply (i.castLE hk))

theorem original_coupling {k n : ℕ} (hk : k ≤ n) :
    (product P n).map (intoLive ∘ B.independentPaths hk) =
      product (live (P.map B.path)) k := by
  have h := product_project P (Fin.castLE_injective hk)
  have := prob_image (μ:=P) B.path_measurable
  rw [← Measure.map_map intoLive_measurable (B.independentPaths_measurable hk)]
  have he : (product P n).map (B.independentPaths hk) = product (P.map B.path) k := by
    change (product P n).map ((fun z : State k => fun i => B.path (z i)) ∘
      (fun x i => x (i.castLE hk))) = _
    have hm : Measurable (fun z : State k => fun i => B.path (z i)) :=
      Measurable.of_eval fun i => B.path_measurable.comp (measurable_pi_apply i)
    rw [← Measure.map_map hm h.measurable,h.map_eq,product_map B.path_measurable]
  rw [he]
  exact product_map measurable_inl k

/-- For n < max(1,k) only, extend by a fixed law so the sequence has
a single index type. This choice does not affect any limit. -/
def pathSequence (k n : ℕ) : ProbabilityMeasure (Fin k → Killed (Path B.T)) :=
  if h : 0 < n ∧ k ≤ n then
    ⟨(product P n).map (observe B.T (paths h.1 B.T) h.2),
      prob_image (measurable_observe h.1 B.hT.le (paths_measurable h.1 B.hT.le) h.2)⟩
  else ⟨B.referenceLaw k,B.referenceLaw_prob _⟩

def target (k : ℕ) : ProbabilityMeasure (Fin k → Killed (Path B.T)) :=
  ⟨B.referenceLaw k,B.referenceLaw_prob _⟩

theorem weak_paths (hp : P.map B.path = B.pathMeasure) (k : ℕ)
    {K : Set (Path B.T)} (hc : IsCompact K) (ha : ∀ᵐ x ∂P, B.path x ∈ K)
    (h : ∀ r > 0, Tendsto (B.pathFailure P k r) atTop (𝓝 0)) :
    Tendsto (B.pathSequence P k) atTop (𝓝 (B.target k)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let Z := {q : Fin k → Path B.T | ∀ i, q i ∈ K}
  have hz : IsCompact Z := isCompact_pi_infinite (fun _ => hc)
  obtain ⟨r,hr,htest⟩ := compact_test hz (φ.continuous.comp intoLive_continuous) (half_pos hε)
  have hlim : Tendsto (fun n => ε / 2 + (2 * ‖φ‖)*B.pathFailure P k r n)
      atTop (𝓝 (ε / 2)) := by
    simpa using (((h r hr).const_mul (2*‖φ‖)).const_add (ε/2))
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop k,
    hlim.eventually (gt_mem_nhds (half_lt_self hε))] with n hn hk hb
  have hv : 0 < n ∧ k ≤ n := ⟨hn,hk⟩
  have he : (product P n).map (intoLive ∘ B.independentPaths hk) =
      (B.target k : Measure (Fin k → Killed (Path B.T))) := by
    rw [B.original_coupling P hk,hp]
    rfl
  apply lt_of_le_of_lt _ hb
  have hseq : (B.pathSequence P k n : Measure (Fin k → Killed (Path B.T))) =
      (product P n).map (observe B.T (paths hv.1 B.T) hv.2) := by
    unfold pathSequence
    erw [dite_eq_left hv]
    rfl
  rw [hseq,← he,pathFailure,dite_eq_left hv]
  let f := observe B.T (paths hv.1 B.T) hk
  have hf : Measurable f := measurable_observe hv.1 B.hT.le (paths_measurable hv.1 B.hT.le) hk
  have hg := intoLive_measurable.comp (B.independentPaths_measurable hk)
  refine integral_gap hf hg φ (B.badPaths_measurable hv.1 hk r) (half_pos hε).le ?_
  have ha' (i : Fin k) : ∀ᵐ x ∂product P n, B.independentPaths hk x i ∈ K :=
    (product_eval P (i.castLE hk)).quasiMeasurePreserving.ae ha
  filter_upwards [eventually_all.mpr ha'] with x hx hbad
  have hd : x ∈ domain B.T := by
    by_contra h'
    exact hbad (Or.inl h')
  let y := fun i : Fin k => paths hv.1 B.T x (i.castLE hk)
  have hy : f x = intoLive y := by
    funext i
    exact ite_eq_left hd
  rw [hy]
  apply htest (B.independentPaths hk x) hx y
  exact (dist_pi_lt_iff hr).mpr fun i => lt_of_not_ge fun hge => hbad (Or.inr ⟨i,hge⟩)

end NewtonBackground

namespace VP.Picard.Initial
variable (I : Initial) {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀)

theorem ref_continuous : Continuous (I.ref ht hT).path := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h := (I.positiveData ht hT).solution.joint
  exact euclidean.continuous.comp (h.comp
    ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst))

theorem reference_compact :
    ∃ K : Set (Path T), IsCompact K ∧ ∀ᵐ x ∂I.μ, (I.ref ht hT).path x ∈ K := by
  refine ⟨(I.ref ht hT).path '' tsupport I.p,
    I.compact.isCompact.image (I.ref_continuous ht hT),?_⟩
  filter_upwards [I.ae_positive] with x hx
  exact mem_image_of_mem _ (subset_tsupport _ (ne_of_gt hx))

theorem path_convergence {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hu0 : Tendsto u atTop (𝓝 0))
    (he : Tendsto (fun n => (I.ref ht hT).loss I.μ (u n) n) atTop (𝓝 0)) (k : ℕ) :
    (∀ r > 0, Tendsto ((I.ref ht hT).pathFailure I.μ k r) atTop (𝓝 0)) ∧
    Tendsto ((I.ref ht hT).pathSequence I.μ k) atTop (𝓝 ((I.ref ht hT).target k)) := by
  obtain ⟨K,hc,ha⟩ := I.reference_compact ht hT
  have h := fun r (hr : 0 < r) => (I.ref ht hT).fixed_paths I.μ hu hu0 he k hr
  exact ⟨h,(I.ref ht hT).weak_paths I.μ (I.ref_pathMeasure ht hT).symm k hc ha h⟩

end VP.Picard.Initial
end
end NewtonI
