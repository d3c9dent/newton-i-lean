import CoulombR3.Section3.OrbitFundamental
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

def reverse (n : ℕ) : State n →ₗ[ℝ] State n where
  toFun x i := ((x i).1,-(x i).2)
  map_add' := by intro x y; funext i; simp [add_comm]
  map_smul' := by intro r x; funext i; simp

theorem trace_system (A : Network n) : LinearMap.trace ℝ (State n) (system A).toLinearMap = 0 := by
  let S := (system A).toLinearMap
  let R := reverse n
  have h : R*R = LinearMap.id := by
    apply LinearMap.ext
    intro z
    funext i
    simp [R,reverse]
  have m : R*S*R = -S := by
    apply LinearMap.ext
    intro z
    funext i
    change ((system A (R z) i).1,-(system A (R z) i).2) = -(system A z i)
    simp [R,reverse,system_at,diff]
  have e := LinearMap.trace_mul_comm ℝ (R*S) R
  rw [m,← mul_assoc R R,h,show LinearMap.id * S = S from rfl,map_neg] at e
  change LinearMap.trace ℝ (State n) S = 0
  linarith

theorem liouville (ha : 0 ≤ a) (A : Path a (Op E)) [CompleteSpace E] [FiniteDimensional ℝ E]
    (h : ∀ t, LinearMap.trace ℝ E (A t).toLinearMap = 0) (t : Seg a) :
    (kernel ha A t).det = 1 := by
  have d := (fundamental ha A).det_of_trace (Module.finBasis ℝ E) ha
    (fun v => by rw [← LinearMap.trace_eq_matrix_trace]; exact h _) t t.property
  simpa only [evolution,projIcc_of_mem ha t.property] using d

theorem coeff_det (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0)
    (hy : y ∈ safe 0) (t : Seg a) :
    (kernel ha (coeff a hn hx hy) t).det = 1 :=
  liouville ha _ (fun r => by rw [coeff_val]; exact trace_system _) t

theorem run_sub (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0)
    (hy : y ∈ safe 0) (t : Seg a) :
    run x t - run y t = kernel ha (coeff a hn hx hy) t (x-y) := by
  rw [← track_apply hn hx t,← track_apply hn hy t,← sub_apply,track_sub ha hn hx hy]
  rfl

theorem det_inj [FiniteDimensional ℝ E] (L : Op E) (h : L.det ≠ 0) : Injective L :=
  (LinearMap.equivOfDetNeZero L.toLinearMap h).injective

theorem run_inj (hn : 0 < (n:ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    InjOn (fun x : State n => run x t) (safe 0) := by
  intro x hx y hy eq
  let r : Seg t := ⟨t,ht,le_rfl⟩
  have h := run_sub ht hn hx hy r
  change run x t = run y t at eq
  rw [show run x r = run y r from eq,sub_self] at h
  apply sub_eq_zero.mp
  apply det_inj (kernel ht (coeff t hn hx hy) r) ((coeff_det ht hn hx hy r).trans_ne one_ne_zero)
  rw [← h,map_zero]

theorem fixed_det (hn : 0 < (n:ℝ)) (hx : x ∈ safe 0) {t : ℝ} (ht : 0 ≤ t) :
    (fderiv ℝ (fun z => run z t) x).det = 1 := by
  rw [(smooth_fixed ht hn hx ⟨ht,le_rfl⟩).2.fderiv, coeff_det]

end
end CoulombR3.Section3.Orbit
