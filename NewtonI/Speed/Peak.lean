import NewtonI.Speed.Regular

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

lemma relative (s : R.Stopped) (h : R.passing e) (ht : t ∈ R.P.J) :
    ‖R.P.v e.l e.r t‖ ≤ tidal A + 2*(R.arc s h).fall t := by
  rw [← R.P.ug]
  exact ((R.arc s h).velocity ht).trans (add_le_add
    (mul_le_of_le_one_right (tidal_nn A) (R.arc s h).Q_one) le_rfl)

lemma by_fall (s : R.Stopped) (h : R.deep e) (hi : e.touch i) (ht : t ∈ R.P.J) :
    ‖R.P.V i t‖ ≤ R.Cvel-4+(R.arc s h.1).fall t := by
  rw [← R.vel_cost]
  linarith only [R.by_center s h hi ht,R.relative s h.1 ht,tidal_nn A,
    Nat.cast_nonneg (α:=ℝ) R.q.K]

lemma max_fall (s : R.Stopped) (h : R.passing e) (ht : t ∈ R.P.J) :
    (R.arc s h).fall t ≤ Real.sqrt (R.G.θ e)*R.G.Q e := by
  have hf := (R.arc s h).fall_max ht
  rw [R.arc_Q,R.arc_theta] at hf
  exact hf

lemma depth_b (s : R.Stopped) (h : R.passing e) : Real.sqrt (R.G.θ e) ≤ A.b :=
  (Real.sqrt_le_iff.mpr ⟨A.bp.le,(R.penetration s h).trans
    ((Real.rpow_le_rpow_of_exponent_le R.one R.q.shallow).trans
      (R.scale.ge.trans (le_self_pow₀ A.b1 (by decide))))⟩)

lemma speed_b (s : R.Stopped) (l : R.light) (i : Fin A.n) (ht : t ∈ R.P.J) :
    ‖R.P.V i t‖ ≤ R.Cvel+A.b := by
  by_cases h : R.calm i
  · exact (R.calm_speed s l h ht).trans (le_add_of_nonneg_right A.bp.le)
  unfold calm at h
  push Not at h
  obtain ⟨e,hi,h⟩ := h
  refine (R.by_fall s h hi ht).trans (add_le_add (sub_le_self _ (by norm_num)) ?_)
  exact (R.max_fall s h.1 ht).trans ((mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (R.arc_Q s h.1 ▸ (R.arc s h.1).Q_one)).trans (R.depth_b s h.1))

lemma slow_peak (s : R.Stopped) (h : R.deep e) (hi : e.touch i)
    (hq : R.G.Q e ≤ R.N^(-R.q.c)) (ht : t ∈ R.P.J) : ‖R.P.V i t‖ ≤ R.Cvel := by
  have h₁ : A.b*R.N^(-R.q.c) ≤ 1 := by
    rw [R.scale]
    change R.N^R.q.κ * R.N^(-R.q.c) ≤ 1
    rw [← Real.rpow_add R.nn]
    exact Real.rpow_le_one_of_one_le_of_nonpos R.one (by linarith [R.q.hk,R.q.hc])
  have h₂ := (R.max_fall s h.1 ht).trans ((mul_le_mul (R.depth_b s h.1)
    hq (R.G.QQ e).le A.bp.le).trans h₁)
  linarith only [R.by_fall s h hi ht,h₂]

lemma spill (s : R.Stopped) (h : R.deep e) (hi : e.touch i) (ht : t ∈ R.P.J)
    (hd : R.N⁻¹ ≤ |t-R.G.τ e|) : ‖R.P.V i t‖ ≤ R.Cvel := by
  linarith only [R.by_fall s h hi ht,(R.arc s h.1).spike ht hd]

/-- A single exceptional pair and a single window per label (eq. spike). -/
theorem spike (s : R.Stopped) (l : R.light) (i : Fin A.n) :
    (∀ t ∈ R.P.J, ‖R.P.V i t‖ ≤ R.Cvel) ∨
    ∃ e : Edge A.n, e.touch i ∧ R.deep e ∧ R.N^(-R.q.c) ≤ R.G.Q e ∧
      (∀ f, f.touch i → R.deep f → e = f) ∧
      ∀ t ∈ R.P.J, (R.N⁻¹ ≤ |t-R.G.τ e| → ‖R.P.V i t‖ ≤ R.Cvel) ∧
        ‖R.P.V i t‖ ≤ R.Cvel+Real.sqrt (R.G.θ e) ∧
        (0 < |t-R.G.τ e| → ‖R.P.V i t‖ ≤ R.Cvel+4*Pair.scale A.n*|t-R.G.τ e|^((-1:ℝ)/3)) := by
  by_cases h : R.calm i
  · exact .inl fun _ => R.calm_speed s l h
  unfold calm at h
  push Not at h
  obtain ⟨e,hi,h⟩ := h
  rcases le_total (R.G.Q e) (R.N^(-R.q.c)) with hq|hq
  · exact .inl fun _ => R.slow_peak s h hi hq
  right
  refine ⟨e,hi,h,hq,fun _ hf hh => R.matching_deep s h hh hi hf,fun t ht =>
    ⟨R.spill s h hi ht,?_,fun hd => ?_⟩⟩
  · exact (R.by_fall s h hi ht).trans (add_le_add (sub_le_self _ (by norm_num))
      ((R.max_fall s h.1 ht).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        ((R.G.path e).scale_upper _ (R.G.path e).zero))))
  · exact (R.by_fall s h hi ht).trans (add_le_add (sub_le_self _ (by norm_num))
      ((R.arc s h.1).travel ht hd))

end
end NewtonI.Physical.Trial
