import NewtonI.Occupation.Passage
import NewtonI.Weights.Strict

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix CoulombR3.Section2 NewtonI.Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n} {t u U : ℝ} {i j : Fin A.n}

/-- The remaining two numerical requirements for l:weight.
Neither uses the normalization of the time weights. -/
def WeightSize (q : Settings) (H M : ℝ) (n : ℕ) :=
  Light q n ∧ 64*distCost q.K H M < q.b n^200

lemma weight_eventual (q : Settings) (H M : ℝ) {p p₁ : ℕ} (h : q.Fits p p₁) :
    ∀ᶠ n : ℕ in atTop, WeightSize q H M n := by
  filter_upwards [light_eventual q h,q.grows (64*distCost q.K H M+1),
    q.grows 1] with n hl hc hp
  have hb : q.b n ≤ q.b n^200 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 200)
  exact ⟨hl,lt_of_lt_of_le (by linarith : 64*distCost q.K H M < q.b n) hb⟩

abbrev weightSize := WeightSize R.q A.H A.M A.n

lemma strict (s : R.Stopped) (h : R.weightSize) (e : Edge A.n) :
    R.P.I e.l e.r < A.b^100*Real.sqrt ((R.G.path e).Z*R.G.w e/R.N) := by
  by_cases hb : R.P.tiny e
  · have he : R.G.Q e < 1 := (R.binary_Q hb).trans_lt A.small
    exact (R.G.path e).binary_strict (R.G.extra e) A.large (R.slow_q e he)
      ((R.binary_Q hb).trans_eq (congrArg (fun z : ℝ => z*A.b) A.scale)) ((R.tracked s hb).2.1.trans_eq (congrArg (fun z : ℝ => z*A.b^40) A.scale))
  · have hh : 64*R.Cdist < A.b^200 := by rw [R.scale]; exact h.2
    exact (R.G.path e).strict (R.G.extra e) A.bp R.dist_pos.le hh (R.distfn s h.1 hb)

structure WeightResult : Prop where
  distribution : ∀ e, ¬ R.P.tiny e → ∀ j, (R.G.path e).distBound (dyad j) R.Cdist
    ((R.G.path e).J ∩ (R.G.path e).shell j)
  measurable : ∀ e, ¬ R.P.tiny e → ∀ J : Set ℝ, MeasurableSet J → J ⊆ R.P.J →
    (∫ t in J, (R.G.path e).i t)^2 ≤ 64*R.Cdist*(∫ t in J, (R.G.path e).W t)/R.N ∧
    (∫ t in J, (R.G.path e).i t) ≤ 28803*((∫ t in J, (R.G.path e).D t)/R.N)^(1/3:ℝ)
  first : ∀ e, R.P.I e.l e.r < A.b^100*Real.sqrt ((R.G.path e).Z*R.G.w e/R.N)
  second : ∀ e, ¬ R.P.tiny e → R.P.I e.l e.r < A.b^100*R.G.Q e

theorem lemma_weight (s : R.Stopped) (h : R.weightSize) : R.WeightResult := by
  refine ⟨fun _ hb => R.distfn s h.1 hb,?_,R.strict s h,fun _ => R.incident_strict s⟩
  intro e hb J hJ sub
  exact ⟨(R.G.path e).square R.dist_pos.le (R.distfn s h.1 hb) hJ sub,
    (R.G.path e).cube (τ:=R.G.τ e) (fun _ hd => R.tail s hb hd) hJ sub⟩

end
end NewtonI.Physical.Trial
