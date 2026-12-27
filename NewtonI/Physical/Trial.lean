import NewtonI.Physical.Ready

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

open CoulombR3.Section2 Prefix Passage Local

structure Trial (A : Cover.Family) where
  q : Settings
  P : Prefix A
  init : P.Initial
  scale : A.b = q.b A.n
  ready : q.Ready A.T A.H A.M A.D.B.L0 P.a (profilePower A) A.p A.n

namespace Trial
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t : ℝ}

abbrev G := R.P.graph R.init R.q.c R.q.D
abbrev L := R.q.test
abbrev C := R.q.C (profilePower A) A.n
abbrev K := Edges.common R.C
abbrev M := R.q.M₀ A.T A.n
abbrev F := R.q.F A.n
abbrev δ := R.q.δ A.n
abbrev ε := R.q.e A.n
abbrev N := R.G.N

/-- Subset of the controlled-prefix tests used for p:local.
No binary separation or aggregate-depth conclusion is assumed here. -/
structure Stopped : Prop where
  tests : R.G.Tests R.L
  stars : Mask.Star R.G.w R.q.K
  smooth : ∀ i, ∀ t ∈ R.P.J,
    ‖R.P.smooth i (Mask.ξ R.G.w R.F i) t‖ ≤ allowance A.n R.q.γ R.q.C₁ t
  impulse : ∀ e, R.P.I e.l e.r ≤ A.b^100*Real.sqrt ((R.G.path e).Z*R.G.w e/R.N)
  incident : ∀ e, ¬ R.P.tiny e → R.P.I e.l e.r ≤ A.b^100*R.G.Q e
  depth : ∀ e, ¬ R.P.tiny e → (R.G.path e).φ (R.G.w e) * R.G.θ e ≤ R.N^R.q.df

lemma adj : R.G.adj e f ↔ e.Adj f := Edge.mem
lemma nn : 0 < R.N := R.G.nn
lemma one : 1 ≤ R.N := R.G.N_one.le
lemma high : 120 ≤ R.C := R.ready.geom
lemma large : 2 ≤ R.C := by linarith [R.high]
lemma cost : Costs R.L R.N A.b R.M R.q.K := by rw [R.scale]; exact R.ready.costs
lemma small : R.ε/A.S ≤ A.δ := by
  have h := R.ready.tube
  rw [← R.scale,← A.scale] at h
  exact h
lemma eps : 0 < R.ε := Real.rpow_pos_of_pos R.nn _
lemma scale_lower : 1 ≤ R.F := Real.one_le_rpow R.one R.q.bp.le
lemma slow_q (e : Edge A.n) (h : R.G.Q e < 1) : (R.G.path e).r 0 ≤ R.G.Q e :=
  R.P.Q_lower_r e.ne h

lemma mask (s : R.Stopped) : R.P.MaskStop R.G.w R.F R.M R.q.K :=
  ⟨Real.rpow_pos_of_pos R.nn _,R.ready.tree,s.stars,
    fun i _ ht => (s.smooth i _ ht).trans
      (allowance_mono R.P.sample R.q.cost.le R.q.γ (R.P.full ht).2),s.impulse⟩

lemma binary_Q (hb : R.P.tiny e) : R.G.Q e ≤ A.S*A.b := (R.P.small e.ne).mp hb
lemma binary_fuse (hb : R.P.tiny e) : R.G.fuse R.L e := by
  apply (R.binary_Q hb).trans
  apply (mul_le_mul_of_nonneg_left (R.scale.le.trans R.ready.fuse) A.D.hs.le).trans_eq
  rw [A.scale,Pair.scale,neg_div]
  exact (Real.rpow_add R.nn _ _).symm

lemma binary_start (hb : R.P.tiny e) :
    R.N^(1/3-5*R.L.nu) ≤ R.G.w e := by
  have he := R.binary_fuse hb
  exact (R.G.fuse_start R.L R.ready.sizes.2.1 (R.slow_q e (R.G.fuse_Q R.L he)) he).trans
    (R.G.extra e).start_le

lemma binary_isolated (s : R.Stopped) (hb : R.P.tiny e) : R.G.isolated R.L e :=
  (R.G.classification R.L R.ready.sizes.1 s.tests).1 e
    ((Real.rpow_le_rpow_of_exponent_le R.one (Edges.nu_gap R.L).le).trans (R.binary_start hb))

lemma binary_neighbors (s : R.Stopped) (hb : R.P.tiny e) :
    ∀ f, R.G.adj e f → R.G.w f ≤ R.N^R.L.lamStar :=
  fun f h => s.tests.deflection e f h
    ((R.G.fuse_deflect R.L (R.binary_fuse hb)).trans_le (R.binary_start hb))

end Trial

end
end NewtonI.Physical
