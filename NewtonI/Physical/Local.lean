import NewtonI.Physical.Uniform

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
namespace Trial
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t : ℝ}

def neighborhood (e : Edge A.n) :=
  {u : ℝ | |u-R.G.τ e| ≤ R.G.H R.L/4}

lemma clipped (e f : Edge A.n) :
    R.G.D f (R.neighborhood e) = R.G.D f (R.G.window R.L e) := by
  have he : R.neighborhood e ∩ (R.G.path f).J = R.G.window R.L e ∩ (R.G.path f).J := by
    ext u
    change (|u - R.G.τ e| ≤ R.G.H R.L/4 ∧ u ∈ R.P.J) ↔
      (u ∈ Icc (max (-R.P.a.a) (R.G.τ e-R.G.H R.L/4))
        (min A.T (R.G.τ e+R.G.H R.L/4)) ∧ u ∈ R.P.J)
    rw [abs_le,mem_Icc,mem_Icc,max_le_iff,le_min_iff]
    constructor
    · rintro ⟨⟨hl,hu⟩,h⟩
      exact ⟨⟨⟨(neg_nonpos.mpr R.P.a.back.le).trans h.1,by linarith⟩,
        (R.P.full h).2,by linarith⟩,h⟩
    · rintro ⟨⟨⟨_,hl⟩,_,hu⟩,h⟩
      exact ⟨⟨by linarith,by linarith⟩,h⟩
  rw [Edges.D,Edges.D,he]

theorem window (s : R.Stopped) (ha : R.G.angle R.L e)
    (hq : R.N^(-(1/3:ℝ)+R.L.nu) ≤ R.G.Q e) :
    R.G.h e ≤ R.N^(-3*R.L.nu+R.L.chi) ∧
    R.G.totalD e (R.neighborhood e) ≤ R.N^(-10*R.L.chi) := by
  obtain ⟨hh,_,hd⟩ := R.G.angular_window R.L (R.sizes s) s.tests ha hq
  refine ⟨hh,?_⟩
  simp_rw [Edges.totalD,R.clipped]
  exact hd

/-- All three parts of p:local, for the actual enhanced weights of a
regular attractive prefix and a specified member of the finite ν-list. -/
structure LocalResult : Prop where
  large : ∀ e, R.N^(2*R.L.lam) ≤ R.G.w e → R.G.isolated R.L e
  classes : ∀ e, R.G.isolated R.L e ∨ R.G.star e ≤ R.N^(-R.L.a/2) ∨ R.G.recent R.L e
  primitive : ∀ e, R.N^(7/10:ℝ) < R.G.w e → ∀ t ∈ R.P.J, ‖R.P.g e.l e.r t‖ ≤ R.N^(-(3/10:ℝ))
  angle : IsMatching R.G.adj {e | R.G.angle R.L e}
  neighbors : ∀ e, R.G.angle R.L e → ∀ f, R.G.adj e f → R.G.w f ≤ R.N^R.L.lamStar
  window : ∀ e, R.G.angle R.L e → R.N^(-(1/3:ℝ)+R.L.nu) ≤ R.G.Q e →
    R.G.h e ≤ R.N^(-3*R.L.nu+R.L.chi) ∧ R.G.totalD e (R.neighborhood e) ≤ R.N^(-10*R.L.chi)
  occurrence : ∀ e J, R.N^(-(1/3:ℝ)+R.L.nu) ≤ R.G.Q e →
    R.G.testLevel R.L e ≤ (R.G.μ e).real J →
    R.G.isolated R.L e ∧ R.G.h e ≤ R.N^(-3*R.L.nu+3*R.L.chi) ∧
      ∃ x ∈ J, |x-R.G.τ e| ≤ R.G.H R.L/10
  matching : IsMatching R.G.adj {e | R.G.fuse R.L e}
  fusion : ∀ e, R.G.fuse R.L e → R.G.isolated R.L e ∧
    R.N^(1/3-5*R.L.nu) ≤ R.G.w e ∧ R.G.w e ≤ R.N^(1/3+3*R.L.nu) ∧
    R.G.star e ≤ R.N^(3*R.L.nu)*R.K^3 ∧
    R.N^(-3*R.L.nu)/R.K ≤ R.G.h e ∧ R.N^(-3*R.L.nu) ≤ R.G.θ e ∧
    ∀ f, R.G.adj e f → R.G.w f ≤ R.N^(1/3-R.L.rho/2)

theorem proposition_local (s : R.Stopped) : R.LocalResult := by
  obtain ⟨ha,hb,_⟩ := R.G.classification R.L R.ready.sizes.1 s.tests
  have hu := R.sizes s
  obtain ⟨hn,hm,_⟩ := R.G.angular R.L hu s.tests
  exact ⟨ha,hb,fun _ => R.heavy s,hm,hn,fun _ => R.window s,
    fun _ _ => R.G.occurrence R.L hu s.tests,R.G.fuse_matching R.L hu s.tests,
    fun _ => R.G.fusion R.L hu s.tests⟩

end Trial

end
end NewtonI.Physical
