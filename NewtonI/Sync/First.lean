import NewtonI.Sync.Continuity
import NewtonI.Sync.Hits

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

lemma no_crossing {F G : Trial A → ℝ} (hp : 0 < R.P.s)
    (hf : Continuous (fun t => F (R.earlier t))) (hg : Continuous (fun t => G (R.earlier t)))
    (prior : ∀ t ∈ Ico 0 R.P.s, ¬(a ≤ F (R.earlier t) ∧ b ≤ G (R.earlier t)))
    (h : a < F R) : G R ≤ b := by
  have he := PrefixMass.first_two hp hf hg
    (X:=a) (Y:=b) (fun t ht ha => le_of_not_ge fun hb => prior t ht ⟨ha.le,hb⟩)
    (by rwa [R.earlier_end])
  rwa [R.earlier_end] at he

/-- All five strict inequalities are ruled out at a first local
occurrence. The adjacent-pair tree bound is kept as a separate condition. -/
theorem first_tests (hp : 0 < R.P.s) (prior : ∀ t ∈ Ico 0 R.P.s, (R.earlier t).localClear)
    (tree : ∀ e f, R.G.adj e f → R.G.w e * R.G.w f ≤ R.N^(1+R.L.deltaStar)) :
    R.G.Tests R.L := by
  refine ⟨tree,?_,?_,?_,?_,?_⟩
  · intro e f j h ht
    apply R.no_crossing (F:=fun S => S.G.wQ e j) (G:=fun S => S.G.w f) hp
      (R.c_shell_w e j) (R.c_weight f) _ ht
    exact fun t hs hh => prior t hs e f (R.adj.mp h) (.inl ⟨j,hh⟩)
  · intro e f j h hj ht
    apply R.no_crossing (F:=fun S => S.G.DQ e j) (G:=fun S => S.G.w f) hp
      (R.c_shell_d e j) (R.c_weight f) _ ht
    exact fun t hs hh => prior t hs e f (R.adj.mp h) (.inr (.inl ⟨j,hh.1,hh.2,hj⟩))
  · intro e f h hh hd
    let F := fun S : Trial A => min (S.G.w f-R.N^(1-3*R.L.sigma)) (S.G.star e-R.N^(-R.L.a/2))
    have hc : Continuous (fun t => F (R.earlier t)) :=
      ((R.c_weight f).sub continuous_const).inf
        ((R.c_dStar e MeasurableSet.univ).sub continuous_const)
    apply R.no_crossing (F:=F) (G:=fun S => S.G.R e) hp hc (R.c_spread e) _
      (lt_min (sub_pos.mpr hh) (sub_pos.mpr hd))
    intro t hs ha
    have he := le_min_iff.mp ha.1
    exact prior t hs e f (R.adj.mp h)
      (.inr (.inr (.inl ⟨sub_nonneg.mp he.1,sub_nonneg.mp he.2,ha.2⟩)))
  · intro e f h hh
    apply R.no_crossing (F:=fun S => S.G.w e) (G:=fun S => S.G.w f) hp
      (R.c_weight e) (R.c_weight f) _ hh
    exact fun t hs ha => prior t hs e f (R.adj.mp h) (.inr (.inr (.inr (.inl ha))))
  · intro e l r hl he hr hd hq hw
    obtain ⟨f,hf⟩ := R.has_neighbor e
    apply R.no_crossing (F:=fun S => (S.G.μ e).real (Icc l r))
      (G:=fun S => S.G.totalD e (Icc l r)) hp (R.c_omega _ measurableSet_Icc)
      (R.c_totalD e measurableSet_Icc) _ hw
    exact fun t hs ha => prior t hs e f hf (.inr (.inr (.inr (.inr ⟨l,r,hl,he,hr,hd,hq,ha⟩))))

end
end NewtonI.Physical.Trial
