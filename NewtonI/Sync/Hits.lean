import NewtonI.Sync.Graph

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

/-- The non-strict local tests (W,D,R,P,I), for one member of the
finite ν-list. The last test is independent of the auxiliary neighbour. -/
def localHit (e f : Edge A.n) :=
  (∃ j, R.N^R.L.lam ≤ R.G.wQ e j ∧ R.N^(1-R.L.rho)*dyad j^2 ≤ R.G.w f) ∨
  (∃ j, R.N^(-R.L.a) ≤ R.G.DQ e j ∧ R.N^(1-R.L.rho)*dyad j^2 ≤ R.G.w f ∧
    dyad j ≤ R.N^(-R.L.sigma)) ∨
  (R.N^(1-3*R.L.sigma) ≤ R.G.w f ∧ R.N^(-R.L.a/2) ≤ R.G.star e ∧
    R.N^(-(1/1000:ℝ)) ≤ R.G.R e) ∨
  (R.N^(1-R.L.rhoStar)*R.G.Q e^2 ≤ R.G.w e ∧ R.N^R.L.lamStar ≤ R.G.w f) ∨
  (∃ a b, -R.P.a.a ≤ a ∧ a ≤ b ∧ b ≤ A.T ∧ b-a ≤ R.G.H R.L ∧
    R.N^(-(1/3:ℝ)+R.L.nu) ≤ R.G.Q e ∧ R.G.testLevel R.L e ≤ (R.G.μ e).real (Icc a b) ∧
    R.N^(-10*R.L.chi) ≤ R.G.totalD e (Icc a b))

def localClear := ∀ e f : Edge A.n, e.Adj f → ¬R.localHit e f

include R in
lemma has_neighbor (e : Edge A.n) : ∃ f, e.Adj f := by
  have h : ({e.l,e.r} : Finset (Fin A.n)).card < (Finset.univ : Finset (Fin A.n)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_insert_le ..) (by simp;exact R.thre)
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp at hi
  exact ⟨Edge.make (Ne.symm hi.1),by simpa only [Edge.mk_eq] using Edge.adjacent e.ne (Ne.symm hi.1) (Ne.symm hi.2)⟩

lemma local_large (hit : R.localHit e f) : 1 ≤ R.G.w e ∨ 1 ≤ R.G.w f := by
  have l := R.L.hlam_lt
  norm_num at l
  let := (R.G.extra e).ω.finite
  rcases hit with ⟨j,h,_⟩|⟨j,h,hf,_⟩|⟨h,_⟩|⟨_,h⟩|⟨a,b,_,_,_,_,_,h,_⟩
  · exact .inl ((Real.one_le_rpow R.one R.L.hlam_pos.le).trans
      (h.trans (measureReal_mono (subset_univ _))))
  · have hs : ((R.G.path e).shell j).Nonempty := by
      by_contra! he
      rw [Local.Edges.DQ,Extra.dmass,he,measureReal_empty] at h
      exact (Real.rpow_pos_of_pos R.G.nn _).not_ge h
    obtain ⟨t,ht⟩ := hs
    have hu : R.N^(-(1/3:ℝ)) ≤ dyad j := by
      rw [← neg_div]
      exact ((R.G.path e).scale_lower _ ((R.G.path e).clip_mem t)).trans ht.2
    have h' : 0 ≤ 1-R.L.rho + 2*(-(1/3:ℝ)) := by
      unfold LocalTestParams.rho LocalTestParams.sigma
      linarith
    have hh := Real.one_le_rpow R.one h'
    rw [Real.rpow_add R.nn,mul_comm (2:ℝ),Real.rpow_mul R.nn.le,Real.rpow_two] at hh
    exact .inr (hh.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_pos_of_pos R.nn _).le hu 2)
      (Real.rpow_pos_of_pos R.nn _).le).trans hf))
  · exact .inr ((Real.one_le_rpow R.one (by unfold LocalTestParams.sigma;linarith)).trans h)
  · exact .inr ((Real.one_le_rpow R.one (by linarith [R.L.hlam_pos,R.L.hlamStar_lo])).trans h)
  · exact .inl ((Real.one_le_rpow R.one (by linarith [R.L.hlam_pos] : 0 ≤ 2*R.L.lam)).trans
      ((R.G.threshold_large R.L e).trans (h.trans (measureReal_mono (subset_univ _)))))

end
end NewtonI.Physical.Trial
