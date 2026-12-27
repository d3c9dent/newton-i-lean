import NewtonI.Start.Local
import NewtonI.Start.Cap
import NewtonI.Selection.Terminal

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

open NewtonI.Particles Physical Physical.Trial Weights Timing
variable {U : Cover.Family} {P : Trial U} {e₀ f₀ : Edge U.n}
  {i j : Fin U.n} {l : PairId U.n} {S : Ranks}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

lemma local_zero (z : P.P.s = 0) (reg : Regular F P.P.x)
    (g : Good F P.N P.P.a.A₀ b P.L.sigma P.P.x) (hb : b ≤ P.L.sigma/2)
    (l : P.P.a.A₀ * Real.log P.N ≤ P.N^(P.L.sigma/4)) : P.localClear := by
  obtain ⟨m,ρ,r,lam,star,q,_⟩ := small_parameters P.L hb
  intro e f adj hit
  have no := conflict g (physical_w z reg) adj
  haveI := (P.G.extra e).ω.finite
  have low : P.N^(-(1/3:ℝ)) ≤ P.G.Q e := by
    rw [← neg_div]
    exact (P.G.path e).scale_lower _ (P.G.path e).zero
  have push (j : ℕ) (n : ((P.G.path e).shell j).Nonempty)
      (h : P.N^(1-P.L.rho)*dyad j^2 ≤ P.G.w f) : P.N^b ≤ P.G.w f :=
    (scale_price P.one ρ m (low.trans (shells z n))).trans h
  rcases hit with ⟨j,v,w⟩|⟨j,v,w,d⟩|⟨v,_⟩|⟨v,w⟩|⟨a,c,_,_,_,_,_,_,u⟩
  · have a : ((P.G.path e).shell j).Nonempty := by
      by_contra! emp
      rw [Local.Edges.wQ,Extra.mass,emp,measureReal_empty] at v
      exact (Real.rpow_pos_of_pos P.nn _).not_ge v
    exact no ((Real.rpow_le_rpow_of_exponent_le P.one lam).trans
      (v.trans (measureReal_mono (subset_univ _)))) (push j a w)
  · have a : ((P.G.path e).shell j).Nonempty := by
      by_contra! emp
      rw [Local.Edges.DQ,Extra.dmass,emp,measureReal_empty] at v
      exact (Real.rpow_pos_of_pos P.nn _).not_ge v
    exact no (slow_price P.G.N_one q hb l ((shells z a).trans d) (P.G.QQ _).le (P.G.ww _).le
      (v.trans (initial_DQ P z e j))) (push j a w)
  · exact g.2.1 ⟨f.l,f.r,f.ne,v.trans_eq (physical_w z reg f)⟩
  · exact no ((scale_price P.one r m low).trans v)
      ((Real.rpow_le_rpow_of_exponent_le P.one star).trans w)
  rw [zero_total P z] at u
  exact (Real.rpow_pos_of_pos P.nn _).not_ge u

lemma cycle_aux (g : Good F N A b σ x) (hn : 1 ≤ N) (hw : ∀ {l}, ¬Sym2.IsDiag l → w l = W F N A x l)
    {a b' : ℝ} (ha : a ≤ 1/100) (hb : b ≤ b') (k : ℕ) (ε : ℝ) (q : Sym2 V → ℝ → ℝ) :
    ¬ Sync.Test (· ≤ ·) ⊤ q w k (N^(-a)) (N^b') ε := by
  rintro ⟨s,loop,_,_,⟨_,w⟩|⟨H,c,_,r,_,w⟩⟩
  · obtain ⟨v,p,h,rfl⟩ := loop
    have l := h.three_le_length
    exact no_walk p (by omega) h.edges_nodup g fun e t =>
      (Real.rpow_le_rpow_of_exponent_le hn hb).trans
        ((w e (List.mem_toFinset.mpr t)).trans_eq
          (hw ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet t))))
  · have d := good_degree g H (fun e he =>
      (Real.rpow_le_rpow_of_exponent_le hn (show heavy ≤ -a by unfold heavy; linarith)).trans
        ((w e he).trans_eq (hw
          ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (H.edgeSet_subset he)))))
    have u := connected_two H.coe c.coe fun v => le_trans (degree_eq _ _ _ _).le (d v)
    omega

lemma cycle_zero (z : P.P.s = 0) (reg : Regular F P.P.x)
    (g : Good F P.N P.P.a.A₀ b σ P.P.x) {a b' : ℝ}
    (ha : a ≤ 1/100) (hb : b ≤ b') (k : ℕ) (ε : ℝ) :
    ¬ Sync.Test (· ≤ ·) ⊤ P.eventQ P.eventW k (P.N^(-a)) (P.N^b') ε := by
  exact cycle_aux g P.one (event_eq z reg) ha hb k ε P.eventQ
end
end NewtonI.Start


