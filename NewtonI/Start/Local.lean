import NewtonI.Start.Stamp
import NewtonI.Sync.Hits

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

lemma scale_price {ρ Q : ℝ} (hn : 1 ≤ N) (r : ρ ≤ 1/10) (hb : b ≤ 1/10)
    (h : N^(-(1/3:ℝ)) ≤ Q) : N^b ≤ N^(1-ρ) * Q^2 := by
  have np : 0 < N := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : 0 ≤ N^(1-ρ)))
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le hn
  push_cast; linarith

lemma slow_price {a Q w : ℝ} (hn : 1 < N) 
    (ab : a ≤ σ/4) (hb : b ≤ σ/2)
    (h : A*Real.log N ≤ N^(σ/4)) (q : Q ≤ N^(-σ)) (qp : 0 ≤ Q) (wp : 0 ≤ w)
    (low : N^(-a) ≤ A * Real.log N * w * Q) : N^b ≤ w := by
  have np : 0 < N := by linarith
  by_contra! l
  have eq : N^(σ/4) * N^b * N^(-σ) ≤ N^(-a) := by
    rw [← Real.rpow_add np,← Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    linarith
  have t : A * Real.log N * w * Q < N^(σ/4) * N^b * N^(-σ) :=
    lt_of_le_of_lt (mul_le_mul (mul_le_mul h le_rfl wp (by positivity)) q qp (by positivity))
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left l (by positivity)) (by positivity))
  exact t.not_ge (eq.trans low)

lemma small_parameters (p : LocalTestParams) (hb : b ≤ p.sigma/2) :
    b ≤ 1/10 ∧ p.rho ≤ 1/10 ∧ p.rhoStar ≤ 1/10 ∧
    b ≤ p.lam ∧ b ≤ p.lamStar ∧ p.a ≤ p.sigma/4 ∧ p.sigma ≤ 1/10 := by
  have a := p.hlam_lt
  have b' := p.hlamStar_lt
  norm_num at a b'
  simp only [LocalTestParams.sigma,LocalTestParams.rho,LocalTestParams.rhoStar, LocalTestParams.a] at hb ⊢
  have h := p.hlam_pos
  have u := p.hlamStar_lo
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma shells {v : Weights.Pulse} (z : v.s = 0) {j : ℕ} (u : (v.shell j).Nonempty) :
    v.Q ≤ dyad j := by
  obtain ⟨x,_,q⟩ := u
  have p : v.clip x = 0 := le_antisymm ((v.clip_mem x).2.trans_eq z) (v.clip_mem x).1
  rwa [p] at q

lemma initial_DQ (P : Trial U) (z : P.P.s = 0) (e : Edge U.n) (j : ℕ) :
    P.G.DQ e j ≤ P.P.a.A₀ * Real.log P.N * P.G.w e * P.G.Q e := by
  let v := P.G.path e
  haveI := v.dStar.finite
  refine (measureReal_mono (subset_univ (v.shell j)) (μ:=v.dStar.μ)).trans_eq ?_
  change v.dStar.mass = v.Z * P.G.w e * v.Q
  rw [mass_origin v.dStar v.dd (show v.s = 0 from z),raw_start z]
  change v.start * v.Q = v.Z * (v.start/v.Z) * v.Q
  rw [mul_div_cancel₀ _ v.ZZ.ne']

lemma zero_total (P : Trial U) (z : P.P.s = 0) (e : Edge U.n) (J : Set ℝ) :
    P.G.totalD e J = 0 := by
  refine Finset.sum_eq_zero (fun f _ => ?_)
  unfold Local.Edges.D
  have t : volume ((P.G.path f).J) = 0 := by
    change volume (Icc (0:ℝ) P.P.s) = 0
    simp [z]
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_right t),integral_zero_measure]

lemma conflict (hg : Good F P.N A b σ P.P.x) (hw : ∀ e, P.G.w e = W F P.N A P.P.x (key e))
    (h : e₀.Adj f₀) (u : P.N^b ≤ P.G.w e₀) (v : P.N^b ≤ P.G.w f₀) : False := by
  obtain ⟨ne,i,a,d⟩ := Edge.adj_iff.mp h
  have near (e : Edge U.n) (w : e.touch i) (t : P.N^b ≤ P.G.w e) :
      ∃ j, high F P.N A b P.P.x i j ∧ key e = s(i,j) := by
    rw [hw] at t
    rcases w with rfl|rfl
    · exact ⟨_,⟨e.ne,t⟩,rfl⟩
    exact ⟨_,⟨e.ne.symm,by rw [Sym2.eq_swap];exact t⟩,Sym2.eq_swap⟩
  obtain ⟨j,m,m₁⟩ := near _ a u
  obtain ⟨k,y,y₁⟩ := near _ d v
  exact hg.1 ⟨i,j,k,fun t => ne (key_injective (m₁.trans (by rw [t,y₁]))),m,y⟩

end
end NewtonI.Start

