import CoulombR3.Section3.StartMeasures
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Start
open Section1 Section2 SimpleGraph Counting
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : ExtendedBackground}


variable {b σ ζ T d : ℝ} {P : GroupSystem n} {p : LocalTestParams}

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

structure Clear (P : GroupSystem n) (p : LocalTestParams) (T d A : ℝ) : Prop where
  weight : ∀ e f : LocalEdge P, e.Adj f → ∀ j,
    P.N^p.lam ≤ (e.omega T d A).real (e.scaleWindow j) →
    (f.omega T d A).real univ < P.N^(1-p.rho) * LocalEdge.dyadicScale j^2
  slow : ∀ e f : LocalEdge P, e.Adj f → ∀ j,
    LocalEdge.dyadicScale j ≤ P.N^(-p.sigma) →
    P.N^(-p.a) ≤ (e.dStar d).real (e.scaleWindow j) →
    (f.omega T d A).real univ < P.N^(1-p.rho) * LocalEdge.dyadicScale j^2
  spread : ∀ f : LocalEdge P, (f.omega T d A).real univ < P.N^(1-3*p.sigma)
  deflection : ∀ e f : LocalEdge P, e.Adj f →
    P.N^(1-p.rhoStar) * e.initialScale^2 ≤ (e.omega T d A).real univ →
    (f.omega T d A).real univ < P.N^p.lamStar
  interval : ∀ (e : LocalEdge P) (J : Set ℝ),
    (∑ f ∈ e.neighbors, f.localD J) < P.N^(-10*p.chi)

end
end CoulombR3.Section3.Start
