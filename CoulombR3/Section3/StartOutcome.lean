import CoulombR3.Section3.StartLocal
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

def barrier (p : LocalTestParams) (b : ℝ) := min b (p.sigma/2)

structure Outcome (F : ExtendedBackground) (p : LocalTestParams) (A b δ : ℝ)
    (k : ℕ) (x : Fin n → Pt) : Prop where
  regular : Regular F x
  good : Good F n A (barrier p b) p.sigma x
  clear : ∀ P : GroupSystem n, P.N = n → P.t₁ = 0 → snap P = x →
    ∀ T d : ℝ, 0 < d → Clear P p T d A
  cycles : ∀ (G : SimpleGraph (Fin n)) (q : Sym2 (Fin n) → ℝ → ℝ)
    (j : ℕ) (a b' ε : ℝ), a ≤ 1/100 → b ≤ b' →
    ¬ Sync.Test (· ≤ ·) G q (W F n A x) j ((n:ℝ)^(-a)) ((n:ℝ)^b') ε
  ranks : ∀ (G : SimpleGraph (Fin n)) (m : ℕ) (c B ζ ν : ℝ) (K g : ℕ),
    ζ ≤ 1/100 → ν ≤ 1/100 → 200 ≤ K → g ≤ k →
    Z G m ((n:ℝ)^ζ) c B (Real.log n) (W F n A x) (special n ν x) g <
      (n:ℝ)^rankThreshold K δ g

lemma outcome {δ : ℝ} {x : Fin n → Pt} (hn : 1 < (n:ℝ))
    (ha : 0 < A) (hd : δ ≤ 1/10) (l : A*Real.log n ≤ (n:ℝ)^(p.sigma/4))
    (a : A*Real.log n ≤ (n:ℝ)^(1/20:ℝ))
    (reg : Regular F x) (hg : Good F n A (barrier p b) p.sigma x) (low : x ∉ largeSum F n k A δ) :
    Outcome F p A b δ k x := by
  refine ⟨reg,hg,?_,?_,?_⟩
  · intro P np t e T d hp
    have v : 1 < P.N := np.symm ▸ hn
    apply local_clear (F:=F) (b:=barrier p b) t v hp ha
    · rw [e]; exact reg
    · rw [np,e]; exact hg
    · exact min_le_right _ _
    · rw [np]; exact l
  · intro G q j a b' ε ah bh
    exact no_cycle hg hn.le G q j ah ((min_le_left _ _).trans bh) ε
  intro G m c B ζ ν K g hz hv hk h
  apply lt_of_not_ge
  intro hit
  exact low ((rank_large hk hd hn.le G m (W_nn hn.le ha F x) (special n ν x) h hit).trans
    (rank_envelope G m k c B hn.le hz hg ha _ (special_heavy hn hv ha a reg)))

lemma barrier_range (p : LocalTestParams) (hb : 0 < b) :
    0 < barrier p b ∧ barrier p b ≤ 1 ∧ p.sigma ≤ 1/10 := by
  have h := small_parameters p (b:=barrier p b) (min_le_right _ _)
  exact ⟨lt_min hb (half_pos p.sigma_pos),by linarith [h.1],h.2.2.2.2.2.2⟩

end
end CoulombR3.Section3.Start
