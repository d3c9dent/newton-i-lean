import CoulombR3.Section3.StopBefore
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

variable {a b : ℝ} {g : LocalEdge P}

def shells (n : ℕ) := Finset.range (⌈Real.logb 2 (n:ℝ)⌉₊ + 1)

def pairAt (B : ExtendedBackground) (p : LocalTestParams) (A : ℝ) (e f : LocalEdge P) (s : ℝ) :=
  (∃ j ∈ shells n,
    (P.N^p.lam ≤ Wt e B.T B.Tbar A (e.scaleWindow j) s ∨
     (LocalEdge.dyadicScale j ≤ P.N^(-p.sigma) ∧
       P.N^(-p.a) ≤ Dt e B.Tbar (e.scaleWindow j) s)) ∧
    P.N^(1-p.rho) * LocalEdge.dyadicScale j^2 ≤ Wt f B.T B.Tbar A univ s) ∨
  (P.N^(1-3*p.sigma) ≤ Wt f B.T B.Tbar A univ s ∧ P.N^(-p.a/2) ≤ Dt e B.Tbar univ s ∧
    P.N^(-(1/1000:ℝ)) ≤ Rt e B.T B.Tbar A s) ∨
  (P.N^(1-p.rhoStar) * e.initialScale^2 ≤ Wt e B.T B.Tbar A univ s ∧
    P.N^p.lamStar ≤ Wt f B.T B.Tbar A univ s)

def intervalAt (B : ExtendedBackground) (p : LocalTestParams) (A : ℝ) (e : LocalEdge P)
    (s a b : ℝ) :=
  P.N^(1-4*p.chi) * e.initialScale^2 ≤ Wt e B.T B.Tbar A (Icc a b) s ∧
  P.N^(-10*p.chi) ≤ ∑ f ∈ e.neighbors, Dt f B.Tbar (Icc a b ∩ Ioi 0) s

def intervalHit (B : ExtendedBackground) (p : LocalTestParams) (A : ℝ) (e : LocalEdge P) (s : ℝ) :=
  P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale ∧
  ∃ a b, -B.Tbar ≤ a ∧ a ≤ b ∧ b ≤ B.T ∧ b-a ≤ P.N^(-p.nu) ∧ intervalAt B p A e s a b

def localAt (B : ExtendedBackground) (p : LocalTestParams) (A : ℝ) (P : GroupSystem n) (s : ℝ) :=
  (∃ e f : LocalEdge P, e.Adj f ∧ pairAt B p A e f s) ∨
  (∃ e : LocalEdge P, intervalHit B p A e s)

def localHit (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) (s : ℝ) :=
  ∃ i ∈ Finset.range (r.g+2), localAt B (r.q i) A P s

lemma disjoint_shell {j i : ℕ} (h : i < j) (e : LocalEdge P)
    (m : s ∈ e.scaleWindow i) (p : s ∈ e.scaleWindow j) : False := by
  have v : LocalEdge.dyadicScale j ≤ LocalEdge.dyadicScale i / 2 := by
    unfold LocalEdge.dyadicScale
    have w := inv_anti₀ (by positivity : 0 < (2:ℝ)^(i+1)) (pow_le_pow_right₀ (by norm_num) h)
    simpa only [pow_succ,mul_inv,div_eq_mul_inv] using w
  exact m.1.not_ge (p.2.trans v)

lemma shell_number (l : Track B A P) {j : ℕ} (m : s ∈ e.scaleWindow j) : j ∈ shells n := by
  have v := e.scaleWindow_cover l.zero (le_trans (by norm_num) l.three)
  rw [l.size] at v
  have z := v.symm ▸ (mem_univ s)
  obtain ⟨i,u,w⟩ := mem_iUnion₂.mp z
  rcases lt_trichotomy i j with a|rfl|b
  · exact False.elim (disjoint_shell a _ w m)
  · exact u
  exact False.elim (disjoint_shell b _ m w)

lemma shell_paid {μ : Measure ℝ} {j : ℕ} (l : Track B A P) (v : 0 < PrefixMass.mass μ (e.scaleWindow j) s) :
    j ∈ shells n := by
  obtain ⟨x,_,m⟩ := nonempty_of_measure_ne_zero (μ:=μ)
    (s:=Iic s ∩ e.scaleWindow j) (fun h => by simp [PrefixMass.mass,Measure.real,h] at v)
  exact shell_number l m

end
end CoulombR3.Section3.Stop
