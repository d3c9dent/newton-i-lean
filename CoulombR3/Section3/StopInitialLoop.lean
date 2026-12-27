import CoulombR3.Section3.StopInitial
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

def Floor (r : Coordinates.Range) (b : ℝ) :=
  ∀ i ≤ r.g, ∀ j < r.J, r.lo i j ≤ 1/100 ∧ b ≤ r.hi i j

lemma floor_exists (r : Coordinates.Range) (h : 200 ≤ r.K) : ∃ b, 0 < b ∧ Floor r b := by
  have nr : 100 ≤ r.R := (first_limit r (g:=100) (by omega)).2
  have small : r.α < 1/100 := by
    have a : (100:ℝ) ≤ r.R := by exact_mod_cast nr
    have m : r.α*(r.R:ℝ) < 1 := r.ar
    nlinarith [r.ha]
  obtain ⟨b,u,_,v⟩ := Pins.Powers.tests r.g r.ha r.p
  exact ⟨b,u,fun i l j k => ⟨(v i l j k).2.1.le.trans small.le,(v i l j k).2.2.1⟩⟩

lemma test_route {v w : Sym2 (Fin n) → ℝ} {q : Sym2 (Fin n) → ℝ → ℝ}
    {a b ε : ℝ} (e : ∀ j, ¬j.IsDiag → v j = w j)
    (h : Test (· ≤ ·) ⊤ q v k a b ε) : Test (· ≤ ·) ⊤ q w k a b ε := by
  obtain ⟨C,l,m,u,d⟩ := h
  have z : ∀ j ∈ C, v j = w j := fun _ h => e _ (not_isDiag_of_mem_edgeSet ⊤ (PinMoment.loop_in l h))
  have eq : cycleMinWeight v C m = cycleMinWeight w C m :=
    Finset.inf'_congr m rfl z
  refine ⟨C,l,m,by rwa [←eq],?_⟩
  rcases d with ⟨r,t⟩|⟨H,c,i,a,s,f⟩
  · exact .inl ⟨r,fun j p => (t j p).trans_eq (z _ p)⟩
  exact .inr ⟨H,c,i,a,s,fun j p => (f j p).trans_eq (e _ (not_isDiag_of_mem_edgeSet ⊤
    (H.edgeSet_subset p)))⟩

lemma clear_more (r : Coordinates.Range) (h : Start.Clear P r.p B.T B.Tbar A)
    (u : 1 ≤ P.N) (i : ℕ) : Start.Clear P (r.q i) B.T B.Tbar A := by
  refine ⟨h.weight,h.slow,h.spread,h.deflection,?_⟩
  intro e J
  apply (h.interval e J).trans_le
  apply Real.rpow_le_rpow_of_exponent_le u
  have d : (r.q i).nu ≤ r.p.nu := (r.mono.antitone (Nat.zero_le i)).trans_eq r.start
  unfold LocalTestParams.chi; linarith

end
end CoulombR3.Section3.Stop
