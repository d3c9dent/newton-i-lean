import CoulombR3.Section3.StopEventRate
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

open TreeVolume
variable {b β γ c : ℝ}

structure GoodStart (r : Coordinates.Range) (B : ExtendedBackground) (A b : ℝ)
    (M₀ : ℕ) (y : State n) : Prop where
  base : Start.Outcome B r.p A b r.δ r.R y
  dist : apart y
  probe : probed B r.β r.γ r.c y
  fan : packed B A r.C M₀ y

theorem good_start (h : High B (fun _ => probed B r.β r.γ r.c))
    (w : High B (fun _ => packed B A r.C M₀)) (ap : 0 < A) (bp : 0 < b) :
    High B (fun _ => GoodStart r B A b M₀) := by
  have q : High B (fun _ => Start.Outcome B r.p A b r.δ r.R) :=
    start_rate B r.p ap bp r.hd (r.hd'.trans r.hu).le _
  exact (q.both ((apart_law B).both (h.both w))).mono
    (Eventually.of_forall fun _ _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩)

variable {S : Set (State n)} {Q : S → GroupSystem n}

lemma extend_paths (u : ∀ y : S, GoodStart r B A b M₀ y.val) (hn : 3 ≤ n) :
    ∃ Q : S → GroupSystem n, ∀ y, IsOrbit B y.val B.T (Q y) := by
  have z (y : S) : ∃ P, IsOrbit B y.val B.T P :=
    physical_exists (trial B n) y.val (by omega)
      (fun _ _ h => (u y).base.regular.2.ne h) ⟨B.hT.le,le_rfl⟩
  exact Classical.axiomOfChoice z

lemma sample_family (v : ∀ y, IsOrbit B y.val B.T (Q y)) (hn : 3 ≤ n)
    (hp : 0 < A) : Family B A Q := by
  have h : (fun y => history (Q y) 0) = Subtype.val := funext fun y => (v y).input
  have e : (fun y => (Q y).t₁) = (fun _ => B.T) := funext fun y => (v y).finish
  exact ⟨⟨hn,fun y => ((v y).track hn hp).toPhysical,fun y => (v y).finish.le,
    by rw [h];exact measurable_subtypeVal, by rw [e]; exact measurable_const⟩,
    fun y => (v y).finish,hp⟩

lemma IsOrbit.start_pos (v : IsOrbit B y B.T P) (l : Track B A P)
    (u : GoodStart r B A b M₀ y) (fl : Floor r b) (k : 200 ≤ r.K)
    (h : First (fires r B A D₀ Z l.size3 l.one) B.T s) : 0 < s := by
  have z : Start.snap P = y := v.input
  exact l.positive fl k (z.symm ▸ u.base) h

lemma segment (v : IsOrbit B y B.T P) (h : s ∈ Icc 0 B.T) :
    s ∈ Icc 0 P.t₁ := v.finish.symm ▸ h

end
end CoulombR3.Section3.Stop
