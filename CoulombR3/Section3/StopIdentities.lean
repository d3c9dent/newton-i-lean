import CoulombR3.Section3.StopSlice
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

namespace Track
variable (l : Track B A P) (m : s ∈ Icc 0 P.t₁)

include l in
lemma distribution (e : LocalEdge P) : Pins.ActualLaw B A e :=
  omega_law e l.zero B.hT B.hTbar l.pos l.three

lemma cdf_slice (e : LocalEdge P) (v : t ≤ s) :
    Sync.cdf (Pins.lawOf B A (l.part m e)) t = Sync.cdf (Pins.lawOf B A e) t := by
  rw [Sync.cdf,l.part_mass m,Wt,PrefixMass.mass,inter_eq_self_of_subset_right (Iic_subset_Iic.mpr v)]
  rfl

lemma quantile (e : LocalEdge P) :
    edgeQ (l.part m e) B.T B.Tbar A s = edgeQ e B.T B.Tbar A s := by
  funext p
  have a := l.distribution e
  have b := (l.sliced m).distribution (l.part m e)
  obtain ⟨ha,ea⟩ := a.spec s p
  obtain ⟨hb,eb⟩ := b.spec s p
  have u : edgeQ (l.part m e) B.T B.Tbar A s p ∈ Icc
      (-P.pulseInitialWindow e.left e.right B.Tbar) P.t₁ := ⟨hb.1,hb.2.trans m.2⟩
  apply a.strict.injOn u ha
  exact (l.cdf_slice m e hb.2).symm.trans
    (eb.trans ((congrArg (_ * ·) (l.cdf_slice m e le_rfl)).trans ea.symm))

lemma on_window (e : LocalEdge P) (j : ℕ) :
    Iic s ∩ (l.part m e).scaleWindow j = Iic s ∩ e.scaleWindow j := by
  ext t
  by_cases h : t ≤ s
  · have a := max_le h m.1
    have b := a.trans m.2
    change (_ ∧ _ < P.qScale _ _ (min s _) ∧ P.qScale _ _ (min s _) ≤ _) ↔ _
    unfold LocalEdge.scaleWindow
    simp only [min_eq_right a,min_eq_right b,mem_inter_iff,mem_ofPred_eq]; rfl
  simp [h]

lemma wt_window (e : LocalEdge P) (j : ℕ) :
    (Pins.lawOf B A (l.part m e)).real ((l.part m e).scaleWindow j) =
    Wt e B.T B.Tbar A (e.scaleWindow j) s := by
  rw [l.part_mass m,Wt,PrefixMass.mass,l.on_window m]
  rfl

lemma d_window (e : LocalEdge P) (j : ℕ) :
    ((l.part m e).dStar B.Tbar).real ((l.part m e).scaleWindow j) =
    Dt e B.Tbar (e.scaleWindow j) s := by
  rw [l.part_D m,Dt,PrefixMass.mass,l.on_window m]
  rfl

lemma outside (e : LocalEdge P) :
    (l.part m e).outsideMass B.T B.Tbar A = Rt e B.T B.Tbar A s := by
  unfold LocalEdge.outsideMass Rt spread
  congr 1
  exact congrArg (· '' Icc (-B.Tbar) B.T) (funext fun z =>
    l.part_mass m e (tailSet (P.N ^ (-(3 / 100 : ℝ))) z))

lemma localD (e : LocalEdge P) (a b : ℝ) :
    (l.part m e).localD (Icc a b) = Dt e B.Tbar (Icc a b ∩ Ioi 0) s := by
  rw [← l.part_D m,← D_local _ B.Tbar (l.sliced m).zero _ measurableSet_Icc]
  exact Dend _ _ m.1 _

end Track

end
end CoulombR3.Section3.Stop
