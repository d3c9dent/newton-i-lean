import CoulombR3.Section3.StopContact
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

lemma safe (l : Track B A P) (h : ¬localAt B p A P s) :
    PrefixMass.Safe P p B.T B.Tbar A s := by
  have pos := Real.rpow_pos_of_pos P.hN
  constructor
  · intro e f v j m
    exact le_of_not_gt fun t => h (.inl ⟨e,f,v,.inl
      ⟨j,shell_paid (e:=e) l ((pos _).trans m),.inl m.le,t.le⟩⟩)
  · intro e f v j u m
    exact le_of_not_gt fun t => h (.inl ⟨e,f,v,.inl
      ⟨j,shell_paid (e:=e) l ((pos _).trans m),.inr ⟨u,m.le⟩,t.le⟩⟩)
  · intro e f v m z
    exact le_of_not_gt fun t => h (.inl ⟨e,f,v,.inr (.inl ⟨m.le,z.le,t.le⟩)⟩)
  · intro e f v m
    exact le_of_not_gt fun t => h (.inl ⟨e,f,v,.inr (.inr ⟨m.le,t.le⟩)⟩)
  · intro e a b m q v r z y
    exact le_of_not_gt fun t => h (.inr ⟨e,z,a,b,m,q,v,r,y.le,t.le⟩)

namespace Track
variable (l : Track B A P) (m : s ∈ Icc 0 P.t₁)
lemma earlier_W (d : t ≤ s) (e : LocalEdge P) (E : Set ℝ) :
    Wt (l.part m e) B.T B.Tbar A E t = Wt e B.T B.Tbar A E t := by
  have q := l.part_mass m e (Iic t ∩ E)
  unfold Wt PrefixMass.mass at *
  rw [← inter_assoc,inter_eq_self_of_subset_right (Iic_subset_Iic.mpr d)] at q
  exact q

lemma earlier_D (d : t ≤ s) (e : LocalEdge P) (E : Set ℝ) :
    Dt (l.part m e) B.Tbar E t = Dt e B.Tbar E t := by
  have q := l.part_D m e (Iic t ∩ E)
  unfold Dt PrefixMass.mass at *
  rw [← inter_assoc,inter_eq_self_of_subset_right (Iic_subset_Iic.mpr d)] at q
  exact q

lemma earlier_R (d : t ≤ s) (e : LocalEdge P) :
    Rt (l.part m e) B.T B.Tbar A t = Rt e B.T B.Tbar A t := by
  unfold Rt spread
  congr 1
  exact congrArg (· '' Icc (-B.Tbar) B.T) (funext fun z =>
    l.earlier_W m d e (tailSet (P.N ^ (-(3 / 100 : ℝ))) z))

lemma earlier_shell (d : t ≤ s) (e : LocalEdge P) (j : ℕ) :
    Iic t ∩ (l.part m e).scaleWindow j = Iic t ∩ e.scaleWindow j := by
  have w := congrArg (Iic t ∩ ·) (l.on_window m e j)
  rwa [← inter_assoc,←inter_assoc,inter_eq_self_of_subset_left (Iic_subset_Iic.mpr d)] at w

lemma earlier_Wj (d : t ≤ s) (e : LocalEdge P) (j : ℕ) :
    Wt (l.part m e) B.T B.Tbar A ((l.part m e).scaleWindow j) t =
      Wt e B.T B.Tbar A (e.scaleWindow j) t := by
  rw [l.earlier_W m d,Wt,PrefixMass.mass,l.earlier_shell m d]; rfl
lemma earlier_Dj (d : t ≤ s) (e : LocalEdge P) (j : ℕ) :
    Dt (l.part m e) B.Tbar ((l.part m e).scaleWindow j) t = Dt e B.Tbar (e.scaleWindow j) t := by
  rw [l.earlier_D m d,Dt,PrefixMass.mass,l.earlier_shell m d]; rfl

end Track

end
end CoulombR3.Section3.Stop
