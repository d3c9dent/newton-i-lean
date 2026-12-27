import CoulombR3.Section3.StopSlider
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

def deficit (B : ExtendedBackground) (p : LocalTestParams) (A : ℝ) (e : LocalEdge P)
    (s a : ℝ) :=
  let J := Icc a (a+P.N^(-p.nu))
  max (P.N^(1-4*p.chi)*e.initialScale^2 - Wt e B.T B.Tbar A J s)
    (P.N^(-10*p.chi) - ∑ f ∈ e.neighbors, Dt f B.Tbar (J ∩ Ioi 0) s)

def least (B : ExtendedBackground) (p : LocalTestParams) (A : ℝ) (e : LocalEdge P)
    (s : ℝ) := minValue (-B.Tbar) B.T (deficit B p A e s)

lemma domain (B : ExtendedBackground) : -B.Tbar ≤ B.T := by linarith [B.hT,B.hTbar]

namespace Track
variable (l : Track B A P)
include l
lemma cont_deficit (e : LocalEdge P) (p : LocalTestParams) :
    Continuous fun z : ℝ × ℝ => deficit B p A e z.1 z.2 := by
  let _ := (l.distribution e).finite
  let _ := (l.distribution e).null
  have v := (Real.rpow_pos_of_pos P.hN (-p.nu)).le
  refine (continuous_const.sub (cont_slide _ v)).max (continuous_const.sub ?_)
  apply continuous_finsetSum
  intro f m
  let _ : IsFiniteMeasure (f.dStar B.Tbar) := ⟨(f.dStar_finite l.zero).lt_top⟩
  let _ : NullSingletonClass (f.dStar B.Tbar) := null_pulse ..
  exact cont_extra _ v

lemma cont_a (e : LocalEdge P) (p : LocalTestParams) (s : ℝ) :
    ContinuousOn (deficit B p A e s) (Icc (-B.Tbar) B.T) :=
  ((l.cont_deficit e p).comp (continuous_const.prodMk continuous_id :
    Continuous (fun x : ℝ => (s,x)))).continuousOn

lemma cont_least (e : LocalEdge P) (p : LocalTestParams) :
    Continuous (least B p A e) := by
  have m : least B p A e = fun s => sInf (deficit B p A e s '' Icc (-B.Tbar) B.T) := by
    funext s
    have a := (Pins.firstMin_spec (domain B) (l.cont_a e p s)).1
    exact (show IsLeast (deficit B p A e s '' Icc (-B.Tbar) B.T) (least B p A e s)
      from ⟨⟨_,a.1,rfl⟩,by rintro _ ⟨y,m,rfl⟩; exact a.2 y m⟩).csInf_eq.symm
  rw [m]; exact isCompact_Icc.continuous_sInf (l.cont_deficit e p)

lemma interval_iff (p : LocalTestParams) (e : LocalEdge P) (z : s ≤ B.T) :
    intervalHit B p A e s ↔ P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale ∧ least B p A e s ≤ 0 := by
  rw [l.slide p z]
  have v (a) : intervalAt B p A e s a (a+P.N^(-p.nu)) ↔ deficit B p A e s a ≤ 0 := by
    simp only [intervalAt,deficit,max_le_iff,sub_nonpos]
  have a := (Pins.firstMin_spec (domain B) (l.cont_a e p s)).1
  simp_rw [v]
  exact and_congr_right fun _ =>
    ⟨fun ⟨y,m,h⟩ => (a.2 y m).trans h,fun h => ⟨_,a.1,h⟩⟩
end Track

end
end CoulombR3.Section3.Stop
