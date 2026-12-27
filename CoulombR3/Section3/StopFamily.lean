import CoulombR3.Section3.StopFirst
import CoulombR3.Section3.StopLedger
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal Repeat PrefixMass
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → GroupSystem n} {B : ExtendedBackground} {A D₀ Z : ℝ}
    {p : LocalTestParams} {r : Coordinates.Range}
    {e : (x : X) → LocalEdge (P x)} {t : X → ℝ} {j : Sym2 (Fin n)}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

structure Family (B : ExtendedBackground) (A : ℝ) (P : X → GroupSystem n) : Prop extends Paths B P where
  end_eq : ∀ x, (P x).t₁ = B.T
  ap : 0 < A

namespace Family
variable (h : Family B A P)
include h

lemma track (x : X) : Track B A (P x) := ⟨h.flow x,h.hn,h.endT x,h.ap⟩

lemma pull (g : Y → X) (m : Measurable g) : Family B A (P ∘ g) :=
  ⟨h.along g m,fun _ => h.end_eq _,h.ap⟩

lemma wt (u : Fixed e) {E : X → Set ℝ} (v : MeasurableSet {z : X × ℝ | z.2 ∈ E z.1}) :
    Gauge B.T fun x => Wt (e x) B.T B.Tbar A (E x) := by
  constructor
  · intro x
    let _ := (h.track x).distribution (e x) |>.finite
    let _ := (h.track x).distribution (e x) |>.null
    exact (PrefixMass.cont _ _).continuousOn
  intro t mt _
  apply h.pulseMass u A (s:=fun x => Iic (t x) ∩ E x)
  exact (measurableSet_le measurable_snd (mt.comp measurable_fst)).inter v

lemma d (u : Fixed e) {E : X → Set ℝ} (v : MeasurableSet {z : X × ℝ | z.2 ∈ E z.1}) :
    Gauge B.T fun x => Dt (e x) B.Tbar (E x) := by
  constructor
  · intro x
    let _ : IsFiniteMeasure ((e x).dStar B.Tbar) :=
      ⟨((e x).dStar_finite (h.flow x).zero).lt_top⟩
    let _ : NullSingletonClass ((e x).dStar B.Tbar) := null_pulse ..
    exact (PrefixMass.cont _ _).continuousOn
  intro t mt _
  apply h.dmass u (s:=fun x => Iic (t x) ∩ E x)
  exact (measurableSet_le measurable_snd (mt.comp measurable_fst)).inter v

lemma fullW (u : Fixed e) :
    Gauge B.T fun x => Wt (e x) B.T B.Tbar A univ := h.wt u MeasurableSet.univ

lemma fullD (u : Fixed e) :
    Gauge B.T fun x => Dt (e x) B.Tbar univ := h.d u MeasurableSet.univ

lemma moneyG (u : Fixed e) :
    Gauge B.T fun x => prefixW (e x) B.T B.Tbar A := by
  have l : (fun x => prefixW (e x) B.T B.Tbar A) = (fun x => Wt (e x) B.T B.Tbar A univ) := by
    funext x s; simp only [Wt,PrefixMass.mass,inter_univ,prefixW]
  rw [l]; exact h.fullW u

lemma quantG (u : Fixed e) (a : ℝ) :
    Gauge B.T fun x s => edgeQ (e x) B.T B.Tbar A s a :=
  ⟨fun x => (((h.track x).distribution (e x)).cont a).continuousOn,
    fun _ m _ => h.quantile u h.ap m measurable_const⟩

end Family

end
end CoulombR3.Section3.Stop
