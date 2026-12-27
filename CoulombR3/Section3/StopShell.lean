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



open Section2.Particles Orbit Diagonal Repeat PrefixMass
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → GroupSystem n} {B : ExtendedBackground} {A D₀ Z : ℝ}
    {p : LocalTestParams} {r : Coordinates.Range}
    {e : (x : X) → LocalEdge (P x)} {t : X → ℝ} {j : Sym2 (Fin n)}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

namespace Family
variable (h : Family B A P)
include h

lemma marked (u : Fixed e) (j : ℕ) :
    MeasurableSet {z : X × ℝ | z.2 ∈ (e z.1).scaleWindow j} := by
  let t (z : X × ℝ) := min (P z.1).t₁ (max z.2 0)
  obtain ⟨a,b,g,r⟩ := u
  have m : Measurable t := (h.stop.comp measurable_fst).min (measurable_snd.max measurable_const)
  have v (z : X × ℝ) : t z ∈ Icc 0 (P z.1).t₁ :=
    ⟨le_min (h.nn _) (le_max_right ..),min_le_left ..⟩
  have w := (h.along Prod.fst measurable_fst).scale a b m v
  simp only [LocalEdge.scaleWindow,g,r,mem_ofPred_eq]
  exact (measurableSet_lt measurable_const w).inter (measurableSet_le w measurable_const)

lemma spreadG (u : Fixed e) :
    Gauge B.T fun x => Rt (e x) B.T B.Tbar A := by
  let δ x := (P x).N ^ (-(3/100:ℝ))
  have l : -B.Tbar ≤ B.T := by linarith [B.hT,B.hTbar]
  let f := fun (t : X → ℝ) x z =>
    PrefixMass.mass (Pins.lawOf B A (e x)) (tailSet (δ x) z) (t x)
  have d (x) : 0 ≤ δ x := Real.rpow_nonneg (P x).hN.le _
  have cf (t) (x) : ContinuousOn (f t x) (Icc (-B.Tbar) B.T) := by
    let _ := ((h.track x).distribution (e x)).finite
    let _ := ((h.track x).distribution (e x)).null
    exact ((tails _ (d x)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : ℝ => (t x,z)))).continuousOn
  constructor
  · intro x
    let _ := ((h.track x).distribution (e x)).finite
    let _ := ((h.track x).distribution (e x)).null
    exact (spread_cont _ (d x) _ _).continuousOn
  intro t mt _
  have eq : (fun x => Rt (e x) B.T B.Tbar A (t x)) =
      fun x => minValue (-B.Tbar) B.T (f t x) := by
    funext x
    have a := (Pins.firstMin_spec l (cf t x)).1
    exact (show IsLeast (f t x '' Icc (-B.Tbar) B.T) (minValue (-B.Tbar) B.T (f t x))
      from ⟨⟨_,a.1,rfl⟩,by rintro _ ⟨y,m,rfl⟩; exact a.2 y m⟩).csInf_eq
  rw [eq]
  apply minValue_meas measurable_const measurable_const (fun _ => l) (cf t)
  intro z mz _
  have md : Measurable δ := h.number.pow_const _
  exact h.pulseMass u A (s:=fun x => Iic (t x) ∩ tailSet (δ x) (z x))
    ((measurableSet_le measurable_snd (mt.comp measurable_fst)).inter
      (measurableSet_lt (md.comp measurable_fst) (measurable_snd.sub (mz.comp measurable_fst)).abs))
end Family

end
end CoulombR3.Section3.Stop
