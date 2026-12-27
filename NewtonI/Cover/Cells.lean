import NewtonI.Cover.Family

/-! Borel cell assignment and the exponent 60 P₁ + 6. The additional
six powers of b occur only in the relative coordinates. -/
open Set Function MeasureTheory
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI.Cover
open Tube Binary Pair
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 8192

abbrev Key := Bool × Six × Six
def prefactor (M : ℝ) := 2*(17*M)^6*17^6

lemma product_count {b M : ℝ} (p : ℕ) :
    2*((17*M/thickness b p 5)^6*(17*b/thickness b p 5)^6) =
      prefactor M*b^(60*p+6) := by
  rw [thickness,div_inv_eq_mul,div_inv_eq_mul,prefactor,
    show 60*p+6 = 5*p*6 + (6 + 5*p*6) by omega,pow_add,pow_add,
    pow_mul]
  ring

namespace Family
variable (A : Family) {x y : Two} {u : ℝ}

def escape (x : Two) := escapes A.T (A.D.y x) (A.D.u x)
def bit (x : Two) : Bool := if A.escape x then true else false
def key (x : Two) : Key :=
  (A.bit x,labels A.M A.δ ((A.arc x).cen 0),labels A.b A.δ ((A.arc x).rel 0))
def keys : Finset Key := Finset.univ ×ˢ boxes A.M A.δ ×ˢ boxes A.b A.δ
def cell (i : Key) := A.valid ∩ {x | A.key x = i}

lemma energy_meas : Measurable (fun x => en 1 (A.D.y x) (A.D.u x) 0) := by
  have hx := (A.cy A.D.zero).measurable
  have hv := (A.cv A.D.zero).measurable
  exact ((hv.norm.pow_const 2).div_const (2:ℝ)).sub (measurable_const.mul hx.norm.inv)

lemma escape_meas : MeasurableSet {x | A.escape x} := by
  have hx := (A.cy A.D.zero).measurable
  have hv := (A.cv A.D.zero).measurable
  exact ((measurableSet_le (measurable_const (a:=(1:ℝ))) hx.norm).inter
    (measurableSet_le ((measurable_const (a:=3*A.T)).mul hv.norm) hx.norm)).union
      (measurableSet_le (measurable_const (a:=largeEnergy A.T)) A.energy_meas)

lemma bit_meas : Measurable A.bit :=
  Measurable.ite A.escape_meas measurable_const measurable_const
lemma key_meas : Measurable A.key :=
  A.bit_meas.prodMk (((measurable_labels _ _).comp A.mc).prodMk
    ((measurable_labels _ _).comp A.mr))
lemma cell_meas (i : Key) : MeasurableSet (A.cell i) :=
  A.valid_meas.inter (measurableSet_eq_fun A.key_meas measurable_const)

lemma key_mem (h : x ∈ A.valid) : A.key x ∈ A.keys :=
  Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
    ⟨labels_mem A.δ_pos (A.cen_bound h),labels_mem A.δ_pos (A.rel_bound h)⟩⟩

lemma key_count : (A.keys.card : ℝ) ≤ prefactor A.M * A.b^(60*A.p+6) := by
  rw [keys,Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_bool]
  push_cast
  rw [← product_count]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (boxes_bound A.mass A.δ_pos A.δ_le)
    (boxes_bound A.b1 A.δ_pos A.δ_le) (by positivity) (by positivity)) (by norm_num)

lemma same_regime (he : A.key x = A.key y) : A.escape x ↔ A.escape y := by
  have hh : A.bit x = A.bit y := congrArg Prod.fst he
  simpa [bit] using (show (A.bit x = true ↔ A.bit y = true) by rw [hh])

lemma initial_gap (hx : x ∈ A.valid) (hy : y ∈ A.valid) (he : A.key x = A.key y) :
    (A.arc x).gap (A.arc y) 0 ≤ A.δ/2 := by
  rw [History.gap_eq]
  apply max_le
  · exact labels_gap A.δ_pos (A.rel_bound hx) (A.rel_bound hy) (congrArg (fun i => i.2.2) he)
  · exact labels_gap A.δ_pos (A.cen_bound hx) (A.cen_bound hy) (congrArg (fun i => i.2.1) he)

lemma disjoint {i j : Key} (h : i ≠ j) : Disjoint (A.cell i) (A.cell j) :=
  Set.disjoint_left.mpr fun _ hi hj => h ((Eq.symm hi.2).trans hj.2)

end Family
end
end NewtonI.Cover
