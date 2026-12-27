import CoulombR3.Section2.RoughShortIntegral

open Set SimpleGraph MeasureTheory Filter
open scoped ENNReal Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1200000 in
theorem rough_path_charge (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
    (free : V → Prop) [DecidablePred free] (fixed : {x // ¬ free x} → RoughPin)
    (x : Subtype free) {E : Set (V → RoughPin)} (hE : MeasurableSet E)
    {c : ℝ≥0∞} (hf : ∀ p, ν x {z | Function.update p x.val z ∈ E} ≤ c) :
    Measure.pi (fun y : Subtype free => ν y) (roughPinSection free fixed E) ≤
      c * ∏ y ∈ Finset.univ.erase x, ν y.val univ := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) free
  let read (p : Subtype free → RoughPin) := e.symm (p,fixed)
  have hread : Measurable read := e.symm.measurable.comp (measurable_id.prodMk measurable_const)
  refine roughPi_update_fiber (fun y : Subtype free => ν y) x c (hread hE) ?_
  intro p
  have hfree (q : Subtype free → RoughPin) (i : Subtype free) : read q i = q i :=
    congrArg (fun z : (Subtype free → RoughPin) × ({v // ¬ free v} → RoughPin) => z.1 i)
      (e.apply_symm_apply (q,fixed))
  have hfixed (q : Subtype free → RoughPin) (i : {v // ¬ free v}) : read q i = fixed i :=
    congrArg (fun z : (Subtype free → RoughPin) × ({v // ¬ free v} → RoughPin) => z.2 i)
      (e.apply_symm_apply (q,fixed))
  have eq (z : RoughPin) : read (Function.update p x z) = Function.update (read p) x.val z := by
    funext i
    by_cases hi : i = x.val
    · subst i
      rw [hfree,Function.update_self,Function.update_self]
    rw [Function.update_of_ne hi]
    by_cases h : free i
    · let j : Subtype free := ⟨i,h⟩
      exact (hfree _ j).trans ((Function.update_of_ne
        (show j ≠ x from fun he => hi (congrArg Subtype.val he)) _ _).trans (hfree p j).symm)
    · exact (hfixed _ ⟨i,h⟩).trans (hfixed p ⟨i,h⟩).symm
  change ν x {z | read (Function.update p x z) ∈ E} ≤ c
  simp only [eq]
  exact hf (read p)

set_option maxHeartbeats 1200000 in
theorem rough_short_charge_scale (A q M : ℝ) (hA : 0 ≤ A) (hM : 1 ≤ M) :
    ∀ᶠ N : ℝ in atTop,
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V) (e : Sym2 V),
      chordCycleLen U e ≤ 300 →
      ∀ (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)],
      (∀ x, ν x univ ≤ ENNReal.ofReal M) →
      ∀ (E : Set (V → RoughPin)) (F : Subtype (roughPathPin U hU root e) → Set (V → RoughPin)),
      E ⊆ ⋃ x, F x → (∀ x, MeasurableSet (F x)) →
      (∀ (x : Subtype (roughPathPin U hU root e)) p, ν x {z | Function.update p x.val z ∈ F x} ≤
        ENNReal.ofReal (A * Real.log N ^ q * roughDelta N)) →
      ∀ y, Measure.pi (fun x : Subtype (roughPathPin U hU root e) => ν x)
        (roughPinSection (roughPathPin U hU root e) y E) ≤
        ENNReal.ofReal (roughDelta N ^ (1/3 : ℝ)) := by
  have hM0 := zero_le_one.trans hM
  filter_upwards [rough_long_cost_with_logs (300*A*M^300) 0 q 0 (by positivity) le_rfl,
    eventually_ge_atTop (1:ℝ)] with N hcost hN
  intro X _ _ U hU _ root e hlen ν _ hν E F hsub hm hf y
  let J := Subtype (roughPathPin U hU root e)
  have hj : Fintype.card J ≤ 300 := by
    let f (x : J) : ↥(chordCycleVerts U hU e) := ⟨x.val,x.property.1⟩
    have h := Fintype.card_le_of_injective f
      (fun x y he => Subtype.ext (congrArg (fun i : ↥(chordCycleVerts U hU e) => i.val) he))
    rw [Fintype.card_coe] at h
    exact h.trans ((chordCycleVerts_card_le U hU e).trans hlen)
  let μ := Measure.pi fun x : J => ν x
  let c := ENNReal.ofReal (A * Real.log N ^ q * roughDelta N)
  have hcover : roughPinSection (roughPathPin U hU root e) y E ⊆
      ⋃ x, roughPinSection (roughPathPin U hU root e) y (F x) := by
    intro p hp
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hsub hp)
    exact mem_iUnion.mpr ⟨x,hx⟩
  have hM' : 1 ≤ ENNReal.ofReal M := ENNReal.one_le_ofReal.mpr hM
  have hd : 0 < roughDelta N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _
  have hd1 : roughDelta N ≤ 1 := by
    simpa [roughDelta] using Real.rpow_le_rpow_of_exponent_le hN
      (show -(1/3000 : ℝ) ≤ 0 by norm_num)
  refine (measure_mono hcover).trans ((measure_iUnion_fintype_le μ _).trans ?_)
  calc
    _ ≤ ∑ _x : J, c * ENNReal.ofReal M ^ 300 := by
      refine Finset.sum_le_sum fun x _ => (rough_path_charge ν _ y x (hm x) (hf x)).trans ?_
      apply mul_le_mul' le_rfl
      refine (Finset.prod_le_prod' (fun i _ => hν i.val)).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ hM' ((Finset.card_le_univ _).trans hj)
    _ ≤ (300 : ℝ≥0∞) * (c * ENNReal.ofReal M ^ 300) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast hj) le_rfl
    _ ≤ _ := by
      have hl := Real.log_nonneg hN
      have hh := hcost.1.trans (Real.rpow_le_rpow_of_exponent_ge hd hd1
        (show (1/3 : ℝ) ≤ 1/2 by norm_num))
      have eq : 300*A*M^300 * Real.log N ^ q * roughDelta N =
          300 * (A * Real.log N ^ q * roughDelta N * M^300) := by ring
      rw [eq] at hh
      have h := ENNReal.ofReal_le_ofReal hh
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow hM0] at h
      norm_num at h
      exact h

end CoulombR3.Section2
