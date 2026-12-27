import NewtonI.Words.Letters
import NewtonI.Words.Kept

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

variable [Fintype V] {m : ℕ}

def surcharge (k : Sym2 V → ℝ → ℝ≥0∞) (C : Centers (Sym2 V)) (s : ℝ)
    (z : ℝ≥0∞) (Reg : Set (Sym2 V)) (e : Sym2 V) :=
  ENNReal.ofReal (Real.exp (4*((if e ∈ Reg then z else 1)*moment k C s e).toReal)) *
    ENNReal.ofReal ((C.U e)^2)

def charged (k : Sym2 V → ℝ → ℝ≥0∞) (C : Centers (Sym2 V)) (s : ℝ)
    (z : ℝ≥0∞) (Reg : Set (Sym2 V)) (e : Sym2 V) (t : ℝ) :=
  surcharge k C s z Reg e * k e t

omit [Fintype V] in
lemma measurable_charged {k : Sym2 V → ℝ → ℝ≥0∞} (hk : ∀ e, Measurable (k e))
    (C : Centers (Sym2 V)) (s : ℝ) (z : ℝ≥0∞) (Reg : Set (Sym2 V)) (e : Sym2 V) :
    Measurable (charged k C s z Reg e) := measurable_const.mul (hk e)

omit [Fintype V] in
lemma shift_charge (D : Finset (Sym2 V)) (k : Sym2 V → ℝ → ℝ≥0∞) (C : Centers (Sym2 V))
    (s : ℝ) (z : ℝ≥0∞) (Reg : Set (Sym2 V)) (A : Set (D → ℝ)) :
    (∏ e ∈ D, ENNReal.ofReal (Real.exp (4*((if e ∈ Reg then z else 1)*moment k C s e).toReal))) *
      (∫⁻ t in A, (∏ e : D, k e.val (t e)) * ENNReal.ofReal (adjustedGap D C t)) =
      ∫⁻ t in A, (∏ e : D, charged k C s z Reg e.val (t e)) *
        ENNReal.ofReal (sortedKeptGapProd D t) := by
  rw [← lintegral_const_mul' _ _ (ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top))]
  apply lintegral_congr
  intro t
  simp only [charged,surcharge,Finset.prod_mul_distrib,adjustedGap]
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => sq_nonneg _)),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _),
    ← Finset.prod_coe_sort D (fun e => ENNReal.ofReal ((C.U e)^2)),
    ← Finset.prod_coe_sort D (fun e => ENNReal.ofReal (Real.exp
      (4*((if e ∈ Reg then z else 1)*moment k C s e).toReal)))]
  ring

lemma measurable_pattern {D : G.Subgraph} (P : (support D → Fin m) → Prop)
    {bin : ℝ → Fin m} (h : Measurable bin) :
    MeasurableSet {t : support D → ℝ | P (fun e => bin (t e))} := by
  have he : Measurable (fun t : support D → ℝ => fun e => bin (t e)) :=
    measurable_pi_iff.mpr fun e => h.comp (measurable_pi_apply e)
  exact (Set.toFinite {x | P x}).measurableSet.preimage he

end
end NewtonI.Words
