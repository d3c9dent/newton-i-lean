import NewtonI.Start.RankSum
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartEnvelope.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


open Reduction
variable {b σ ζ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}

def inclusion (s : Set V) : ↥s ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
def recorded (g : Kernel F) (p : Record V k) :=
  g.product (inclusion p.1) p.2.1.val.edgeFinset
def cover (g : Kernel F) (V : Type) [Fintype V] (k : ℕ) (x : V → Pt) :=
  ∑ p : Record V k, recorded g p x

lemma recorded_meas (g : Kernel F) (p : Record V k) : Measurable (recorded g p) :=
  g.product_meas _ _
lemma cover_meas (g : Kernel F) (V : Type) [Fintype V] (k : ℕ) : Measurable (cover g V k) :=
  Finset.measurable_sum _ fun p _ => recorded_meas g p

lemma recorded_est (g : Kernel F) (p : Record V k) :
    (∫⁻ x, recorded g p x ∂iid F V) ≤ g.price ^ (Fintype.card p.1 - 1) := by
  have eq := p.2.1.2.card_edgeFinset
  rw [←eq,Nat.add_sub_cancel]
  exact g.integrate _ p.2.1.2 _ (Finset.Subset.refl _)

lemma record_price (hn : 1 < N) (hl : 1 ≤ Real.log N) (ha : 0 < A)
    (x : V → Pt) (p : Record V k) :
    ENNReal.ofReal (price N (W F N A x) p) = recorded (payKernel F hn hl ha) p x := by
  rw [price,ENNReal.ofReal_prod_of_nonneg,mainEdges,
    Finset.prod_image (Sym2.map.injective Subtype.val_injective).injOn]
  · apply Finset.prod_congr rfl
    intro e _
    induction e using Sym2.ind with
    | _ u v => rfl
  · intro e _
    exact mul_nonneg (W_nn hn.le ha F x e) (by split <;> positivity)

lemma cover_eq (hn : 1 < N) (hl : 1 ≤ Real.log N) (ha : 0 < A)
    (x : V → Pt) (k : ℕ) :
    ENNReal.ofReal (envelope k N (W F N A x)) = cover (payKernel F hn hl ha) V k x := by
  rw [envelope,ENNReal.ofReal_sum_of_nonneg
    (fun p _ => price_nn p (by linarith : 0 ≤ N) (W_nn hn.le ha F x))]
  exact Finset.sum_congr rfl (fun p _ => record_price hn hl ha _ _)

theorem cover_bound (g : Kernel F) (V : Type) [Fintype V] (k : ℕ) :
    (∫⁻ x, cover g V k x ∂iid F V) ≤ ∑ p : Record V k, g.price ^ (Fintype.card p.1 - 1) := by
  unfold cover
  rw [lintegral_finsetSum _ (fun p _ => recorded_meas g p)]
  exact Finset.sum_le_sum fun p _ => recorded_est g p

end
end NewtonI.Start
