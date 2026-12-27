-- Adapted from CoulombR3/Section3/SpreadBill.lean for Newton-I §8.7.
import NewtonI.Spread.SpreadTwo
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} [Short B] {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}



variable {c J₀ H : ℝ} {ρ : I → RoughPin → ℝ≥0∞} {k₁ : ℕ}
    {len : 2 ≤ D.dist u v}

variable {W T A Y U E d r O m : ℝ} {i : PairBin N} {price : ℝ≥0∞} {s₁ : ℝ}
  {y₀ : Config I} {F₁ : ℝ}
namespace Layout
variable {h : Layout D I}

def bill (h : Layout D I) (B : Coarse.Kit)
    (L : RoughSpatialField) (C R N H W F Y U : ℝ) (y : Config I)
    (w : V × V) (t : ℝ) :=
  if l : 2 ≤ D.dist w.1 w.2 then
    ∑ j, h.paidAt w.1 w.2 l B L C R N H W F Y U j y t else 0

def group (h : Layout D I) (B : Coarse.Kit)
    (L : RoughSpatialField) (C R N H W F Y U : ℝ) (y : Config I) :=
  ∑ w, ∫⁻ t, h.bill B L C R N H W F Y U y w t

lemma bill_m (w : V × V) :
    Measurable (fun x : Config I × ℝ => h.bill B L C R N H W F₁ Y U x.1 w x.2) := by
  unfold bill
  split
  · exact Finset.measurable_sum _ (fun j _ => paidAt_m _)
  exact measurable_const

lemma cost_bill (w : V × V) :
    Measurable (fun y => ∫⁻ t, h.bill B L C R N H W F₁ Y U y w t) :=
  (bill_m w).lintegral_prod_right'

lemma group_m : Measurable (h.group B L C R N H W F₁ Y U) :=
  Finset.measurable_sum _ (fun w _ => cost_bill w)

lemma bill_at (l : 2 ≤ D.dist u v) (j : Bin N × PairBin N) (t : ℝ) :
    h.paidAt u v l B L C R N H W F₁ Y U j y₀ t ≤ h.bill B L C R N H W F₁ Y U y₀ (u,v) t := by
  rw [bill,dite_eq_left l]
  exact Finset.single_le_sum (f:=fun j => h.paidAt u v l B L C R N H W F₁ Y U j y₀ t)
    (fun _ _ => bot_le) (Finset.mem_univ j)

def tally (B : Coarse.Kit) (L : RoughSpatialField) (C R N H W F : ℝ) (k : ℕ) :=
  (k:ℝ≥0∞)^2 * ((count N:ℝ≥0∞)^3 * priceBase B L C R N H W F k)

lemma group_estimate (data : RoughFieldData B.Tbar B.T) (o : Sample N c W T r A)
    (cp : 1 ≤ C) (hr : 0 ≤ R) (l : Fintype.card V ≤ k) (good : 2*tall W ≤ C)
    (pay : 1 ≤ H) (w : 1 ≤ Y) (f : 1 ≤ F₁) (m : ∀ i, Measurable (ρ i))
    (fin : ∀ i y, ρ i y ≠ ⊤) (r₁ : ∀ i, Fits N W T r H (ρ i)) :
    integrate (pinLaw ρ) (h.group B data.field C R N H W F₁ Y U) ≤
      tally B data.field C R N H W F₁ k * ENNReal.ofReal (Y*U^2) := by
  let b := h.bill B data.field C R N H W F₁ Y U
  let fee := priceBase B data.field C R N H W F₁ k * ENNReal.ofReal (Y*U^2)
  have bound (z : V × V) : integrate (pinLaw ρ) (fun y => ∫⁻ t, b y z t) ≤
      (count N:ℝ≥0∞)^3 * fee := by
    by_cases e : 2 ≤ D.dist z.1 z.2
    · let G := h.paidAt z.1 z.2 e B data.field C R N H W F₁ Y U
      have hG (j y) : Measurable (G j y) := (paidAt_m j).comp (measurable_const.prodMk measurable_id)
      have eq (y) : (∫⁻ t, b y z t) =
          ∑ j, h.costAt z.1 z.2 e B data.field C R N H W F₁ Y U j y := by
        simp only [b,bill,dite_eq_left e,costAt]
        exact lintegral_finsetSum _ (fun j _ => hG j y)
      unfold integrate
      simp_rw [eq]
      rw [lintegral_finsetSum _ (fun j _ => costAt_m _)]
      refine (Finset.sum_le_sum (fun j _ => spreadtwo (h:=h) (len:=e) (U:=U)
        data o cp hr l good pay w f m fin r₁ j)).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_prod]
      simp only [Bin,Fintype.card_fin,Nat.cast_mul,fee,pow_succ,pow_zero,one_mul,mul_assoc]
    simp [integrate,b,bill,e]
  unfold integrate group
  rw [lintegral_finsetSum _ (fun z _ => cost_bill z)]
  refine (Finset.sum_le_sum fun z _ => bound z).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,←sq,tally,mul_assoc,mul_assoc]
  push_cast
  exact mul_le_mul' (pow_le_pow_left' (Nat.cast_le.mpr l) _) le_rfl
end Layout

end
end NewtonI.Spread
