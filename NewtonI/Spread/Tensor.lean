-- Adapted from CoulombR3/Section3/SpreadTensor.lean for Newton-I §8.7.
import NewtonI.Spread.Atom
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
variable {B : Coarse.Kit} {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}



variable {c J₀ H : ℝ} {ρ : I → RoughPin → ℝ≥0∞} {k₁ : ℕ}
    {len : 2 ≤ D.dist u v}

variable {T A W : ℝ}

def trunkAll (N C : ℝ) (b : I → PairBin N) (y : Config I) :=
  if ∀ i, Valid C (px (b i)) (qx (b i)) then
    Layout.trunk C (px ∘ b) (qx ∘ b) y else 0

lemma trunkAll_m (b : I → PairBin N) : Measurable (trunkAll N C b) := by
  unfold trunkAll
  split_ifs
  · exact Layout.trunk_m
  exact measurable_const

lemma one_trunk (h : Sample N c W T a A) (d : ∀ i, Fits N W T a H (ρ i))
    (g : 1 ≤ H) (u : 2*tall W ≤ C) (y : Config I) (f : Config I → ℝ≥0∞) :
    chargePins ρ f y ≤ ENNReal.ofReal H ^ Fintype.card I *
      ∑ b : I → PairBin N, trunkAll N C b y * f y := by
  by_cases m : ∀ i, ρ i (y.1 i) ≠ 0
  · have q (i : I) : ∃ j : PairBin N, Valid C (px j) (qx j) ∧
        ρ i (y.1 i) ≤ ENNReal.ofReal H * atom C (px j) (qx j) (y.1 i).2 := by
      obtain ⟨p,q,r⟩ := (d i _ (m i)).2
      exact Point.atomize r h.one h.rad (zero_le_one.trans g) u
    choose b v k using q
    refine le_trans ?_ (mul_le_mul' le_rfl (Finset.single_le_sum
      (f:=fun j => trunkAll N C j y * f y) (fun _ _ => bot_le) (Finset.mem_univ b)))
    refine (mul_le_mul' (Finset.prod_le_prod (s:=Finset.univ) (fun i _ => k i)) le_rfl).trans_eq ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,trunkAll,ite_eq_left v,mul_assoc]
    rfl
  push Not at m
  obtain ⟨j,m⟩ := m
  rw [chargePins,Finset.prod_eq_zero (Finset.mem_univ j) m,zero_mul]
  exact bot_le

end
end NewtonI.Spread

