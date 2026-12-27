-- Adapted from CoulombR3/Section3/LedgerForest.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerSquare
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

variable {M : Model V} {L₁ : Scene B V}

namespace Model

variable {φ χ ψ : (V → PhasePoint) → ℝ≥0∞}

lemma mass_cross (m : Measurable φ)
    (h : ∀ p, ψ p ≤ φ p + χ p)
    (u : mass S φ P ≤ α) (v : mass S χ P ≤ α) : mass S ψ P ≤ 2 * α :=
  (mass_sum m h P).trans ((add_le_add u v).trans_eq (two_mul _).symm)

lemma cross (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  simp only [sq]
  rcases le_total a b with h|h
  · exact le_add_left (mul_le_mul' h le_rfl)
  · exact le_add_right (mul_le_mul' le_rfl h)

lemma forest_pair (r : Rooted G S 0) (m : M.ready L₁ G S)
    (h : M.Charge L₁ S φ) (q : M.Charge L₁ S χ) (P : V → PhasePoint) :
    mass S (fun y => φ y * χ y * M.cost L₁ G S y) P ≤ 2 * M.bill B ^ S.card := by
  refine mass_cross (h.wm G) (fun y => ?_) (forest_square r m h P)
    (forest_square r m q P)
  unfold weighted
  rw [←add_mul]
  exact mul_le_mul' (cross ..) le_rfl

lemma forest_single (r : Rooted G S 0) (m : M.ready L₁ G S)
    (h : M.Charge L₁ S φ) (P : V → PhasePoint) :
    mass S (fun y => φ y * M.cost L₁ G S y) P ≤ 2 * M.bill B ^ S.card := by
  simpa only [Pi.one_apply,mul_one] using forest_pair r m h (Charge.one ..) P

lemma one_gain (r : Rooted G S 1) (m : M.ready L₁ G S) (h : Good G S x)
    (a : G.Adj x u) (c : G.Adj x v) (ne : u ≠ v) (P : V → PhasePoint) :
    mass S (M.cost L₁ G S) P ≤ ENNReal.ofReal (M.rate s(x,u)) *
      (2 * M.bill B ^ S.card * M.fee) := by
  refine (mass_reduce m h a c ne P).trans ((mul_le_mul' le_rfl
    (forest_single (h.erase r) (m.erase x) (M.residual_charge _ _ _ ne) P)).trans_eq ?_)
  rw [← Finset.card_erase_add_one h.1, pow_succ]
  ac_rfl

/-- One excess edge. In the low case the fixed allowance applies to
all vertices of the retained cycle. -/
lemma rank_one (r : Rooted G S 1) (m : M.ready L₁ G S) (P : V → PhasePoint) :
    mass S (M.cost L₁ G S) P ≤ 2 * M.bill B ^ S.card * M.fee := by
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    rcases r.leaf_or_full with ⟨x,hx,d⟩|f
    · refine (mass_leaf m hx d P).trans ((mul_le_mul' le_rfl
        (ih _ (Finset.erase_ssubset hx) (r.peel hx d) (m.erase x))).trans_eq ?_)
      rw [←Finset.card_erase_add_one hx,pow_succ]
      ac_rfl
    obtain ⟨x,h⟩ := r.one_good f
    obtain ⟨u,v,n,a⟩ := adj_two h.2.1
    exact (one_gain r m h ((a _).mpr (.inl rfl)) ((a _).mpr (.inr rfl)) n P).trans
      (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (M.rate_le _)))

end Model

end
end NewtonI.TwoChords
