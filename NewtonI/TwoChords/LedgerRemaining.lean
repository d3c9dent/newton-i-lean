-- Adapted from CoulombR3/Section3/LedgerRemaining.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerForest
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

variable (rr : Rooted G S 1) (m : M.ready L₁ G S) (P₀ : V → PhasePoint)

lemma mixed_leaf (m : M.ready L₁ G S) (hx : x ∈ S) (d : G.degree x = 1)
    (n : x ≠ v) (p : 0 < b) (P : V → PhasePoint) :
    mass S (fun z => M.sugar L₁ x v b z * M.cost L₁ G S z) P ≤
      (2 * M.bill B) * mass (S.erase x) (M.cost L₁ (G.deleteIncidenceSet x) (S.erase x)) P := by
  have h : M.Charge L₁ S (M.sugar L₁ x v b) := .inr ⟨_,_,_,n,p,.inl hx,rfl⟩
  obtain ⟨u,a⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega : 0 < G.degree x)
  refine mass_bound (h.meas.mul (cost_m ..)) (cost_m ..) hx (fun Q => ?_) P
  let f := fun z => M.sugar L₁ x v b (update Q x z)
  let g := M.twig L₁ G S Q x u
  have mf : Measurable f := h.meas.comp (measurable_update (a:=x) Q)
  have mg : Measurable g := twig_m ..
  have key : ∫⁻ z, f z * g z ≤ 2 * M.bill B := by
    calc
      _ ≤ ∫⁻ z, f z^2 * g z + g z := by
        apply lintegral_mono
        intro z
        have i := mul_le_mul' (cross (f z) 1) (le_refl (g z))
        simpa only [mul_one,one_pow,add_mul,one_mul] using i
      _ = (∫⁻ z, f z^2 * g z) + ∫⁻ z, g z := lintegral_add_right _ mg
      _ ≤ _ := (add_le_add (twig_square m hx a Q n p) (twig_one m hx a Q)).trans_eq
        (two_mul _).symm
  refine le_trans ?_ (mul_le_mul' key le_rfl)
  rw [←lintegral_mul_const _ (show Measurable (fun z => f z*g z) from mf.mul mg)]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (leaf_cost a d M L₁ S Q z)

include rr m

lemma remaining_leaf (hx : u ∈ S) (d : G.degree u = 1) (n : u ≠ v)
    (x : V) (P : V → PhasePoint) :
    mass S (fun z => M.residual L₁ S x u v z * M.cost L₁ G S z) P ≤
      4 * M.bill B ^ S.card * M.fee := by
  rw [residual,ite_eq_left (Or.inl hx)]
  refine (mixed_leaf m hx d n (M.rad_pos ..) P).trans ((mul_le_mul' le_rfl
    (rank_one (rr.peel hx d) (m.erase _) P)).trans_eq ?_)
  rw [←Finset.card_erase_add_one hx,pow_succ,show (4 : ℝ≥0∞) = 2*2 by norm_num]
  ac_rfl

lemma remaining_separate (h : Good G S y) (a : y ≠ u) (c : y ≠ v) (n : u ≠ v)
    (x : V) (P : V → PhasePoint) :
    mass S (fun z => M.residual L₁ S x u v z * M.cost L₁ G S z) P ≤
      4 * M.bill B ^ S.card * M.fee := by
  obtain ⟨i,j,l,t⟩ := adj_two h.2.1
  have w := M.residual_charge L₁ S x n
  have w' := M.residual_charge L₁ (S.erase y) x n
  have q := M.residual_charge L₁ (S.erase y) y l
  have key (Q : V → PhasePoint) :
      (∫⁻ z, M.residual L₁ S x u v (update Q y z) * M.cost L₁ G S (update Q y z)) ≤
      (M.bill B * M.fee) *
        (M.residual L₁ (S.erase y) x u v Q * M.residual L₁ (S.erase y) y i j Q *
          M.cost L₁ (G.deleteIncidenceSet y) (S.erase y) Q) := by
    simp_rw [residual_indep M L₁ S x a.symm c.symm]
    rw [lintegral_const_mul _ (show Measurable fun z => M.cost L₁ G S (update Q y z) from
      (cost_m ..).comp (measurable_update (a:=y) Q)),mul_assoc (M.residual _ _ x _ _ _),mul_left_comm]
    refine mul_le_mul' le_rfl ((reduce m h.1 ((t i).mpr (.inl rfl))
      ((t j).mpr (.inr rfl)) l h.2.1 Q).trans ?_)
    exact mul_le_mul' (mul_le_mul' (mul_le_of_le_one_right'
      (ENNReal.ofReal_le_one.mpr (M.rate_le _))) le_rfl) le_rfl
  refine (mass_bound (w.meas.mul (cost_m ..)) ((w'.meas.mul q.meas).mul (cost_m ..))
    h.1 key P).trans ((mul_le_mul' le_rfl (forest_pair (h.erase rr) (m.erase _) w' q P)).trans ?_)
  rw [← Finset.card_erase_add_one h.1,pow_succ]
  calc
    _ = 2 * (M.bill B ^ (S.erase y).card * M.bill B) * M.fee := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' (by norm_num : (2:ℝ≥0∞) ≤ 4) le_rfl) le_rfl

end Model

end
end NewtonI.TwoChords
