-- Adapted from CoulombR3/Section3/LedgerHigh.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerRemaining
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

variable (rr : Rooted G S 2) (m : M.ready L₁ G S)
    (h : Good G S x) (ax : G.Adj x u) (cx : G.Adj x v) (n₀ : u ≠ v)

def allowance (M : Model V) (B : Coarse.Kit) (n : ℕ) :=
  4 * M.bill B ^ n * ENNReal.ofReal M.loss * M.fee ^ 2

include m h ax cx n₀ in
lemma finish_residual (P : V → PhasePoint)
    (l : mass (S.erase x) (fun z => M.residual L₁ (S.erase x) x u v z *
        M.cost L₁ (G.deleteIncidenceSet x) (S.erase x) z) P ≤
      4 * M.bill B ^ (S.erase x).card * M.fee) :
    mass S (M.cost L₁ G S) P ≤ M.allowance B S.card := by
  refine (mass_reduce m h ax cx n₀ P).trans
    ((mul_le_mul' (mul_le_mul' (mul_le_of_le_one_right'
      (ENNReal.ofReal_le_one.mpr (M.rate_le _))) le_rfl) l).trans ?_)
  rw [allowance, ← Finset.card_erase_add_one h.1, pow_succ, sq]
  refine le_trans ?_ (mul_le_mul' (le_mul_of_one_le_right'
    (ENNReal.one_le_ofReal.mpr M.dp)) le_rfl)
  exact le_of_eq (by ac_rfl)

include rr m h ax cx n₀ in
/-- A direct return. Its inverse speed from the first contraction is paid
by the very same edge in the remaining rank-one integral. -/
lemma finish_direct (P : V → PhasePoint)
    (g : Good (G.deleteIncidenceSet x) (S.erase x) u)
    (e : (G.deleteIncidenceSet x).Adj u v) :
    mass S (M.cost L₁ G S) P ≤ M.allowance B S.card := by
  let D := G.deleteIncidenceSet x
  let T := S.erase x
  have l (Q : V → PhasePoint) : (∫⁻ z, M.cost L₁ G S (update Q x z)) ≤
      M.bill B * M.direct s(u,v) * M.cost L₁ D T Q :=
    (double_slice ax cx n₀ h.2.1 M L₁ S Q).trans
      (mul_le_mul' (joint_direct m h.1 ax cx n₀ (G.deleteIncidenceSet_le x e) Q) le_rfl)
  obtain ⟨i,j,n,d⟩ := adj_two g.2.1
  obtain ⟨w,ew,ne⟩ : ∃ w, D.Adj u w ∧ v ≠ w := by
    rcases (d v).mp e with rfl|rfl
    · exact ⟨j,(d _).mpr (.inr rfl),n⟩
    exact ⟨i,(d _).mpr (.inl rfl),n.symm⟩
  refine (mass_bound (M.cost_m ..) (M.cost_m ..) h.1 l P).trans ((mul_le_mul' le_rfl
    (one_gain (h.erase rr) (m.erase _) g e ew ne P)).trans ?_)
  calc
    _ = (M.direct s(u,v) * ENNReal.ofReal (M.rate s(u,v))) *
        (2 * M.bill B ^ S.card * M.fee) := by
      rw [← Finset.card_erase_add_one h.1,pow_succ]
      ac_rfl
    _ ≤ (ENNReal.ofReal M.loss * M.fee) * (4 * M.bill B ^ S.card * M.fee) :=
      mul_le_mul' (M.direct_covers _) (mul_le_mul'
        (mul_le_mul' (by norm_num : (2:ℝ≥0∞) ≤ 4) le_rfl) le_rfl)
    _ = _ := by unfold allowance; rw [sq]; ac_rfl

/-- §3.21, l:inthigh. No plan for the integrations is an input.
Both the order and the speed used at a direct return come from the graph. -/
theorem rank_two (r : Rooted G S 2) (j : M.ready L₁ G S)
    (l : (CoulombR3.Section3.TwoChords.CoreGraph.live G S).card ≤ 2) (P : V → PhasePoint) :
    mass S (M.cost L₁ G S) P ≤ M.allowance B S.card := by
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    rcases r.leaf_or_full with ⟨y,hy,d⟩|f
    · refine (mass_leaf j hy d P).trans ((mul_le_mul' le_rfl
        (ih _ (Finset.erase_ssubset hy) (r.peel hy d) (j.erase y)
          ((Finset.card_le_card live_less).trans l))).trans_eq ?_)
      unfold allowance
      rw [←Finset.card_erase_add_one hy,pow_succ (M.bill B) (S.erase y).card]
      ac_rfl
    obtain ⟨x,u,v,g,n,t,z⟩ := CoulombR3.Section3.TwoChords.CoreGraph.order r f l
    have a := (t u).mpr (.inl rfl)
    have c := (t v).mpr (.inr rfl)
    rcases z with ⟨w,o,p,q⟩|⟨i,d⟩|⟨i,d⟩
    · exact finish_residual j g a c n P (remaining_separate (g.erase r) (j.erase x) o p q n x P)
    · exact finish_residual j g a c n P (remaining_leaf (g.erase r) (j.erase x) i d n x P)
    · exact finish_direct r j g a c n P i d

end Model

end
end NewtonI.TwoChords
