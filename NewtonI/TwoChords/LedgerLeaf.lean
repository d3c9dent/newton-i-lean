-- Adapted from CoulombR3/Section3/LedgerLeaf.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerReduce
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

variable (r₀ : M.ready L₁ G S) (hx : x ∈ S) (a₀ : G.Adj x u)
    (d₀ : G.degree x = 1)

def twig (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x u : V) (z : PhasePoint) :=
  M.mark B G S (L₁.lines (update P x z)) s(x,u)

lemma twig_m (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V)
    (S : Finset V) (P : V → PhasePoint) (x u : V) :
    Measurable (M.twig L₁ G S P x u) :=
  ((family L₁).comp (measurable_update (a:=x) P)).mark _

include a₀ d₀ in
lemma leaf_cost (M : Model V) (L₁ : Scene B V) (S : Finset V) (P : V → PhasePoint)
    (z : PhasePoint) :
    M.cost L₁ G S (update P x z) ≤
      M.twig L₁ G S P x u z * M.cost L₁ (G.deleteIncidenceSet x) (S.erase x) P := by
  have h := M.split_cost L₁ G S P x z
  rwa [incidence₁ a₀ d₀,Finset.prod_singleton] at h

include r₀ hx a₀

lemma twig_test (P : V → PhasePoint) (z : PhasePoint) :
    M.twig L₁ G S P x u z ≤ WTest (B.interval) M.C (M.p s(x,u)) (M.q s(x,u))
      (fun t => (L₁.lines P u t).1) (fun t => (L₁.lines P u t).2)
      (fun t => (move B L₁.data.field t z).1) (fun t => (move B L₁.data.field t z).2) := by
  have h : M.window B G S (L₁.lines (update P x z)) ⊆ B.interval := fun _ m => m.1
  rw [twig,mark,test_pair,lines_free r₀ hx,lines_ne a₀.ne.symm,WTest_comm]
  exact lintegral_mono_set h

lemma twig_one (P : V → PhasePoint) : (∫⁻ z, M.twig L₁ G S P x u z) ≤ M.bill B := by
  refine (lintegral_mono (twig_test r₀ hx a₀ P)).trans ?_
  have m : Measurable (L₁.lines P u) := (L₁.borel u).of_uncurry_left
  exact (volume_Wone L₁.data measurableSet_Icc (Subset.rfl : B.interval ⊆ B.interval)
    M.cp (M.pp _) (M.qp _) m.fst m.snd).trans (M.mass_price ..)

lemma twig_square (P : V → PhasePoint) (n : x ≠ v) (p : 0 < d) :
    (∫⁻ z, M.sugar L₁ x v d (update P x z) ^ 2 * M.twig L₁ G S P x u z) ≤ M.bill B := by
  have m (i : V) : Measurable (L₁.lines P i) := (L₁.borel i).of_uncurry_left
  have h := volume_WB2 L₁.data measurableSet_Icc (Subset.rfl : B.interval ⊆ B.interval)
    M.cp M.cut.pos p (M.pp s(x,u)) (M.qp s(x,u)) (m u).fst (m u).snd (m v).fst
  refine le_trans ?_ ((mul_le_mul' (le_refl (ENNReal.ofReal M.b ^ 2)) h).trans
    (M.square_price B))
  rw [←lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro z
  dsimp only
  rw [sugar,lines_free r₀ hx,lines_ne n.symm,mul_pow,mul_assoc,
    mul_comm (_ ^ 2) (M.twig _ _ _ _ _ _ _)]
  exact mul_le_mul' le_rfl (mul_le_mul' (twig_test r₀ hx a₀ P z) le_rfl)

end Model

end
end NewtonI.TwoChords
