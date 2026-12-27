-- Adapted from CoulombR3/Section3/LedgerSquare.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerMass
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

def weighted (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (φ : (V → PhasePoint) → ℝ≥0∞) (P : V → PhasePoint) := φ P ^ 2 * M.cost L₁ G S P

lemma Charge.wm (h : M.Charge L₁ S φ) (G : SimpleGraph V) :
    Measurable (M.weighted L₁ G S φ) :=
  (h.meas.pow_const 2).mul (M.cost_m ..)

lemma Charge.reduce (h : M.Charge L₁ S φ) (r : M.ready L₁ G S)
    (hx : x ∈ S) (a : G.Adj x u) :
    ∃ ψ, M.Charge L₁ (S.erase x) ψ ∧ ∀ P,
      (∫⁻ z, φ (update P x z)^2 * M.twig L₁ G S P x u z) ≤ M.bill B * ψ P ^ 2 := by
  rcases h.at_vertex x with ⟨q,o⟩|⟨v,d,n,p,rfl⟩
  · refine ⟨φ,q,fun P => ?_⟩
    simp_rw [o P]
    rw [lintegral_const_mul _ (M.twig_m ..),mul_comm]
    exact mul_le_mul' (twig_one r hx a P) le_rfl
  · refine ⟨1,one ..,fun P => ?_⟩
    simp only [Pi.one_apply,one_pow,mul_one]
    exact twig_square r hx a P n p

lemma Charge.slice (h : M.Charge L₁ S φ) (r : M.ready L₁ G S)
    (hx : x ∈ S) (a : G.Adj x u) (d : G.degree x = 1) (P : V → PhasePoint) :
    ∃ ψ, M.Charge L₁ (S.erase x) ψ ∧
    mass S (M.weighted L₁ G S φ) P ≤ M.bill B *
      mass (S.erase x) (M.weighted L₁ (G.deleteIncidenceSet x) (S.erase x) ψ) P := by
  obtain ⟨ψ,q,c⟩ := h.reduce r hx a
  refine ⟨_,q,mass_bound (h.wm _) (q.wm _) hx (fun Q => ?_) P⟩
  have m : Measurable (fun z => φ (update Q x z)^2 * M.twig L₁ G S Q x u z) :=
    ((h.meas.comp (measurable_update (a:=x) Q)).pow_const _).mul (M.twig_m ..)
  unfold weighted
  rw [←mul_assoc]
  refine le_trans ?_ (mul_le_mul' (c Q) le_rfl)
  rw [←lintegral_mul_const _ m]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (leaf_cost a d M L₁ S Q z)

lemma empty_cost (r : Rooted G ∅ k) (M : Model V) (L₁ : Scene B V) (P : V → PhasePoint) :
    M.cost L₁ G ∅ P = 1 := by
  have h : G.edgeFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
    simpa using r.touch (show G.Adj x y from SimpleGraph.mem_edgeFinset.mp he)
  rw [cost,product,h,Finset.prod_empty]

lemma forest_square (r : Rooted G S 0) (m : M.ready L₁ G S) (h : M.Charge L₁ S φ)
    (P : V → PhasePoint) :
    mass S (M.weighted L₁ G S φ) P ≤ M.bill B ^ S.card := by
  induction S using Finset.strongInductionOn generalizing G φ with
  | _ S ih =>
    by_cases g : S.Nonempty
    · obtain ⟨x,hx,d⟩ := r.zero_leaf g
      obtain ⟨u,a⟩ := (G.degree_pos_iff_exists_adj x).mp (r.ground.pos hx)
      obtain ⟨ψ,q,b⟩ := h.slice m hx a d P
      refine b.trans ((mul_le_mul' le_rfl
        (ih _ (Finset.erase_ssubset hx) (r.peel hx d) (m.erase x) q)).trans_eq ?_)
      rw [←pow_succ',Finset.card_erase_add_one hx]
    · have := Finset.not_nonempty_iff_eq_empty.mp g
      subst S
      simp [mass,weighted,h.empty,empty_cost r]

end Model

end
end NewtonI.TwoChords
