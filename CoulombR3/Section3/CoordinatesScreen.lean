import CoulombR3.Section3.CoordinatesOrdFee
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open Sync Reduction.Blocks PinMoment Layout
variable {P Q : GroupSystem n} {V : Set (Fin n)} {T : Twin P Q}
    {L : Layout V} {M : SimpleGraph V} {S R : Finset (Sym2 V)}
    {i j p q : V} {u t : ℝ} {x : R3} {d : V → ℕ}

/-- Every ancestor block of a member is still present. -/
structure Closed (L : Layout V) (M : SimpleGraph V) (R : Set V) : Prop where
  blocks : ∀ ⦃v w⦄, M.Reachable v w → v ∈ R → w ∈ R
  parent : ∀ ⦃v w⦄, L.parent v = some w → v ∈ R → w ∈ R

variable {B : Set V}
lemma Closed.back (h : Closed L M B) (b : L.Below i j) (m : j ∈ B) : i ∈ B := by
  unfold Layout.Below at b
  induction b with
  | refl => exact m
  | tail _ p ih => exact ih (h.parent p m)

variable (o : L.Rooted M d) (fit : L.Fits (duration P Q))
include o fit
lemma Closed.vanish (h : Closed L M B) (no : i ∉ B) (mem : j ∈ B)
    (hu : u ∈ common P Q) (x : R3) (ht : t ∈ common P Q) :
    L.column T.ha (T.ref M) u i x t j = 0 := by
  by_contra ne
  obtain ⟨v,w,f⟩ := o.descendant fit (T.ref_reg o fit) (T.isolated M) hu i x ht ne
  exact no (h.blocks w.symm (h.back f mem))

omit o fit in
lemma pile_zero (T : Twin P Q) (v : Seg (duration P Q)) (z : State n)
    (sup : ∀ e ∈ R, ∀ j ∈ e, j ∈ B) (silent : ∀ j ∈ B, z j = 0) :
    boost (T.pile R) v z = 0 := by
  funext j
  by_cases h : j ∈ V
  · let i : V := ⟨j,h⟩
    change boost (T.pile R) v z i = 0
    rw [boost_on,T.pile_val]
    have t : ∀ k : V, s(i,k) ∈ R → diff z i k = 0 := by
      intro k g
      rw [diff,silent i (sup _ g i (Sym2.mem_mk_left ..)),
        silent k (sup _ g k (Sym2.mem_mk_right ..)),sub_self]
    rw [Finset.sum_eq_zero]
    · rfl
    intro k _
    split
    · rename_i m; rw [t k m,map_zero]
    rfl
  exact boost_off _ _ _ h

lemma Closed.equal (h : Closed L M B) (no : i ∉ B)
    (sup : ∀ e ∈ R, ∀ j ∈ e, j ∈ B) (dis : Disjoint (edges M) R)
    (reg : (L.matrix T.ha (T.base (edges M ∪ R))).det ≠ 0)
    (hu : u ∈ common P Q) (x : R3) (ht : t ∈ common P Q) :
    L.column T.ha (T.base (edges M ∪ R)) u i x t = L.column T.ha (T.ref M) u i x t := by
  let A := T.base (edges M ∪ R)
  have eq : stage A (boost (T.pile R)) (-1) = T.ref M := by
    unfold A
    rw [stage,T.extend _ _ dis]
    apply ContinuousMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    change T.ref M v z + boost (T.pile R) v z + (-1:ℝ) • boost (T.pile R) v z = T.ref M v z
    rw [neg_smul,one_smul,add_neg_cancel_right]
  have ok : (L.matrix T.ha (stage A (boost (T.pile R)) (-1))).det ≠ 0 := by
    rw [eq]; exact T.ref_reg o fit
  have g := L.resolvent_formula T.ha A (boost (T.pile R)) fit reg (-1) ok (fire i x) ht hu
  rw [eq] at g
  symm
  apply sub_eq_zero.mp
  refine g.trans ?_
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro v hv
  rw [at_curve T.ha _ hv]
  have zero := pile_zero T ⟨v,hv⟩ (L.column T.ha (T.ref M) u i x v) sup
    (fun _ j => h.vanish o fit no j hu x hv)
  unfold Layout.column at zero
  rw [zero,smul_zero,map_zero]

end
end CoulombR3.Section3.Coordinates
