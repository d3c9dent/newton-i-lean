import CoulombR3.Section3.CoordinatesIncident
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


open Sync PinMoment Reduction.Blocks
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {L : Layout V} {D : Path (duration P Q) (Op (State n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State n} {v : Seg (duration P Q)}

lemma each (T : Twin P Q) {a b : Fin n} (ne : a ≠ b) (w : R3) {c : ℝ} (h : ‖w‖ ≤ c) :
    ‖T.block a b v w‖ ≤ c*T.K s(a,b) v := by
  rw [mul_comm]
  exact ((T.block a b v).le_of_opNorm_le ((T.dominates _ _ ne).2 v) _).trans
    (mul_le_mul_of_nonneg_left h (K_nonneg T _ v.property))

lemma wall_bound (T : Twin P Q) (ne : i ≠ j) (y : 0 ≤ Y) (w : ∀ l : V, ‖pos l z‖ ≤ Y) :
    ‖T.wall V i v z‖ ≤ Y * neighbors T s(i.val,j.val) v := by
  rw [T.wall_val]
  apply incident T v.property (fun e => ne (Subtype.ext e)) _ id injective_id _ y
  intro k hk _
  have r := (Finset.mem_filter.mp hk).2
  have n (l : V) : l.val ≠ k := fun e => r (e ▸ l.property)
  exact ⟨n _,n _,each T (n _) _ (w i)⟩

lemma norm_difference (w : ∀ l : V, ‖pos l z‖ ≤ Y) (i l : V) : ‖diff z i l‖ ≤ 2*Y := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (w i) (w l))

lemma mate_term (T : Twin P Q) (w : ∀ l : V, ‖pos l z‖ ≤ Y)
    (no : s(i,j) ∉ S) (l : V)
    (e : (if s(i,l) ∈ S then T.block i l v (diff z i l) else 0) ≠ 0) :
    i.val ≠ l.val ∧ j.val ≠ l.val ∧
      ‖if s(i,l) ∈ S then T.block i l v (diff z i l) else 0‖ ≤ 2*Y*T.K s(i.val,l.val) v := by
  have m : s(i,l) ∈ S := by by_contra h; exact e (ite_eq_right h)
  rw [ite_eq_left m] at e ⊢
  have n : i.val ≠ l.val := by
    intro b
    have q := sub_eq_zero.mpr (congrArg (fun u => (z u).1) b)
    exact e ((congrArg (T.block i l v) q).trans (map_zero _))
  have f : j.val ≠ l.val := by
    intro b
    apply no
    rwa [show j = l from Subtype.ext b]
  exact ⟨n,f,each T (v:=v) n _ (norm_difference w i l)⟩

lemma pile_bound (T : Twin P Q) (ne : i ≠ j) (y : 0 ≤ Y) (w : ∀ l : V, ‖pos l z‖ ≤ Y)
    (no : s(i,j) ∉ S) : ‖T.pile S i v z‖ ≤ 2*Y * neighbors T s(i.val,j.val) v := by
  rw [T.pile_val]
  refine incident T v.property (a:=i.val) (b:=j.val) (fun e => ne (Subtype.ext e)) Finset.univ
    (Subtype.val : V → Fin n) Subtype.val_injective
    (fun l => if s(i,l) ∈ S then T.block i l v (diff z i l) else 0) (Y:=2*Y) (by positivity) ?_
  exact fun l _ => mate_term T w no l

def lastForce (T : Twin P Q) (U : Finset (Sym2 V)) := T.pile U + T.feedback V
def lastStage (T : Twin P Q) (S U : Finset (Sym2 V)) (r : ℝ) :=
  stage (T.base S) (boost (lastForce T U)) r

lemma last_acc (T : Twin P Q) (U : Finset (Sym2 V)) : Accelerations (lastForce T U) :=
  (T.pile_acc U).plus (T.feedback_acc V)

lemma last_dynamic (T : Twin P Q) (S U : Finset (Sym2 V)) (r : ℝ) :
    Dynamic (lastStage T S U r) := (T.base_dynamic S).stage _ _

lemma last_val (T : Twin P Q) (i : V) (z : State n) :
    vel i (lastStage T S U r v z) = T.wall V i v z + T.pile S i v z +
      r • (T.pile U i v z + T.feedback V i v z) := by
  change ((T.base S v z + r • (boost (lastForce T U) v z)) i).2 = _
  rw [Pi.add_apply,Pi.smul_apply,T.base_val,boost_on]; rfl

lemma last_row (T : Twin P Q) (ne : i ≠ j) (y : 0 ≤ Y) (w : ∀ l : V, ‖pos l z‖ ≤ Y)
    (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U) (hr : |r| ≤ 1) :
    ‖vel i (lastStage T S U r v z) - r • T.block i j v (diff z i j)‖ ≤
      5*Y * neighbors T s(i.val,j.val) v + ‖T.feedback V i v z‖ := by
  have f : T.pile U = T.term s(i,j) + T.pile (U.erase s(i,j)) :=
    (Finset.add_sum_erase U (fun e => T.term e) yes).symm
  rw [last_val,f,Pi.add_apply,add_apply,add_apply,T.term_left,add_assoc
    (T.block i j v (diff z i j)),smul_add,add_left_comm,add_sub_cancel_left]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  have p := pile_bound T ne y w (v:=v) (Finset.notMem_erase s(i,j) U)
  have l := (norm_add_le ..).trans (add_le_add (wall_bound T ne y w (v:=v)) (pile_bound T ne y w no (v:=v)))
  exact (add_le_add l ((mul_le_of_le_one_left (norm_nonneg _) hr).trans
    ((norm_add_le ..).trans (add_le_add_left p _)))).trans_eq (by ring)

end
end CoulombR3.Section3.Coordinates
