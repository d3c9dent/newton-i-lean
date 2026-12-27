import CoulombR3.Section3.CoordinatesNeighbors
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

def relative (i j : Fin n) := vel i - vel j

def coupled (T : Twin P Q) (i j : Fin n) (r t : ℝ) : State n →L[ℝ] R3 :=
  (2*r) • ((curve T.ha (T.block i j) t).comp (sep i j))

def other (T : Twin P Q) (S U : Finset (Sym2 V)) (i j : V) (r t : ℝ) : State n →L[ℝ] R3 :=
  (relative i j).comp (curve T.ha (lastStage T S U r) t) - coupled T i j r t

lemma coupled_cont (T : Twin P Q) (i j : Fin n) (r : ℝ) : Continuous (coupled T i j r) :=
  (continuous_const (y:=2*r)).smul ((cont_curve T.ha (T.block i j)).clm_comp (continuous_const (y:=sep i j)))

lemma other_cont (T : Twin P Q) (S U : Finset (Sym2 V)) (i j : V) (r : ℝ) :
    Continuous (other T S U i j r) :=
  (continuous_const.clm_comp (cont_curve T.ha (lastStage T S U r))).sub (coupled_cont ..)

lemma coupled_bound (T : Twin P Q) (ne : i ≠ j) (hr : |r| ≤ 1) (ht : t ∈ common P Q)
    (z : State n) :
    ‖coupled T i j r t z‖ ≤ 2*T.K s(i.val,j.val) t * ‖sep i j z‖ := by
  rw [coupled,smul_apply,ContinuousLinearMap.comp_apply,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),at_curve T.ha _ ht,mul_assoc 2 (T.K _ _)]
  apply mul_le_mul (mul_le_of_le_one_right (by norm_num) hr) _ (norm_nonneg _) (by norm_num)
  exact (T.block i j ⟨t,ht⟩).le_of_opNorm_le
    ((T.dominates _ _ (fun e => ne (Subtype.ext e))).2 _) _

variable {z' : ℝ → State n}
lemma other_bound (T : Twin P Q) (ne : i ≠ j) (hr : |r| ≤ 1)
    (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (ht : t ∈ common P Q) (y : 0 ≤ Y) (w : ∀ l : V, ‖pos l (z' t)‖ ≤ Y) :
    ‖other T S U i j r t (z' t)‖ ≤
      10*Y * neighbors T s(i.val,j.val) t + 2*mass T.ha (T.feedback V) z' t := by
  let v : Seg (duration P Q) := ⟨t,ht⟩
  let b (l k : V) := vel l (lastStage T S U r v (z' t)) -
    r • T.block l k v (diff (z' t) l k)
  have eq : other T S U i j r t (z' t) = b i j - b j i := by
    simp only [b,other,relative,sub_apply,ContinuousLinearMap.comp_apply,coupled,smul_apply,
      sep_val,at_curve T.ha _ ht]
    rw [T.block_symm j i,show diff (z' t) j i = -diff (z' t) i j from (neg_sub ..).symm,map_neg,
      smul_neg,two_mul,add_smul]
    unfold v; abel
  have m (l : V) : ‖T.feedback V l v (z' t)‖ ≤ mass T.ha (T.feedback V) z' t := by
    rw [mass]
    have a := Finset.single_le_sum (f:=fun k => ‖curve T.ha (T.feedback V k) t (z' t)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    rw [at_curve T.ha _ ht] at a
    exact a
  have a := last_row T ne y w no yes hr (v:=v)
  have b := last_row T ne.symm y w (S:=S) (U:=U)
    (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hr (v:=v)
  rw [show s(j.val,i.val) = s(i.val,j.val) from Sym2.eq_swap] at b
  rw [eq]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (a.trans (add_le_add_right (m i) _))
    (b.trans (add_le_add_right (m j) _))).trans_eq (by simp only [v]; ring)

end
end CoulombR3.Section3.Coordinates
