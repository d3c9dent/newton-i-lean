import NewtonI.Start.Events
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartCrowd.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


variable {b : ℝ}
lemma triple_le (F : NewtonBackground) (hn : 1 < N) (hl : 1 ≤ Real.log N)
    (ha : 0 < A) (hb : -1 ≤ b) (bt : b ≤ 1) (i j k d l : I) :
    iid F I (tripleAt F N A b i j k d l) ≤ ENNReal.ofReal (chance F N A b)^3 := by
  let g := badKernel F hn.le hl ha hb bt
  rcases (tripleAt F N A b i j k d l).eq_empty_or_nonempty with e|⟨x,p,q,r,s,a,y,z⟩
  · simp [e]
  refine le_trans (Kernel.event_le ((g.val_meas l d).mul
    ((g.val_meas i k).mul (g.val_meas i j))) ?_) (g.triple a.1 y.1 p q r s z.1.symm)
  rintro x ⟨_,_,_,_,a,y,z⟩
  change alert F N A b x l d * (alert F N A b x i k * alert F N A b x i j) = _
  rw [alert_one hn a,alert_one hn y,alert_one hn z,one_mul,one_mul]

theorem crowded_le (F : NewtonBackground) (hn : 1 < N) (hl : 1 ≤ Real.log N)
    (ha : 0 < A) (hb : -1 ≤ b) (bt : b ≤ 1) (I : Type) [Fintype I] :
    iid F I (crowded F N A b I) ≤
      (Fintype.card I:ℝ≥0∞)^4 * (3 * ENNReal.ofReal (chance F N A b)^3) := by
  rw [pow_succ' _ 3,pow_succ' _ 2,sq (Fintype.card I:ℝ≥0∞),mul_assoc,mul_assoc,mul_assoc]
  unfold crowded
  apply any_le
  intro i
  apply any_le
  intro j
  apply any_le
  intro k
  apply any_le
  intro d
  let h := triple_le F hn hl ha hb bt i j k d
  change iid F I (tripleAt F N A b i j k d i ∪ (tripleAt F N A b i j k d j ∪ tripleAt F N A b i j k d k)) ≤ _
  refine le_trans (measure_union_le _ _) ?_
  refine (add_le_add (h i) ((measure_union_le _ _).trans (add_le_add (h j) (h k)))).trans ?_
  ring_nf
  exact le_rfl

def Good (F : NewtonBackground) (N A b σ : ℝ) (x : I → Pt) :=
  x ∉ clash F N A b I ∧ x ∉ big F N A (1-3*σ) I ∧ x ∉ crowded F N A heavy I

def eventFee (F : NewtonBackground) (N A b σ : ℝ) :=
  N^3 * chance F N A b^2 + (N^2 * chance F N A (1-3*σ) +
    N^4 * (3 * chance F N A heavy ^3))

theorem good_prob (F : NewtonBackground) {σ : ℝ} (hn : 1 < (n:ℝ)) (hl : 1 ≤ Real.log n)
    (ha : 0 < A) (hb : 0 ≤ b) (bt : b ≤ 1) (hs : 0 ≤ σ) (st : σ ≤ 1/10) :
    iid F (Fin n) {x | ¬Good F n A b σ x} ≤ ENNReal.ofReal (eventFee F n A b σ) := by
  have h := fun p => chance_nn F hn.le ha p
  have d := clash_le F hn hl ha (by linarith : -1 ≤ b) bt (Fin n)
  have e := big_le F hn hl ha (b:=1-3*σ) (by linarith) (by linarith) (Fin n)
  have f := crowded_le F hn hl ha (b:=heavy) (by norm_num [heavy]) (by norm_num [heavy]) (Fin n)
  have x : {x : Fin n → Pt | ¬Good F n A b σ x} ⊆
      clash F n A b _ ∪ (big F n A (1-3*σ) _ ∪ crowded F n A heavy _) := by
    intro x
    simp only [Good,mem_ofPred_eq,mem_union]
    tauto
  refine (measure_mono x).trans ((measure_union_le _ _).trans
    ((add_le_add d ((measure_union_le _ _).trans (add_le_add e f))).trans (le_of_eq ?_)))
  have hh := h heavy
  have hh' := h (1-3*σ)
  have hh'' := h b
  simp (disch := positivity) [eventFee,ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_pow]

end
end NewtonI.Start
