import CoulombR3.Section3.DiagonalGraph
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b t : ℝ} {f g F G : ℝ → E}


variable {s T N ε ν : ℝ} {k : Kernel V} {r : Rules V} {joint : Sym2 V → Prop}
  {H : Support V} {i j : V} {e : Sym2 V} {A B : Field V E}

def pairRow (i j : V) (H : Support V) (A : Field V E) (e : Sym2 V) (t : ℝ) :=
  if e ∈ insert s(i,j) (cross H i) then A e t else 0

def inputL (i j : V) (e : Sym2 V) : E × E →L[ℝ] E :=
  let L := ContinuousLinearMap.fst ℝ E E
  if e = s(i,j) then L - ContinuousLinearMap.snd ℝ E E else L

def inputR (i j : V) (e : Sym2 V) : E × E →L[ℝ] E :=
  let R := ContinuousLinearMap.snd ℝ E E
  if e = s(i,j) then R - ContinuousLinearMap.fst ℝ E E else R

/-- Two external rows acting on separate positions and the shared row acting
on the two opposite differences. -/
def jointField (H : Support V) (i j : V) (A B : Field V E) : Field V (E × E) :=
  fun e t => ((pairRow i j H A e t).comp (inputL i j e)).prod
    ((pairRow j i H B e t).comp (inputR i j e))

omit [CompleteSpace E] in
lemma mutual_apply (H : Support V) (i j : V) (A B : Field V E) (t : ℝ) (x y : E) :
    jointField H i j A B s(i,j) t (x,y) =
      (A s(i,j) t (x-y),B s(i,j) t (y-x)) := by
  have eq : s(i,j) = s(j,i) := Sym2.eq_swap
  simp [jointField,pairRow,inputL,inputR,eq]

omit [CompleteSpace E] in
lemma row_law (p : Raw k s (insert s(i,j) (cross H i)) A) (e : Sym2 V) :
    StronglyMeasurable (pairRow i j H A e) ∧ ∀ t ∈ Icc 0 s, ‖pairRow i j H A e t‖ₑ ≤ k e t := by
  by_cases m : e ∈ insert s(i,j) (cross H i)
  · rw [show pairRow i j H A e = A e by ext; simp [pairRow,m] ]
    exact p e m
  have eq : pairRow i j H A e = fun _ => 0 := by ext; simp [pairRow,m]
  rw [eq]
  exact ⟨stronglyMeasurable_const,fun t _ => by simp [← ofReal_norm]⟩

omit [Fintype V] [CompleteSpace E] in
lemma joint_component {l : ℝ≥0∞} (u : Op E) (x : E × E →L[ℝ] E)
    (h : ‖u‖ₑ ≤ l) (m : ‖x‖ ≤ 2) : ‖u.comp x‖ₑ ≤ 2*l := by
  rw [mul_comm]
  apply le_trans _ (mul_le_mul' h le_rfl)
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((u.opNorm_comp_le x).trans
    (mul_le_mul_of_nonneg_left m (norm_nonneg _)))

omit [CompleteSpace E] in
lemma joint_coeff (p : Raw k s (insert s(i,j) (cross H i)) A)
    (q : Raw k s (insert s(j,i) (cross H j)) B) :
    Coeff k s (jointSet H i j) (jointField H i j A B) := by
  intro e _
  obtain ⟨ma,ha⟩ := row_law p e
  obtain ⟨mb,hb⟩ := row_law q e
  let L : E × E →L[ℝ] E := inputL i j e
  let R : E × E →L[ℝ] E := inputR i j e
  constructor
  · let P : ((E × E →L[ℝ] E) × (E × E →L[ℝ] E)) ≃ₗᵢ[ℝ] Op (E × E) :=
      ContinuousLinearMap.prodₗᵢ ℝ
    have c : Continuous (fun m : Op E × Op E => ((m.1.comp L),(m.2.comp R))) := by fun_prop
    let h := (P.continuous.comp c).comp_stronglyMeasurable (ma.prodMk mb)
    simp only [Function.comp_def,L,R] at h
    exact h
  intro t ht
  have l : ‖ContinuousLinearMap.fst ℝ E E‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ E E
  have u : ‖ContinuousLinearMap.snd ℝ E E‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ E E
  have ll : ‖L‖ ≤ 2 := by
    unfold L inputL
    dsimp only
    split
    · exact (norm_sub_le ..).trans (by linarith)
    linarith
  have rr : ‖R‖ ≤ 2 := by
    unfold R inputR
    dsimp only
    split
    · exact (norm_sub_le ..).trans (by linarith)
    linarith
  have a := joint_component _ _ (ha t ht) ll
  have b := joint_component _ _ (hb t ht) rr
  rw [← ofReal_norm] at a b ⊢
  unfold jointField
  rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def,ENNReal.ofReal_max]
  exact max_le a b

theorem joint_norm [FiniteDimensional ℝ E] (p : Uniform r s T N ε ν k joint)
    (bk : Limited k s) (hn : 0 ≤ N) (h : r.H.Adj i j) (jnt : joint s(i,j))
    (I : Trip s) (ht : I.duration ≤ T)
    (cfg : Raw k s (insert s(i,j) (cross r.H i)) A)
    (cfg' : Raw k s (insert s(j,i) (cross r.H j)) B) :
    let J := jointSet r.H i j
    let M := jointField r.H i j A B
    (∃! R, Transfer I J M R) ∧ ∀ R, Transfer I J M R →
      R.det = 1 ∧ ‖R‖ ≤ N^(6*ε+3*ν) := by
  intro J M
  have l := joint_coeff cfg cfg'
  refine ⟨transfer_exists_unique l bk I,fun R tr => ⟨tr.det,?_⟩⟩
  apply p.norm (joint_along h) (.inr rfl) _ hn ht (fun x => ⟨tr.run l x⟩)
  intro e he h'
  rw [joint_inner he h']
  exact ⟨rfl,jnt⟩

end
end CoulombR3.Section3.Diagonal
