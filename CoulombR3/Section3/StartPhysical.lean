import CoulombR3.Section3.StartSmall
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Start
open Section1 Section2 SimpleGraph Counting
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : ExtendedBackground}


variable {b σ ζ T d : ℝ} {P : GroupSystem n} {p : LocalTestParams}

def snap (P : GroupSystem n) (i : Fin n) : Pt := (P.x i 0, P.v i 0)
def startWeight (P : GroupSystem n) (A : ℝ) (i j : Fin n) :=
  (A*Real.log P.N)⁻¹ * (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹

lemma scale_eq (P : GroupSystem n) (i j : Fin n) :
    scale P.N (snap P) s(i,j) = P.qScale i j 0 := rfl

lemma weight_eq (reg : Regular F (snap P)) (A : ℝ) (i j : Fin n) :
    W F P.N A (snap P) s(i,j) = startWeight P A i j := by
  rw [W,pairs_eq,weight,energy,indicator_of_mem (difference (reg.1 i) (reg.1 j)),Y]
  change (A * (P.r i j 0)^2 * (P.qScale i j 0)^2)⁻¹ / _ = _
  unfold startWeight
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma zero_integral (f : ℝ → ℝ) (T N : ℝ) (l : ℕ) :
    (∫ t in blockTrunc T N 0 l, f t) = 0 := by
  have z : volume (blockTrunc T N 0 l) = 0 :=
    measure_mono_null inter_subset_right (by simp)
  rw [Measure.restrict_eq_zero.mpr z]
  simp

lemma zero_block (ht : P.t₁ = 0) (T A : ℝ) (i j : Fin n) (l : ℕ) :
    P.blockWeight i j T A (l+1) =
      if l = 0 then startWeight P A i j else 0 := by
  simp only [GroupSystem.blockWeight,GroupSystem.I_int,GroupSystem.W_int,ht,
    zero_integral,Nat.succ_ne_zero,↓reduceIte,mul_zero,add_zero,Nat.succ_inj]
  by_cases h : l = 0 <;> simp [h,startWeight]

lemma physical_tags (ht : P.t₁ = 0) (reg : Regular F (snap P)) (T A : ℝ)
    (i j : Fin n) (l : Fin (blockCount P.N)) :
    P.blockWeight i j T A (l.val+1) =
      initialStamps (W F P.N A (snap P)) s(i,j) l := by
  rw [zero_block ht,initialStamps,weight_eq reg]

lemma physical_weight (ht : P.t₁ = 0) (hn : 3 ≤ P.N) (reg : Regular F (snap P)) (T A : ℝ)
    (i j : Fin n) : P.totalWeight i j T A = W F P.N A (snap P) s(i,j) := by
  have p : 1 ≤ blockCount P.N := Nat.cast_pos.mp (blockCount_pos hn)
  rw [GroupSystem.totalWeight,Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,p⟩)]
  · simpa [weight_eq reg] using zero_block ht T A i j 0
  intro l hl ne
  cases l with
  | zero => simp [GroupSystem.blockWeight]
  | succ l => rw [zero_block ht,ite_eq_right (by omega)]

lemma zero_pulse (d I : ℝ) (f : ℝ → ℝ) (hd : 0 < d) (hi : 0 ≤ I) :
    (pulseTimeMeasure 0 d I f).real univ = I := by
  rw [Measure.real,pulseTimeMeasure, add_apply, smul_apply,
    smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc]
  simp [←ENNReal.ofReal_mul (by positivity : 0 ≤ I/d),div_mul_cancel₀ _ hd.ne',
    ENNReal.toReal_ofReal hi]

lemma radius_pos (reg : Regular F (snap P)) (e : LocalEdge P) :
    0 < P.r e.left e.right 0 :=
  norm_sub_pos_iff.mpr (reg.2.ne e.2.2.2)

lemma q_min (hn : 1 ≤ P.N) (reg : Regular F (snap P)) (e : LocalEdge P) :
    P.N^(-(1/3:ℝ)) ≤ e.initialScale :=
  floor_scale hn (radius_pos reg e) (norm_nonneg _)

lemma span_pos (hd : 0 < d) (hn : 1 ≤ P.N) (reg : Regular F (snap P)) (e : LocalEdge P) :
    0 < P.pulseInitialWindow e.left e.right d :=
  lt_min hd (div_pos (radius_pos reg e) ((Real.rpow_pos_of_pos P.hN _).trans_le (q_min hn reg e)))

end
end CoulombR3.Section3.Start
