import NewtonI.Reduce.Ranks

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Timing
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D K N L r b s : ℝ}

variable {T : ℝ} (hT : 0 < T) (hN : 3 ≤ N) (l : Fin (blockCount N))
include hT hN

/-- The stamp of a positive time uses the right-closed block, shifted to zero
based indexing. All nonpositive times get stamp zero. -/
def tag (hT : 0 < T) (hN : 3 ≤ N) (t : ℝ) : Fin (blockCount N) :=
  if ht : t ∈ Ioc 0 T then
    ⟨⌈t / blockLen T N⌉₊ - 1,by
      have hm : ⌈t / blockLen T N⌉₊ ≤ blockCount N :=
        Nat.ceil_le.mpr ((div_le_iff₀ (blockLen_pos hT hN)).mpr
          (ht.2.trans_eq (blockCount_mul_blockLen hN).symm))
      have := one_le_blockCount hN
      omega⟩
  else ⟨0,one_le_blockCount hN⟩

omit hT hN in
def slice (T N : ℝ) (l : Fin (blockCount N)) : Set ℝ :=
  Ioc (l.val * blockLen T N) ((l.val+1:ℕ) * blockLen T N)

theorem stamp_iff (ht : t ∈ Ioc 0 T) :
    tag hT hN t = l ↔ t ∈ slice T N l := by
  have hl := blockLen_pos hT hN
  have hc := Nat.ceil_pos.mpr (div_pos ht.1 hl)
  rw [tag,dite_eq_left ht,Fin.ext_iff]
  change ⌈t / blockLen T N⌉₊ - 1 = l.val ↔ _
  rw [show ⌈t / blockLen T N⌉₊ - 1 = l.val ↔ ⌈t / blockLen T N⌉₊ = l.val+1 by omega,
    Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,lt_div_iff₀ hl,div_le_iff₀ hl]
  rfl

lemma tag_fiber : {t | tag hT hN t = l} =
    (slice T N l ∩ Ioc 0 T) ∪ (if l.val = 0 then (Ioc 0 T)ᶜ else ∅) := by
  ext t
  by_cases ht : t ∈ Ioc 0 T
  · simp only [mem_ofPred,stamp_iff hT hN l ht,mem_union,mem_inter_iff,ht,and_true]
    split <;> simp [ht]
  simp only [mem_ofPred,tag,dite_eq_right ht]
  simp [ht,Fin.ext_iff,eq_comm]

theorem tag_meas : MeasurableSet {t | tag hT hN t = l} := by
  rw [tag_fiber hT hN]
  refine (measurableSet_Ioc.inter measurableSet_Ioc).union ?_
  split
  · exact measurableSet_Ioc.compl
  · exact MeasurableSet.empty

lemma tag_positive (hs : s ≤ T) : {t | tag hT hN t = l} ∩ Ioc 0 s =
    slice T N l ∩ Ioc 0 s := by
  ext t
  by_cases ht : t ∈ Ioc 0 s
  · simp [ht,stamp_iff hT hN l (Ioc_subset_Ioc_right hs ht)]
  simp [ht]

lemma tag_initial : {t | tag hT hN t = l} ∩ Icc (-d) 0 =
    if l.val = 0 then Icc (-d) 0 else ∅ := by
  ext t
  have hh (ht : t ∈ Icc (-d) 0) : t ∉ Ioc 0 T := fun hu => ht.2.not_gt hu.1
  by_cases ht : t ∈ Icc (-d) 0
  · simp only [mem_inter_iff,mem_ofPred,tag,dite_eq_right (hh ht)]
    simp [ht,Fin.ext_iff,eq_comm]
  split <;> simp [ht]

theorem stamp_mass (D : Weights.Density s d) (hd : 0 < d) (hs : s ≤ T) :
    D.μ.real {t | tag hT hN t = l} = D.block T N (l.val+1) := by
  rw [D.apply (tag_meas hT hN l) hd,tag_initial hT hN,tag_positive hT hN l hs,
    Weights.Density.block,blockTrunc,blockSet,slice,Nat.add_sub_cancel,
    Ioc_inter_Ioc,Icc_inter_Icc,integral_Icc_eq_integral_Ioc]
  by_cases he : l.val = 0
  · rw [ite_eq_left he,ite_eq_left (by omega),Real.volume_real_Icc,zero_sub,neg_neg,
      max_eq_left hd.le,div_mul_cancel₀ _ hd.ne']
  rw [ite_eq_right he,ite_eq_right (by omega),measureReal_empty,mul_zero]

end
end NewtonI.Timing
